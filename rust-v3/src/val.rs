use crate::Context;
use core::cmp::Ordering;
use core::fmt;
use rug::Integer;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::rc::Rc;

#[derive(Clone)]
struct Finite {
    numerator: Integer,
    denominator: Integer,
}

#[derive(Clone)]
enum ValKind {
    Finite(Finite),
    PosInfinity,
    NegInfinity,
    NaN,
}

#[cfg(feature = "polynomial")]
pub(crate) enum ValOwned {
    Finite(Integer, Integer),
    PosInfinity,
    NegInfinity,
    NaN,
}

struct ValInner {
    ctx: Context,
    kind: ValKind,
}

/// An exact rational, infinity, or NaN value.
#[derive(Clone)]
pub struct Val(Rc<ValInner>);

impl Val {
    #[must_use]
    pub fn zero(ctx: &Context) -> Self {
        Self::from_integer(ctx, Integer::new())
    }

    #[must_use]
    pub fn one(ctx: &Context) -> Self {
        Self::from_integer(ctx, Integer::from(1))
    }

    #[must_use]
    pub fn nan(ctx: &Context) -> Self {
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::NaN,
        }))
    }

    #[must_use]
    pub fn pos_infinity(ctx: &Context) -> Self {
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::PosInfinity,
        }))
    }

    #[must_use]
    pub fn neg_infinity(ctx: &Context) -> Self {
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::NegInfinity,
        }))
    }

    #[must_use]
    pub fn from_i64(ctx: &Context, value: i64) -> Self {
        Self::from_integer(ctx, Integer::from(value))
    }

    #[must_use]
    pub fn from_u64(ctx: &Context, value: u64) -> Self {
        Self::from_integer(ctx, Integer::from(value))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `denominator` is zero.
    pub fn from_fraction(ctx: &Context, numerator: i64, denominator: i64) -> Self {
        assert_ne!(
            denominator, 0,
            "finite rational denominator must be nonzero"
        );
        Self::from_integers(ctx, Integer::from(numerator), Integer::from(denominator))
    }

    pub(crate) fn from_integer(ctx: &Context, value: Integer) -> Self {
        Self::from_integers(ctx, value, Integer::from(1))
    }

    pub(crate) fn from_integers(
        ctx: &Context,
        mut numerator: Integer,
        mut denominator: Integer,
    ) -> Self {
        assert_ne!(
            denominator, 0,
            "finite rational denominator must be nonzero"
        );
        ctx.checkpoint();
        if denominator < 0 {
            numerator = -numerator;
            denominator = -denominator;
        }
        if numerator == 0 {
            denominator = Integer::from(1);
        } else {
            let divisor = gcd(numerator.clone(), denominator.clone());
            numerator /= &divisor;
            denominator /= divisor;
        }
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::Finite(Finite {
                numerator,
                denominator,
            }),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0.ctx
    }

    #[must_use]
    pub fn is_nan(&self) -> bool {
        matches!(self.0.kind, ValKind::NaN)
    }

    #[must_use]
    pub fn is_infinity(&self) -> bool {
        matches!(self.0.kind, ValKind::PosInfinity | ValKind::NegInfinity)
    }

    #[must_use]
    pub fn is_pos_infinity(&self) -> bool {
        matches!(self.0.kind, ValKind::PosInfinity)
    }

    #[must_use]
    pub fn is_neg_infinity(&self) -> bool {
        matches!(self.0.kind, ValKind::NegInfinity)
    }

    #[must_use]
    pub fn is_finite(&self) -> bool {
        matches!(self.0.kind, ValKind::Finite(_))
    }

    #[must_use]
    pub fn is_integer(&self) -> bool {
        matches!(&self.0.kind, ValKind::Finite(value) if value.denominator == 1)
    }

    #[must_use]
    pub fn to_i64(&self) -> Option<i64> {
        match &self.0.kind {
            ValKind::Finite(value) if value.denominator == 1 => value.numerator.to_i64(),
            _ => None,
        }
    }

    #[must_use]
    pub fn to_u64(&self) -> Option<u64> {
        match &self.0.kind {
            ValKind::Finite(value) if value.denominator == 1 => value.numerator.to_u64(),
            _ => None,
        }
    }

    pub(crate) fn finite_parts(&self) -> Option<(&Integer, &Integer)> {
        match &self.0.kind {
            ValKind::Finite(value) => Some((&value.numerator, &value.denominator)),
            _ => None,
        }
    }

    #[cfg(feature = "polynomial")]
    pub(crate) fn into_owned(self) -> ValOwned {
        let kind =
            Rc::try_unwrap(self.0).map_or_else(|shared| shared.kind.clone(), |inner| inner.kind);
        match kind {
            ValKind::Finite(value) => ValOwned::Finite(value.numerator, value.denominator),
            ValKind::PosInfinity => ValOwned::PosInfinity,
            ValKind::NegInfinity => ValOwned::NegInfinity,
            ValKind::NaN => ValOwned::NaN,
        }
    }
    fn add_val(&self, other: &Self) -> Self {
        self.ctx().assert_same(other.ctx());
        match (&self.0.kind, &other.0.kind) {
            (ValKind::NaN, _)
            | (_, ValKind::NaN)
            | (ValKind::PosInfinity, ValKind::NegInfinity)
            | (ValKind::NegInfinity, ValKind::PosInfinity) => Self::nan(self.ctx()),
            (ValKind::PosInfinity, _) | (_, ValKind::PosInfinity) => Self::pos_infinity(self.ctx()),
            (ValKind::NegInfinity, _) | (_, ValKind::NegInfinity) => Self::neg_infinity(self.ctx()),
            (ValKind::Finite(left), ValKind::Finite(right)) => {
                let mut numerator = Integer::from(&left.numerator * &right.denominator);
                numerator += Integer::from(&right.numerator * &left.denominator);
                let denominator = Integer::from(&left.denominator * &right.denominator);
                Self::from_integers(self.ctx(), numerator, denominator)
            }
        }
    }

    fn neg_val(&self) -> Self {
        match &self.0.kind {
            ValKind::NaN => Self::nan(self.ctx()),
            ValKind::PosInfinity => Self::neg_infinity(self.ctx()),
            ValKind::NegInfinity => Self::pos_infinity(self.ctx()),
            ValKind::Finite(value) => Self::from_integers(
                self.ctx(),
                -value.numerator.clone(),
                value.denominator.clone(),
            ),
        }
    }

    fn mul_val(&self, other: &Self) -> Self {
        self.ctx().assert_same(other.ctx());
        match (&self.0.kind, &other.0.kind) {
            (ValKind::NaN, _) | (_, ValKind::NaN) => Self::nan(self.ctx()),
            (ValKind::Finite(left), ValKind::Finite(right)) => Self::from_integers(
                self.ctx(),
                Integer::from(&left.numerator * &right.numerator),
                Integer::from(&left.denominator * &right.denominator),
            ),
            (ValKind::Finite(finite), infinity) | (infinity, ValKind::Finite(finite)) => {
                if finite.numerator == 0 {
                    Self::nan(self.ctx())
                } else {
                    infinity_with_sign(
                        self.ctx(),
                        is_negative_kind(infinity) ^ (finite.numerator < 0),
                    )
                }
            }
            (left, right) => {
                infinity_with_sign(self.ctx(), is_negative_kind(left) ^ is_negative_kind(right))
            }
        }
    }

    fn div_val(&self, other: &Self) -> Self {
        self.ctx().assert_same(other.ctx());
        if matches!(&other.0.kind, ValKind::Finite(value) if value.numerator == 0) {
            return Self::nan(self.ctx());
        }
        match (&self.0.kind, &other.0.kind) {
            (ValKind::NaN, _)
            | (_, ValKind::NaN)
            | (
                ValKind::PosInfinity | ValKind::NegInfinity,
                ValKind::PosInfinity | ValKind::NegInfinity,
            ) => Self::nan(self.ctx()),
            (ValKind::Finite(_), ValKind::PosInfinity | ValKind::NegInfinity) => {
                Self::zero(self.ctx())
            }
            (left @ (ValKind::PosInfinity | ValKind::NegInfinity), ValKind::Finite(right)) => {
                infinity_with_sign(self.ctx(), is_negative_kind(left) ^ (right.numerator < 0))
            }
            (ValKind::Finite(left), ValKind::Finite(right)) => Self::from_integers(
                self.ctx(),
                Integer::from(&left.numerator * &right.denominator),
                Integer::from(&left.denominator * &right.numerator),
            ),
        }
    }
}

fn is_negative_kind(value: &ValKind) -> bool {
    match value {
        ValKind::Finite(value) => value.numerator < 0,
        ValKind::NegInfinity => true,
        ValKind::PosInfinity | ValKind::NaN => false,
    }
}

fn infinity_with_sign(ctx: &Context, negative: bool) -> Val {
    if negative {
        Val::neg_infinity(ctx)
    } else {
        Val::pos_infinity(ctx)
    }
}

macro_rules! impl_binary_operator {
    ($trait:ident, $method:ident, $helper:ident) => {
        impl<T: IntoVal> $trait<T> for Val {
            type Output = Val;

            fn $method(self, other: T) -> Self::Output {
                let other = other.into_val(self.ctx());
                self.$helper(&other)
            }
        }

        impl<T: IntoVal> $trait<T> for &Val {
            type Output = Val;

            fn $method(self, other: T) -> Self::Output {
                let other = other.into_val(self.ctx());
                self.$helper(&other)
            }
        }
    };
}

impl_binary_operator!(Add, add, add_val);
impl_binary_operator!(Mul, mul, mul_val);
impl_binary_operator!(Div, div, div_val);

impl<T: IntoVal> Sub<T> for Val {
    type Output = Val;

    fn sub(self, other: T) -> Self::Output {
        let other = other.into_val(self.ctx());
        self.add_val(&other.neg_val())
    }
}

impl<T: IntoVal> Sub<T> for &Val {
    type Output = Val;

    fn sub(self, other: T) -> Self::Output {
        let other = other.into_val(self.ctx());
        self.add_val(&other.neg_val())
    }
}

impl Neg for Val {
    type Output = Val;

    fn neg(self) -> Self::Output {
        self.neg_val()
    }
}

impl Neg for &Val {
    type Output = Val;

    fn neg(self) -> Self::Output {
        self.neg_val()
    }
}

fn gcd(mut left: Integer, mut right: Integer) -> Integer {
    left.abs_mut();
    right.abs_mut();
    while right != 0 {
        let remainder = left % &right;
        left = right;
        right = remainder;
    }
    left
}

impl PartialEq for Val {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0.kind, &other.0.kind) {
            (ValKind::PosInfinity, ValKind::PosInfinity)
            | (ValKind::NegInfinity, ValKind::NegInfinity) => true,
            (ValKind::Finite(left), ValKind::Finite(right)) => {
                left.numerator == right.numerator && left.denominator == right.denominator
            }
            _ => false,
        }
    }
}

impl PartialOrd for Val {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        match (&self.0.kind, &other.0.kind) {
            (ValKind::NaN, _) | (_, ValKind::NaN) => None,
            (ValKind::NegInfinity, ValKind::NegInfinity)
            | (ValKind::PosInfinity, ValKind::PosInfinity) => Some(Ordering::Equal),
            (ValKind::NegInfinity, _) | (_, ValKind::PosInfinity) => Some(Ordering::Less),
            (ValKind::PosInfinity, _) | (_, ValKind::NegInfinity) => Some(Ordering::Greater),
            (ValKind::Finite(left), ValKind::Finite(right)) => {
                let left_scaled = Integer::from(&left.numerator * &right.denominator);
                let right_scaled = Integer::from(&right.numerator * &left.denominator);
                Some(left_scaled.cmp(&right_scaled))
            }
        }
    }
}

impl fmt::Debug for Val {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0.kind {
            ValKind::Finite(value) => f
                .debug_struct("Val")
                .field("numerator", &value.numerator)
                .field("denominator", &value.denominator)
                .finish(),
            ValKind::PosInfinity => f.write_str("Val(PosInfinity)"),
            ValKind::NegInfinity => f.write_str("Val(NegInfinity)"),
            ValKind::NaN => f.write_str("Val(NaN)"),
        }
    }
}

/// Converts a scalar argument into an exact value in a target context.
pub trait IntoVal {
    fn into_val(self, ctx: &Context) -> Val;
}

impl IntoVal for Val {
    #[track_caller]
    fn into_val(self, ctx: &Context) -> Val {
        ctx.assert_same(self.ctx());
        self
    }
}

impl IntoVal for &Val {
    #[track_caller]
    fn into_val(self, ctx: &Context) -> Val {
        ctx.assert_same(self.ctx());
        self.clone()
    }
}

macro_rules! impl_integer_into_val {
    ($($type:ty),+ $(,)?) => {
        $(
            impl IntoVal for $type {
                fn into_val(self, ctx: &Context) -> Val {
                    Val::from_integer(ctx, Integer::from(self))
                }
            }
        )+
    };
}

impl_integer_into_val!(
    i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize
);
