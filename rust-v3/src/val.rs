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

struct ValInner<'id> {
    ctx: Context<'id>,
    kind: ValKind,
}

/// An exact rational, infinity, or NaN value.
#[derive(Clone)]
pub struct Val<'id>(Rc<ValInner<'id>>);

impl<'id> Context<'id> {
    #[must_use]
    pub fn val(&self, value: impl IntoVal<'id>) -> Val<'id> {
        value.into_val(self)
    }

    #[must_use]
    pub fn val_nan(&self) -> Val<'id> {
        Val::nan(self)
    }

    #[must_use]
    pub fn val_infty(&self) -> Val<'id> {
        Val::pos_infinity(self)
    }

    #[must_use]
    pub fn val_neg_infty(&self) -> Val<'id> {
        Val::neg_infinity(self)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `denominator` is zero.
    pub fn val_fraction(&self, numerator: i64, denominator: i64) -> Val<'id> {
        assert_ne!(
            denominator, 0,
            "finite rational denominator must be nonzero"
        );
        Val::from_integers(self, Integer::from(numerator), Integer::from(denominator))
    }
}

impl<'id> Val<'id> {
    fn zero(ctx: &Context<'id>) -> Self {
        Self::from_integer(ctx, Integer::new())
    }

    fn nan(ctx: &Context<'id>) -> Self {
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::NaN,
        }))
    }

    fn pos_infinity(ctx: &Context<'id>) -> Self {
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::PosInfinity,
        }))
    }

    fn neg_infinity(ctx: &Context<'id>) -> Self {
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::NegInfinity,
        }))
    }

    pub(crate) fn from_integer(ctx: &Context<'id>, value: Integer) -> Self {
        Self::from_integers(ctx, value, Integer::from(1))
    }

    pub(crate) fn from_integers(
        ctx: &Context<'id>,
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
    pub fn ctx(&self) -> &Context<'id> {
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

fn infinity_with_sign<'id>(ctx: &Context<'id>, negative: bool) -> Val<'id> {
    if negative {
        ctx.val_neg_infty()
    } else {
        ctx.val_infty()
    }
}

macro_rules! impl_binary_operator {
    ($trait:ident, $method:ident, $helper:ident) => {
        impl<'id, T: IntoVal<'id>> $trait<T> for Val<'id> {
            type Output = Val<'id>;

            fn $method(self, other: T) -> Self::Output {
                let other = other.into_val(self.ctx());
                self.$helper(&other)
            }
        }

        impl<'id, T: IntoVal<'id>> $trait<T> for &Val<'id> {
            type Output = Val<'id>;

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

impl<'id, T: IntoVal<'id>> Sub<T> for Val<'id> {
    type Output = Val<'id>;

    fn sub(self, other: T) -> Self::Output {
        let other = other.into_val(self.ctx());
        self.add_val(&other.neg_val())
    }
}

impl<'id, T: IntoVal<'id>> Sub<T> for &Val<'id> {
    type Output = Val<'id>;

    fn sub(self, other: T) -> Self::Output {
        let other = other.into_val(self.ctx());
        self.add_val(&other.neg_val())
    }
}

impl<'id> Neg for Val<'id> {
    type Output = Val<'id>;

    fn neg(self) -> Self::Output {
        self.neg_val()
    }
}

impl<'id> Neg for &Val<'id> {
    type Output = Val<'id>;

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

impl<'left, 'right> PartialEq<Val<'right>> for Val<'left> {
    fn eq(&self, other: &Val<'right>) -> bool {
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

impl<'left, 'right> PartialOrd<Val<'right>> for Val<'left> {
    fn partial_cmp(&self, other: &Val<'right>) -> Option<Ordering> {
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

impl fmt::Debug for Val<'_> {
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
pub trait IntoVal<'id> {
    fn into_val(self, ctx: &Context<'id>) -> Val<'id>;
}

impl<'id> IntoVal<'id> for Val<'id> {
    fn into_val(self, _ctx: &Context<'id>) -> Val<'id> {
        self
    }
}

impl<'id> IntoVal<'id> for &Val<'id> {
    fn into_val(self, _ctx: &Context<'id>) -> Val<'id> {
        self.clone()
    }
}

macro_rules! impl_integer_into_val {
    ($($type:ty),+ $(,)?) => {
        $(
            impl<'id> IntoVal<'id> for $type {
                fn into_val(self, ctx: &Context<'id>) -> Val<'id> {
                    Val::from_integer(ctx, Integer::from(self))
                }
            }
        )+
    };
}

impl_integer_into_val!(
    i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize
);
