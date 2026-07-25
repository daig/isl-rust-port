use crate::Context;
use core::cmp::Ordering;
use core::fmt;
use rug::ops::NegAssign;
use rug::{Assign, Integer};
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::rc::Rc;

#[cfg(test)]
use std::cell::Cell;

#[cfg(test)]
thread_local! {
    static INTEGER_CLONES: Cell<usize> = const { Cell::new(0) };
    static INTEGER_REALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

fn clone_integer(value: &Integer) -> Integer {
    #[cfg(test)]
    INTEGER_CLONES.with(|clones| clones.set(clones.get() + 1));
    value.clone()
}

#[cfg(test)]
fn reset_integer_costs() {
    INTEGER_CLONES.with(|clones| clones.set(0));
    INTEGER_REALLOCATIONS.with(|reallocations| reallocations.set(0));
}

#[cfg(test)]
fn integer_costs() -> (usize, usize) {
    (
        INTEGER_CLONES.with(Cell::get),
        INTEGER_REALLOCATIONS.with(Cell::get),
    )
}

#[inline]
fn mutate_finite<R>(value: &mut Finite, mutation: impl FnOnce(&mut Finite) -> R) -> R {
    #[cfg(test)]
    let capacities = (value.numerator.capacity(), value.denominator.capacity());
    let result = mutation(value);
    #[cfg(test)]
    {
        let reallocations = usize::from(value.numerator.capacity() > capacities.0)
            + usize::from(value.denominator.capacity() > capacities.1);
        INTEGER_REALLOCATIONS.with(|total| total.set(total.get() + reallocations));
    }
    result
}

fn normalize_finite(value: &mut Finite) {
    if value.denominator < 0 {
        value.numerator.neg_assign();
        value.denominator.neg_assign();
    }
    if value.numerator == 0 {
        value.denominator.assign(1);
        return;
    }
    let divisor = Integer::from(value.numerator.gcd_ref(&value.denominator));
    value.numerator /= &divisor;
    value.denominator /= divisor;
}

struct Finite {
    numerator: Integer,
    denominator: Integer,
}

impl Clone for Finite {
    fn clone(&self) -> Self {
        Self {
            numerator: clone_integer(&self.numerator),
            denominator: clone_integer(&self.denominator),
        }
    }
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

#[derive(Clone)]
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
        numerator: Integer,
        denominator: Integer,
    ) -> Self {
        assert_ne!(
            denominator, 0,
            "finite rational denominator must be nonzero"
        );
        ctx.checkpoint();
        let mut value = Finite {
            numerator,
            denominator,
        };
        normalize_finite(&mut value);
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::Finite(value),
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
    fn binary_owned(mut self, mut other: Self, operation: BinaryOperation) -> Self {
        self.ctx().checkpoint();
        let left_is_unique = Rc::strong_count(&self.0) == 1 && Rc::weak_count(&self.0) == 0;
        let right_is_unique = Rc::strong_count(&other.0) == 1 && Rc::weak_count(&other.0) == 0;
        if left_is_unique || !right_is_unique {
            let right = &other.0.kind;
            apply_to_left(
                &mut crate::cow::make_mut(&mut self.0).kind,
                right,
                operation,
            );
            self
        } else {
            let left = &self.0.kind;
            apply_to_right(
                left,
                &mut crate::cow::make_mut(&mut other.0).kind,
                operation,
            );
            other
        }
    }

    fn negate_owned(mut self) -> Self {
        self.ctx().checkpoint();
        negate_kind(&mut crate::cow::make_mut(&mut self.0).kind);
        self
    }
}

#[derive(Clone, Copy)]
enum BinaryOperation {
    Add,
    Sub,
    Mul,
    Div,
}

fn infinity_kind(negative: bool) -> ValKind {
    if negative {
        ValKind::NegInfinity
    } else {
        ValKind::PosInfinity
    }
}

fn zero_kind() -> ValKind {
    ValKind::Finite(Finite {
        numerator: Integer::new(),
        denominator: Integer::from(1),
    })
}

fn infinity_sign(value: &ValKind) -> Option<bool> {
    match value {
        ValKind::PosInfinity => Some(false),
        ValKind::NegInfinity => Some(true),
        ValKind::Finite(_) | ValKind::NaN => None,
    }
}

fn add_special(left: &ValKind, right: &ValKind, subtract: bool) -> ValKind {
    if matches!(left, ValKind::NaN) || matches!(right, ValKind::NaN) {
        return ValKind::NaN;
    }
    let left_sign = infinity_sign(left);
    let right_sign = infinity_sign(right).map(|negative| negative ^ subtract);
    match (left_sign, right_sign) {
        (Some(left), Some(right)) if left != right => ValKind::NaN,
        (Some(sign), Some(_) | None) | (None, Some(sign)) => infinity_kind(sign),
        (None, None) => unreachable!("finite addition is handled in place"),
    }
}

fn multiply_special(left: &ValKind, right: &ValKind) -> ValKind {
    if matches!(left, ValKind::NaN) || matches!(right, ValKind::NaN) {
        return ValKind::NaN;
    }
    let finite_zero =
        |value: &ValKind| matches!(value, ValKind::Finite(finite) if finite.numerator == 0);
    if (finite_zero(left) && infinity_sign(right).is_some())
        || (finite_zero(right) && infinity_sign(left).is_some())
    {
        return ValKind::NaN;
    }
    infinity_kind(is_negative_kind(left) ^ is_negative_kind(right))
}

fn divide_special(left: &ValKind, right: &ValKind) -> ValKind {
    if matches!(right, ValKind::Finite(value) if value.numerator == 0)
        || matches!(left, ValKind::NaN)
        || matches!(right, ValKind::NaN)
        || (infinity_sign(left).is_some() && infinity_sign(right).is_some())
    {
        return ValKind::NaN;
    }
    if infinity_sign(right).is_some() {
        return zero_kind();
    }
    infinity_kind(is_negative_kind(left) ^ is_negative_kind(right))
}

fn apply_to_left(left: &mut ValKind, right: &ValKind, operation: BinaryOperation) {
    match operation {
        BinaryOperation::Add | BinaryOperation::Sub => {
            let subtract = matches!(operation, BinaryOperation::Sub);
            if let (ValKind::Finite(left), ValKind::Finite(right)) = (&mut *left, right) {
                mutate_finite(left, |left| {
                    let mut addend = Integer::from(&right.numerator * &left.denominator);
                    if subtract {
                        addend.neg_assign();
                    }
                    left.numerator *= &right.denominator;
                    left.numerator += addend;
                    left.denominator *= &right.denominator;
                    normalize_finite(left);
                });
            } else {
                *left = add_special(left, right, subtract);
            }
        }
        BinaryOperation::Mul => {
            if let (ValKind::Finite(left), ValKind::Finite(right)) = (&mut *left, right) {
                mutate_finite(left, |left| {
                    left.numerator *= &right.numerator;
                    left.denominator *= &right.denominator;
                    normalize_finite(left);
                });
            } else {
                *left = multiply_special(left, right);
            }
        }
        BinaryOperation::Div => {
            if matches!(right, ValKind::Finite(value) if value.numerator == 0) {
                *left = ValKind::NaN;
            } else if let (ValKind::Finite(left), ValKind::Finite(right)) = (&mut *left, right) {
                mutate_finite(left, |left| {
                    left.numerator *= &right.denominator;
                    left.denominator *= &right.numerator;
                    normalize_finite(left);
                });
            } else {
                *left = divide_special(left, right);
            }
        }
    }
}

fn apply_to_right(left: &ValKind, right: &mut ValKind, operation: BinaryOperation) {
    match operation {
        BinaryOperation::Add | BinaryOperation::Mul => apply_to_left(right, left, operation),
        BinaryOperation::Sub => {
            negate_kind(right);
            apply_to_left(right, left, BinaryOperation::Add);
        }
        BinaryOperation::Div => {
            if matches!(&*right, ValKind::Finite(value) if value.numerator == 0) {
                *right = ValKind::NaN;
            } else if let (ValKind::Finite(left), ValKind::Finite(right)) = (left, &mut *right) {
                mutate_finite(right, |right| {
                    std::mem::swap(&mut right.numerator, &mut right.denominator);
                    right.numerator *= &left.numerator;
                    right.denominator *= &left.denominator;
                    normalize_finite(right);
                });
            } else {
                *right = divide_special(left, right);
            }
        }
    }
}

fn negate_kind(value: &mut ValKind) {
    match value {
        ValKind::Finite(value) => mutate_finite(value, |value| value.numerator.neg_assign()),
        ValKind::PosInfinity => *value = ValKind::NegInfinity,
        ValKind::NegInfinity => *value = ValKind::PosInfinity,
        ValKind::NaN => {}
    }
}

fn is_negative_kind(value: &ValKind) -> bool {
    match value {
        ValKind::Finite(value) => value.numerator < 0,
        ValKind::NegInfinity => true,
        ValKind::PosInfinity | ValKind::NaN => false,
    }
}

macro_rules! impl_binary_operator {
    ($trait:ident, $method:ident, $operation:ident) => {
        impl<'id, T: IntoVal<'id>> $trait<T> for Val<'id> {
            type Output = Val<'id>;

            fn $method(self, other: T) -> Self::Output {
                let other = other.into_val(self.ctx());
                self.binary_owned(other, BinaryOperation::$operation)
            }
        }

        impl<'id, T: IntoVal<'id>> $trait<T> for &Val<'id> {
            type Output = Val<'id>;

            fn $method(self, other: T) -> Self::Output {
                let other = other.into_val(self.ctx());
                self.clone()
                    .binary_owned(other, BinaryOperation::$operation)
            }
        }
    };
}

impl_binary_operator!(Add, add, Add);
impl_binary_operator!(Mul, mul, Mul);
impl_binary_operator!(Div, div, Div);

impl<'id, T: IntoVal<'id>> Sub<T> for Val<'id> {
    type Output = Val<'id>;

    fn sub(self, other: T) -> Self::Output {
        let other = other.into_val(self.ctx());
        self.binary_owned(other, BinaryOperation::Sub)
    }
}

impl<'id, T: IntoVal<'id>> Sub<T> for &Val<'id> {
    type Output = Val<'id>;

    fn sub(self, other: T) -> Self::Output {
        let other = other.into_val(self.ctx());
        self.clone().binary_owned(other, BinaryOperation::Sub)
    }
}

impl<'id> Neg for Val<'id> {
    type Output = Val<'id>;

    fn neg(self) -> Self::Output {
        self.negate_owned()
    }
}

impl<'id> Neg for &Val<'id> {
    type Output = Val<'id>;

    fn neg(self) -> Self::Output {
        self.clone().negate_owned()
    }
}

impl<'left, 'right> PartialEq<Val<'right>> for Val<'left> {
    fn eq(&self, other: &Val<'right>) -> bool {
        if Rc::as_ptr(&self.0).cast::<()>() == Rc::as_ptr(&other.0).cast::<()>()
            && !matches!(self.0.kind, ValKind::NaN)
        {
            return true;
        }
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

#[cfg(test)]
mod tests {
    use super::{integer_costs, reset_integer_costs};
    use crate::Context;
    use crate::cow::{outer_allocations, reset_outer_allocations};

    #[test]
    fn owned_arithmetic_reuses_unique_outer_and_integer_payloads() {
        Context::with(|ctx| {
            let value = ctx.val_fraction(7, 5);
            let expected = ctx.val_fraction(-7, 5);
            reset_outer_allocations();
            reset_integer_costs();
            let negated = -value;
            assert_eq!(negated, expected);
            assert_eq!(outer_allocations(), 0);
            assert_eq!(integer_costs(), (0, 0));

            let left = ctx.val_fraction(7, 5);
            let right = ctx.val_fraction(3, 5);
            let expected = ctx.val(2);
            reset_outer_allocations();
            reset_integer_costs();
            let sum = left + right;
            assert_eq!(sum, expected);
            assert_eq!(outer_allocations(), 0);
            assert_eq!(integer_costs(), (0, 2));

            let left = ctx.val_fraction(7, 5);
            let preserved = left.clone();
            let right = ctx.val_fraction(3, 5);
            let expected = ctx.val_fraction(4, 5);
            reset_outer_allocations();
            reset_integer_costs();
            let difference = &left - right;
            assert_eq!(difference, expected);
            assert_eq!(left, preserved);
            assert_eq!(outer_allocations(), 0);
            assert_eq!(integer_costs(), (0, 2));

            let left = ctx.val_fraction(7, 5);
            let preserved = left.clone();
            let right = ctx.val_fraction(3, 5);
            let expected = ctx.val_fraction(7, 3);
            reset_outer_allocations();
            reset_integer_costs();
            let quotient = &left / right;
            assert_eq!(quotient, expected);
            assert_eq!(left, preserved);
            assert_eq!(outer_allocations(), 0);
            assert_eq!(integer_costs(), (0, 2));
        });
    }

    #[test]
    fn borrowed_shared_and_aliased_arithmetic_forks_once() {
        Context::with(|ctx| {
            let left = ctx.val_fraction(7, 5);
            let left_preserved = left.clone();
            let right = ctx.val_fraction(3, 5);
            let right_preserved = right.clone();
            let expected = ctx.val(2);
            let expected_left = ctx.val_fraction(7, 5);
            let expected_right = ctx.val_fraction(3, 5);
            reset_outer_allocations();
            reset_integer_costs();
            let sum = left + right;
            assert_eq!(sum, expected);
            assert_eq!(left_preserved, expected_left);
            assert_eq!(right_preserved, expected_right);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(integer_costs(), (2, 2));

            let value = ctx.val_fraction(3, 5);
            let alias = value.clone();
            let expected = ctx.val_fraction(6, 5);
            reset_outer_allocations();
            reset_integer_costs();
            let doubled = value + alias;
            assert_eq!(doubled, expected);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(integer_costs(), (2, 2));

            let value = ctx.val_fraction(3, 5);
            let expected = ctx.val_fraction(-3, 5);
            let original = ctx.val_fraction(3, 5);
            reset_outer_allocations();
            reset_integer_costs();
            let negated = -&value;
            assert_eq!(negated, expected);
            assert_eq!(value, original);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(integer_costs(), (2, 0));
        });
    }
}
