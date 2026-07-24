use crate::ctx::{Context, Parse, ParseError};
use rug::{Integer, Rational};
use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

#[derive(Clone)]
#[must_use]
pub struct Val {
    ctx: Context,
    value: Rc<ValRepr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ValRepr {
    Finite(IntegerAdapter),
    PosInfinity,
    NegInfinity,
    NaN,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct IntegerAdapter(Rational);

impl Val {
    fn from_repr(ctx: &Context, value: ValRepr) -> Self {
        Self {
            ctx: ctx.clone(),
            value: Rc::new(value),
        }
    }

    pub(crate) fn from_integer(ctx: &Context, value: Integer) -> Self {
        Self::from_repr(ctx, ValRepr::Finite(IntegerAdapter(Rational::from(value))))
    }

    pub(crate) fn from_rational(ctx: &Context, value: Rational) -> Self {
        Self::from_repr(ctx, ValRepr::Finite(IntegerAdapter(value)))
    }

    #[must_use]
    pub fn zero(ctx: &Context) -> Self {
        Self::from(0).with_context(ctx)
    }

    #[must_use]
    pub fn one(ctx: &Context) -> Self {
        Self::from(1).with_context(ctx)
    }

    #[must_use]
    pub fn neg_one(ctx: &Context) -> Self {
        Self::from(-1).with_context(ctx)
    }

    #[must_use]
    pub fn nan(ctx: &Context) -> Self {
        Self::from_repr(ctx, ValRepr::NaN)
    }

    #[must_use]
    pub fn infinity(ctx: &Context) -> Self {
        Self::from_repr(ctx, ValRepr::PosInfinity)
    }

    #[must_use]
    pub fn neg_infinity(ctx: &Context) -> Self {
        Self::from_repr(ctx, ValRepr::NegInfinity)
    }

    fn with_context(mut self, ctx: &Context) -> Self {
        self.ctx = ctx.clone();
        self
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    #[must_use]
    pub fn is_nan(&self) -> bool {
        matches!(&*self.value, ValRepr::NaN)
    }

    #[must_use]
    pub fn is_infinite(&self) -> bool {
        matches!(&*self.value, ValRepr::PosInfinity | ValRepr::NegInfinity)
    }

    #[must_use]
    pub fn is_pos_infinity(&self) -> bool {
        matches!(&*self.value, ValRepr::PosInfinity)
    }

    #[must_use]
    pub fn is_neg_infinity(&self) -> bool {
        matches!(&*self.value, ValRepr::NegInfinity)
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        matches!(&*self.value, ValRepr::Finite(value) if value.0 == 0)
    }

    #[must_use]
    pub fn is_one(&self) -> bool {
        matches!(&*self.value, ValRepr::Finite(value) if value.0 == 1)
    }

    #[must_use]
    pub fn is_neg_one(&self) -> bool {
        matches!(&*self.value, ValRepr::Finite(value) if value.0 == -1)
    }

    #[must_use]
    pub fn is_int(&self) -> bool {
        matches!(&*self.value, ValRepr::Finite(value) if value.0.denom() == &1)
    }

    #[must_use]
    pub fn is_rat(&self) -> bool {
        matches!(&*self.value, ValRepr::Finite(_))
    }

    #[must_use]
    pub fn is_positive(&self) -> bool {
        self.partial_cmp(&Val::zero(&self.ctx)) == Some(Ordering::Greater)
    }

    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.partial_cmp(&Val::zero(&self.ctx)) == Some(Ordering::Less)
    }

    #[must_use]
    pub fn is_nonnegative(&self) -> bool {
        matches!(
            self.partial_cmp(&Val::zero(&self.ctx)),
            Some(Ordering::Equal | Ordering::Greater)
        )
    }

    #[must_use]
    pub fn is_nonpositive(&self) -> bool {
        matches!(
            self.partial_cmp(&Val::zero(&self.ctx)),
            Some(Ordering::Equal | Ordering::Less)
        )
    }

    /// Return the sign as -1, 0, or 1.
    ///
    /// The sign of NaN is undefined and is represented by `None`.
    #[must_use]
    pub fn signum(&self) -> Option<i8> {
        match &*self.value {
            ValRepr::NaN => None,
            ValRepr::NegInfinity => Some(-1),
            ValRepr::PosInfinity => Some(1),
            ValRepr::Finite(value) => Some(if value.0 < 0 {
                -1
            } else if value.0 > 0 {
                1
            } else {
                0
            }),
        }
    }

    /// Compare this value with a signed 64-bit integer.
    ///
    /// NaN is unordered and therefore produces `None`.
    #[must_use]
    pub fn cmp_i64(&self, other: i64) -> Option<Ordering> {
        match &*self.value {
            ValRepr::NaN => None,
            ValRepr::NegInfinity => Some(Ordering::Less),
            ValRepr::PosInfinity => Some(Ordering::Greater),
            ValRepr::Finite(value) => value.0.partial_cmp(&Rational::from(other)),
        }
    }

    #[must_use]
    pub fn to_i64(&self) -> Option<i64> {
        match &*self.value {
            ValRepr::Finite(value) if value.0.denom() == &1 => value.0.numer().to_i64(),
            _ => None,
        }
    }

    /// Extract the numerator when it fits in a signed 64-bit integer.
    ///
    /// Returns `None` for infinities, NaN, and out-of-range numerators.
    #[must_use]
    pub fn numerator_i64(&self) -> Option<i64> {
        match &*self.value {
            ValRepr::Finite(value) => value.0.numer().to_i64(),
            _ => None,
        }
    }

    /// Extract the denominator when it fits in a signed 64-bit integer.
    ///
    /// Returns `None` for infinities, NaN, and out-of-range denominators.
    #[must_use]
    pub fn denominator_i64(&self) -> Option<i64> {
        match &*self.value {
            ValRepr::Finite(value) => value.0.denom().to_i64(),
            _ => None,
        }
    }

    pub(crate) fn as_integer(&self) -> Option<Integer> {
        match &*self.value {
            ValRepr::Finite(value) if value.0.denom() == &1 => Some(value.0.numer().clone()),
            _ => None,
        }
    }

    pub(crate) fn as_fraction(&self) -> Option<(Integer, Integer)> {
        match &*self.value {
            ValRepr::Finite(value) => Some((value.0.numer().clone(), value.0.denom().clone())),
            _ => None,
        }
    }

    #[must_use]
    pub fn numerator(&self) -> Option<String> {
        match &*self.value {
            ValRepr::Finite(value) => Some(value.0.numer().to_string()),
            _ => None,
        }
    }

    #[must_use]
    pub fn denominator(&self) -> Option<String> {
        match &*self.value {
            ValRepr::Finite(value) => Some(value.0.denom().to_string()),
            _ => None,
        }
    }

    /// Test equality after discarding the signs of both values.
    ///
    /// NaN is never equal, including to itself.
    #[must_use]
    pub fn abs_eq(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        match (&*self.value, &*other.value) {
            (ValRepr::NaN, _) | (_, ValRepr::NaN) => false,
            (
                ValRepr::PosInfinity | ValRepr::NegInfinity,
                ValRepr::PosInfinity | ValRepr::NegInfinity,
            ) => true,
            (ValRepr::Finite(left), ValRepr::Finite(right)) => {
                left.0.denom() == right.0.denom()
                    && left.0.numer().cmp_abs(right.0.numer()) == Ordering::Equal
            }
            _ => false,
        }
    }

    #[must_use]
    pub fn abs(self) -> Self {
        if self.is_negative() { self.neg() } else { self }
    }

    #[must_use]
    pub fn neg(self) -> Self {
        let value = match &*self.value {
            ValRepr::Finite(value) => ValRepr::Finite(IntegerAdapter(-value.0.clone())),
            ValRepr::PosInfinity => ValRepr::NegInfinity,
            ValRepr::NegInfinity => ValRepr::PosInfinity,
            ValRepr::NaN => ValRepr::NaN,
        };
        Self::from_repr(&self.ctx, value)
    }

    #[must_use]
    pub fn inv(self) -> Self {
        let value = match &*self.value {
            ValRepr::Finite(value) if value.0 == 0 => ValRepr::NaN,
            ValRepr::Finite(value) => ValRepr::Finite(IntegerAdapter(value.0.clone().recip())),
            ValRepr::PosInfinity | ValRepr::NegInfinity => {
                ValRepr::Finite(IntegerAdapter(Rational::from(0)))
            }
            ValRepr::NaN => ValRepr::NaN,
        };
        Self::from_repr(&self.ctx, value)
    }

    fn rounded(&self, ceiling: bool) -> Self {
        let result = match &*self.value {
            ValRepr::Finite(value) => {
                let numerator = value.0.numer();
                let denominator = value.0.denom();
                let mut quotient = numerator.clone() / denominator;
                let remainder = numerator.clone() % denominator;
                if remainder != 0 {
                    if ceiling && numerator > &0 {
                        quotient += 1;
                    } else if !ceiling && numerator < &0 {
                        quotient -= 1;
                    }
                }
                ValRepr::Finite(IntegerAdapter(Rational::from(quotient)))
            }
            other => other.clone(),
        };
        Self::from_repr(&self.ctx, result)
    }

    #[must_use]
    pub fn floor(self) -> Self {
        self.rounded(false)
    }

    #[must_use]
    pub fn ceil(self) -> Self {
        self.rounded(true)
    }

    /// Round towards zero.
    #[must_use]
    pub fn trunc(self) -> Self {
        let value = match &*self.value {
            ValRepr::Finite(value) if value.0.denom() != &1 => {
                let quotient = value.0.numer().clone() / value.0.denom();
                ValRepr::Finite(IntegerAdapter(Rational::from(quotient)))
            }
            _ => return self,
        };
        Self::from_repr(&self.ctx, value)
    }

    #[must_use]
    pub fn pow2(self) -> Self {
        let Some(exponent) = self.to_i64() else {
            return Self::nan(&self.ctx);
        };
        let value = if exponent >= 0 {
            Rational::from(Integer::from(1) << u32::try_from(exponent).unwrap_or(u32::MAX))
        } else {
            Rational::from((
                Integer::from(1),
                Integer::from(1) << u32::try_from(-exponent).unwrap_or(u32::MAX),
            ))
        };
        Self::from_repr(&self.ctx, ValRepr::Finite(IntegerAdapter(value)))
    }

    fn checked_pair(&self, other: &Self) {
        self.ctx.assert_same(&other.ctx);
        self.ctx.tick(1);
    }

    #[must_use]
    pub fn min(self, other: Self) -> Self {
        self.checked_pair(&other);
        match self.partial_cmp(&other) {
            Some(Ordering::Greater) => other,
            Some(_) => self,
            None => Self::nan(&self.ctx),
        }
    }

    #[must_use]
    pub fn max(self, other: Self) -> Self {
        self.checked_pair(&other);
        match self.partial_cmp(&other) {
            Some(Ordering::Less) => other,
            Some(_) => self,
            None => Self::nan(&self.ctx),
        }
    }

    #[must_use]
    pub fn add(self, other: Self) -> Self {
        self.checked_pair(&other);
        let value = match (&*self.value, &*other.value) {
            (ValRepr::NaN, _) | (_, ValRepr::NaN) => ValRepr::NaN,
            (ValRepr::PosInfinity, ValRepr::NegInfinity)
            | (ValRepr::NegInfinity, ValRepr::PosInfinity) => ValRepr::NaN,
            (ValRepr::PosInfinity, _) | (_, ValRepr::PosInfinity) => ValRepr::PosInfinity,
            (ValRepr::NegInfinity, _) | (_, ValRepr::NegInfinity) => ValRepr::NegInfinity,
            (ValRepr::Finite(left), ValRepr::Finite(right)) => {
                ValRepr::Finite(IntegerAdapter(left.0.clone() + right.0.clone()))
            }
        };
        Self::from_repr(&self.ctx, value)
    }

    #[must_use]
    pub fn sub(self, other: Self) -> Self {
        self.add(other.neg())
    }

    #[must_use]
    pub fn mul(self, other: Self) -> Self {
        self.checked_pair(&other);
        let value = match (&*self.value, &*other.value) {
            (ValRepr::NaN, _) | (_, ValRepr::NaN) => ValRepr::NaN,
            (ValRepr::Finite(left), ValRepr::Finite(right)) => {
                ValRepr::Finite(IntegerAdapter(left.0.clone() * right.0.clone()))
            }
            (ValRepr::Finite(finite), _) | (_, ValRepr::Finite(finite)) if finite.0 == 0 => {
                ValRepr::NaN
            }
            _ => {
                let negative = self.is_negative() ^ other.is_negative();
                if negative {
                    ValRepr::NegInfinity
                } else {
                    ValRepr::PosInfinity
                }
            }
        };
        Self::from_repr(&self.ctx, value)
    }

    #[must_use]
    pub fn div(self, other: Self) -> Self {
        self.mul(other.inv())
    }

    #[must_use]
    pub fn modulo(self, other: Self) -> Self {
        self.checked_pair(&other);
        let value = match (&*self.value, &*other.value) {
            (ValRepr::Finite(left), ValRepr::Finite(right))
                if left.0.denom() == &1 && right.0.denom() == &1 && right.0.numer() != &0 =>
            {
                let modulus = right.0.numer().clone().abs();
                let mut remainder = left.0.numer().clone() % &modulus;
                if remainder < 0 {
                    remainder += modulus;
                }
                ValRepr::Finite(IntegerAdapter(Rational::from(remainder)))
            }
            _ => ValRepr::NaN,
        };
        Self::from_repr(&self.ctx, value)
    }

    /// Test whether one integer value is divisible by another.
    ///
    /// Returns `None` when either operand is not an integer. A zero divisor
    /// divides zero, but does not divide a nonzero integer.
    #[must_use]
    pub fn is_divisible_by(&self, divisor: &Self) -> Option<bool> {
        self.ctx.assert_same(&divisor.ctx);
        match (&*self.value, &*divisor.value) {
            (ValRepr::Finite(value), ValRepr::Finite(divisor))
                if value.0.denom() == &1 && divisor.0.denom() == &1 =>
            {
                Some(value.0.numer().is_divisible(divisor.0.numer()))
            }
            _ => None,
        }
    }

    #[must_use]
    pub fn gcd(self, other: Self) -> Self {
        self.checked_pair(&other);
        let value = match (&*self.value, &*other.value) {
            (ValRepr::Finite(left), ValRepr::Finite(right))
                if left.0.denom() == &1 && right.0.denom() == &1 =>
            {
                let gcd = left.0.numer().clone().gcd(&right.0.numer().clone());
                ValRepr::Finite(IntegerAdapter(Rational::from(gcd)))
            }
            _ => ValRepr::NaN,
        };
        Self::from_repr(&self.ctx, value)
    }
}

impl Parse for Val {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let source = source.trim();
        let value = match source {
            "NaN" | "nan" => ValRepr::NaN,
            "infty" | "+infty" | "inf" | "+inf" => ValRepr::PosInfinity,
            "-infty" | "-inf" => ValRepr::NegInfinity,
            _ => {
                let rational = source.parse::<Rational>().map_err(|_| {
                    ParseError::new(0, format!("invalid rational value {source:?}"))
                })?;
                ValRepr::Finite(IntegerAdapter(rational))
            }
        };
        Ok(Self::from_repr(ctx, value))
    }
}

impl fmt::Display for Val {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &*self.value {
            ValRepr::Finite(value) => write!(formatter, "{}", value.0),
            ValRepr::PosInfinity => formatter.write_str("infty"),
            ValRepr::NegInfinity => formatter.write_str("-infty"),
            ValRepr::NaN => formatter.write_str("NaN"),
        }
    }
}

impl fmt::Debug for Val {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("Val")
            .field(&self.to_string())
            .finish()
    }
}

impl PartialEq for Val {
    fn eq(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        match (&*self.value, &*other.value) {
            (ValRepr::NaN, _) | (_, ValRepr::NaN) => false,
            (left, right) => left == right,
        }
    }
}

impl PartialOrd for Val {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.ctx.assert_same(&other.ctx);
        match (&*self.value, &*other.value) {
            (ValRepr::NaN, _) | (_, ValRepr::NaN) => None,
            (ValRepr::NegInfinity, ValRepr::NegInfinity)
            | (ValRepr::PosInfinity, ValRepr::PosInfinity) => Some(Ordering::Equal),
            (ValRepr::NegInfinity, _) | (_, ValRepr::PosInfinity) => Some(Ordering::Less),
            (ValRepr::PosInfinity, _) | (_, ValRepr::NegInfinity) => Some(Ordering::Greater),
            (ValRepr::Finite(left), ValRepr::Finite(right)) => left.0.partial_cmp(&right.0),
        }
    }
}

impl From<i64> for Val {
    fn from(value: i64) -> Self {
        Self {
            ctx: Context::new(),
            value: Rc::new(ValRepr::Finite(IntegerAdapter(Rational::from(value)))),
        }
    }
}

pub trait IntoVal {
    fn into_val(self, ctx: &Context) -> Val;
}

impl IntoVal for Val {
    fn into_val(self, ctx: &Context) -> Val {
        ctx.assert_same(&self.ctx);
        self
    }
}

macro_rules! impl_into_val {
    ($($integer:ty),* $(,)?) => {$
        (
            impl IntoVal for $integer {
                fn into_val(self, ctx: &Context) -> Val {
                    Val::from_repr(
                        ctx,
                        ValRepr::Finite(IntegerAdapter(Rational::from(self))),
                    )
                }
            }
        )*
    };
}

impl_into_val!(i8, i16, i32, i64, isize, u8, u16, u32, u64, usize);
