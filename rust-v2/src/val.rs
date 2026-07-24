//! Exact rational, infinity, and NaN values.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

use crate::private;
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::int::Integer;
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::private::syntax::lexer::{Symbol, TokenKind};
use crate::{Context, Parse, ParseError, ParseErrorKind};

/// Converts an exact scalar into a [`Val`] owned by a target [`Context`].
pub trait IntoVal: private::Sealed {
    /// Converts the scalar and rejects a pre-existing value from another Context.
    fn into_val(self, ctx: &Context) -> Val;
}

/// A context-owned exact rational, positive or negative infinity, or NaN.
#[must_use]
pub struct Val {
    handle: CowHandle<ValData>,
}

#[derive(Clone)]
struct ValData {
    context: Context,
    value: ExactValue,
}

#[derive(Clone)]
enum ExactValue {
    Rational {
        numerator: Integer,
        denominator: Integer,
    },
    PositiveInfinity,
    NegativeInfinity,
    NaN,
}

impl CloneForWrite for ValData {
    #[inline]
    fn clone_for_write(&self) -> Self {
        self.clone()
    }
}

impl Val {
    /// Returns exact zero.
    pub fn zero(ctx: &Context) -> Val {
        Self::integer(ctx, ctx.exact_zero().clone())
    }

    /// Returns exact one.
    pub fn one(ctx: &Context) -> Val {
        Self::integer(ctx, ctx.exact_one().clone())
    }

    /// Returns exact negative one.
    pub fn neg_one(ctx: &Context) -> Val {
        let mut value = ctx.exact_one().clone();
        value.neg_assign();
        Self::integer(ctx, value)
    }

    /// Returns positive infinity.
    pub fn infty(ctx: &Context) -> Val {
        Self::new(ctx, ExactValue::PositiveInfinity)
    }

    /// Returns negative infinity.
    pub fn neg_infty(ctx: &Context) -> Val {
        Self::new(ctx, ExactValue::NegativeInfinity)
    }

    /// Returns NaN.
    pub fn nan(ctx: &Context) -> Val {
        Self::new(ctx, ExactValue::NaN)
    }

    /// Returns an exact integer from a fixed-width signed scalar.
    pub fn from_i64(ctx: &Context, value: i64) -> Val {
        Self::integer(ctx, Integer::from(value))
    }

    /// Reconstructs a non-negative integer from fixed-size native-endian chunks.
    ///
    /// `chunks` stores the least-significant chunk first and uses native byte
    /// order within each chunk, exactly like `isl_val_int_from_chunks`. Its
    /// length must be a multiple of `chunk_bytes`.
    pub fn from_chunks(ctx: &Context, chunk_bytes: usize, chunks: &[u8]) -> Val {
        assert!(chunk_bytes != 0, "chunk size must be non-zero");
        assert!(
            chunks.len() % chunk_bytes == 0,
            "chunk byte length must be a multiple of the chunk size"
        );
        let mut bytes = chunks.to_vec();
        if cfg!(target_endian = "big") {
            for chunk in bytes.chunks_exact_mut(chunk_bytes) {
                chunk.reverse();
            }
        }
        Self::integer(ctx, Integer::from_unsigned_bytes_le(&bytes))
    }

    /// Parses a complete exact value under `ctx`.
    #[inline]
    pub fn parse(ctx: &Context, text: &str) -> Result<Val, ParseError> {
        <Self as Parse>::parse(ctx, text)
    }

    /// Parses the first exact value and ignores trailing input, as C does.
    pub fn parse_prefix(ctx: &Context, text: &str) -> Result<Val, ParseError> {
        private::syntax::parse_prefix(text, "value", |parser| Self::parse_from_parser(ctx, parser))
    }

    pub(crate) fn parse_from_parser(
        ctx: &Context,
        parser: &mut crate::private::syntax::parser::Parser<'_>,
    ) -> Result<Val, ParseError> {
        let negative = parser.eat(Symbol::Minus)?;
        let token = parser.peek()?;
        match token.kind {
            TokenKind::Identifier("infty") => {
                parser.next()?;
                Ok(if negative {
                    Self::neg_infty(ctx)
                } else {
                    Self::infty(ctx)
                })
            }
            TokenKind::Identifier("NaN") if !negative => {
                parser.next()?;
                Ok(Self::nan(ctx))
            }
            TokenKind::Integer(text) => {
                parser.next()?;
                let mut numerator = Integer::parse_decimal(text)
                    .map_err(|_| parser.error(ParseErrorKind::InvalidInteger, token.span))?;
                if negative {
                    numerator.neg_assign();
                }
                if !parser.eat(Symbol::Slash)? {
                    return Ok(Self::integer(ctx, numerator));
                }
                let (denominator_text, denominator_span) = parser.expect_integer()?;
                let denominator = Integer::parse_decimal(denominator_text)
                    .map_err(|_| parser.error(ParseErrorKind::InvalidInteger, denominator_span))?;
                Ok(Self::rational(ctx, numerator, denominator))
            }
            _ => Err(parser.error(
                ParseErrorKind::UnexpectedToken {
                    expected: String::from("an integer, infty, or NaN"),
                    found: token.description(),
                },
                token.span,
            )),
        }
    }

    /// Returns the Context that owns this value.
    #[inline]
    pub fn ctx(&self) -> &Context {
        &self.handle.get().context
    }

    /// Writes the C `isl_val_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns the numerator as `i64` when this is finite and representable.
    pub fn num_i64(&self) -> Option<i64> {
        let ExactValue::Rational { numerator, .. } = self.value() else {
            return None;
        };
        numerator.to_i64()
    }

    /// Returns the denominator as `i64` when this is finite and representable.
    pub fn den_i64(&self) -> Option<i64> {
        let ExactValue::Rational { denominator, .. } = self.value() else {
            return None;
        };
        denominator.to_i64()
    }

    /// Returns the exact positive denominator as an integer value when finite.
    pub fn denominator(&self) -> Option<Val> {
        let ExactValue::Rational { denominator, .. } = self.value() else {
            return None;
        };
        Some(Self::integer(self.ctx(), denominator.clone()))
    }

    /// Returns native-endian magnitude chunks with the least-significant chunk first.
    pub fn abs_num_chunks(&self, chunk_bytes: usize) -> Option<Vec<u8>> {
        assert!(chunk_bytes != 0, "chunk size must be non-zero");
        let ExactValue::Rational { numerator, .. } = self.value() else {
            return None;
        };
        let mut bytes = numerator.abs_bytes_le();
        let significant_bytes = bytes.len().max(1);
        let chunks = significant_bytes.div_ceil(chunk_bytes);
        let output_bytes = chunks
            .checked_mul(chunk_bytes)
            .expect("chunk representation is too large");
        bytes.resize(output_bytes, 0);
        if cfg!(target_endian = "big") {
            for chunk in bytes.chunks_exact_mut(chunk_bytes) {
                chunk.reverse();
            }
        }
        Some(bytes)
    }

    /// Returns the C-compatible floating-point approximation of a rational value.
    ///
    /// Panics for NaN or infinity, matching `isl_val_get_d`'s invalid-domain
    /// error under the crate's contract-panic error mapping.
    pub fn to_f64(&self) -> f64 {
        let ExactValue::Rational {
            numerator,
            denominator,
        } = self.value()
        else {
            panic!("expecting rational value")
        };
        numerator.to_f64() / denominator.to_f64()
    }

    /// Returns whether this value is finite with denominator one.
    #[inline]
    pub fn is_integer(&self) -> bool {
        matches!(
            self.value(),
            ExactValue::Rational { denominator, .. } if denominator.is_one()
        )
    }

    /// Returns whether this value is a finite rational.
    #[inline]
    pub fn is_rational(&self) -> bool {
        matches!(self.value(), ExactValue::Rational { .. })
    }

    /// Returns whether this value is NaN.
    #[inline]
    pub fn is_nan(&self) -> bool {
        matches!(self.value(), ExactValue::NaN)
    }

    /// Returns whether this value is positive infinity.
    #[inline]
    pub fn is_infty(&self) -> bool {
        matches!(self.value(), ExactValue::PositiveInfinity)
    }

    /// Returns whether this value is negative infinity.
    #[inline]
    pub fn is_neg_infty(&self) -> bool {
        matches!(self.value(), ExactValue::NegativeInfinity)
    }

    /// Returns whether this value is exact zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        matches!(
            self.value(),
            ExactValue::Rational { numerator, .. } if numerator.is_zero()
        )
    }

    /// Returns whether this value is exact one.
    #[inline]
    pub fn is_one(&self) -> bool {
        matches!(
            self.value(),
            ExactValue::Rational {
                numerator,
                denominator,
            } if numerator == denominator
        )
    }

    /// Returns whether this value is exact negative one.
    #[inline]
    pub fn is_neg_one(&self) -> bool {
        matches!(
            self.value(),
            ExactValue::Rational {
                numerator,
                denominator,
            } if numerator.sign() == Ordering::Less
                && numerator.cmp_abs(denominator) == Ordering::Equal
        )
    }

    /// Returns whether this value is strictly positive.
    #[inline]
    pub fn is_positive(&self) -> bool {
        matches!(self.sign(), Some(Ordering::Greater))
    }

    /// Returns whether this value is strictly negative.
    #[inline]
    pub fn is_negative(&self) -> bool {
        matches!(self.sign(), Some(Ordering::Less))
    }

    /// Returns whether this value is non-negative; NaN returns false.
    #[inline]
    pub fn is_non_negative(&self) -> bool {
        matches!(self.sign(), Some(Ordering::Equal | Ordering::Greater))
    }

    /// Returns whether this value is non-positive; NaN returns false.
    #[inline]
    pub fn is_non_positive(&self) -> bool {
        matches!(self.sign(), Some(Ordering::Less | Ordering::Equal))
    }

    /// Compares this value with zero, or returns `None` for NaN.
    pub fn sign(&self) -> Option<Ordering> {
        match self.value() {
            ExactValue::Rational { numerator, .. } => Some(numerator.sign()),
            ExactValue::PositiveInfinity => Some(Ordering::Greater),
            ExactValue::NegativeInfinity => Some(Ordering::Less),
            ExactValue::NaN => None,
        }
    }

    /// Returns whether two non-NaN values have equal absolute value.
    pub fn abs_eq(&self, other: &Val) -> bool {
        match (self.value(), other.value()) {
            (ExactValue::NaN, _) | (_, ExactValue::NaN) => false,
            (
                ExactValue::Rational {
                    numerator: lhs_numerator,
                    denominator: lhs_denominator,
                },
                ExactValue::Rational {
                    numerator: rhs_numerator,
                    denominator: rhs_denominator,
                },
            ) => {
                lhs_denominator == rhs_denominator
                    && lhs_numerator.cmp_abs(rhs_numerator) == Ordering::Equal
            }
            (
                ExactValue::PositiveInfinity | ExactValue::NegativeInfinity,
                ExactValue::PositiveInfinity | ExactValue::NegativeInfinity,
            ) => true,
            _ => false,
        }
    }

    /// Returns the multiplicative inverse with isl's value-domain semantics.
    pub fn inv(mut self) -> Val {
        match self.value() {
            ExactValue::NaN => return self,
            ExactValue::PositiveInfinity | ExactValue::NegativeInfinity => {
                return self.set_zero();
            }
            ExactValue::Rational { numerator, .. } if numerator.is_zero() => {
                return self.set_nan();
            }
            ExactValue::Rational { .. } => {}
        }

        let context = self.ctx().clone();
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        numerator.swap(denominator);
        context.normalize_rational(numerator, denominator);
        self
    }

    /// Returns the absolute value, preserving NaN.
    pub fn abs(self) -> Val {
        if self.is_negative() { -self } else { self }
    }

    /// Rounds a finite rational toward negative infinity.
    pub fn floor(mut self) -> Val {
        if self.is_integer() || !self.is_rational() {
            return self;
        }
        let one = self.ctx().exact_one().clone();
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        numerator.div_rem_floor_assign(denominator);
        denominator.assign(&one);
        self
    }

    /// Rounds a finite rational toward positive infinity.
    pub fn ceil(mut self) -> Val {
        if self.is_integer() || !self.is_rational() {
            return self;
        }
        let one = self.ctx().exact_one().clone();
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        numerator.div_rem_ceil_assign(denominator);
        denominator.assign(&one);
        self
    }

    /// Rounds a finite rational toward zero.
    pub fn trunc(mut self) -> Val {
        if self.is_integer() || !self.is_rational() {
            return self;
        }
        let one = self.ctx().exact_one().clone();
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        numerator.div_rem_trunc_assign(denominator);
        denominator.assign(&one);
        self
    }

    /// Returns $2^self$ for an integer exponent that fits the implementation bound.
    pub fn pow2(mut self) -> Val {
        assert!(self.is_integer(), "can only compute integer powers");
        let one = self.ctx().exact_one().clone();
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        let negative = numerator.sign() == Ordering::Less;
        if negative {
            numerator.neg_assign();
        }
        let exponent: std::os::raw::c_ulong = numerator
            .to_u64()
            .and_then(|value| value.try_into().ok())
            .expect("exponent too large");
        numerator.assign(&one);
        denominator.assign(&one);
        if negative {
            denominator.mul_pow2_assign(exponent as usize);
        } else {
            numerator.mul_pow2_assign(exponent as usize);
        }
        self
    }

    /// Returns the smaller operand, propagating NaN.
    pub fn min(self, other: Val) -> Val {
        self.assert_same_context(&other);
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        if self <= other { self } else { other }
    }

    /// Returns the larger operand, propagating NaN.
    pub fn max(self, other: Val) -> Val {
        self.assert_same_context(&other);
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        if self >= other { self } else { other }
    }

    /// Returns the exact integer gcd using isl's operand-selection semantics.
    pub fn gcd(mut self, other: Val) -> Val {
        self.assert_same_context(&other);
        assert!(
            self.is_integer() && other.is_integer(),
            "expecting two integers"
        );
        if self == other || self.is_one() {
            return self;
        }
        if other.is_one() {
            return other;
        }
        let ExactValue::Rational { numerator, .. } = &mut self.handle.make_mut().value else {
            unreachable!()
        };
        let ExactValue::Rational { numerator: rhs, .. } = other.value() else {
            unreachable!()
        };
        numerator.gcd_assign(rhs);
        self
    }

    /// Returns `(g, x, y)` such that `g = gcd(self, other)` and `self*x + other*y = g`.
    pub fn gcdext(mut self, other: Val) -> (Val, Val, Val) {
        self.assert_same_context(&other);
        assert!(
            self.is_integer() && other.is_integer(),
            "expecting two integers"
        );
        let context = self.ctx().clone();
        let ExactValue::Rational { numerator: lhs, .. } = self.value() else {
            unreachable!()
        };
        let ExactValue::Rational { numerator: rhs, .. } = other.value() else {
            unreachable!()
        };
        let (gcd, lhs_cofactor, rhs_cofactor) = Integer::extended_gcd(lhs, rhs);
        self.handle.make_mut().value = ExactValue::Rational {
            numerator: gcd,
            denominator: context.exact_one().clone(),
        };
        (
            self,
            Self::integer(&context, lhs_cofactor),
            Self::integer(&context, rhs_cofactor),
        )
    }

    /// Returns whether two integer values divide exactly.
    pub fn is_divisible_by(&self, divisor: &Val) -> bool {
        self.assert_same_context(divisor);
        assert!(
            self.is_integer() && divisor.is_integer(),
            "expecting two integers"
        );
        let ExactValue::Rational {
            numerator: dividend,
            ..
        } = self.value()
        else {
            unreachable!()
        };
        let ExactValue::Rational {
            numerator: divisor, ..
        } = divisor.value()
        else {
            unreachable!()
        };
        dividend.is_divisible_by(divisor)
    }

    /// Returns the floored integer remainder, whose sign follows the divisor.
    pub fn mod_floor(mut self, other: Val) -> Val {
        self.assert_same_context(&other);
        assert!(
            self.is_integer() && other.is_integer(),
            "expecting two integers"
        );
        assert!(!other.is_zero(), "modulo by zero");
        let ExactValue::Rational { numerator: lhs, .. } = self.value() else {
            unreachable!()
        };
        let ExactValue::Rational { numerator: rhs, .. } = other.value() else {
            unreachable!()
        };
        let (_, remainder) = Integer::div_rem_floor(lhs, rhs);
        let ExactValue::Rational { numerator, .. } = &mut self.handle.make_mut().value else {
            unreachable!()
        };
        *numerator = remainder;
        self
    }

    fn new(context: &Context, value: ExactValue) -> Self {
        Self {
            handle: CowHandle::new(ValData {
                context: context.clone(),
                value,
            }),
        }
    }

    fn integer(context: &Context, numerator: Integer) -> Self {
        Self::new(
            context,
            ExactValue::Rational {
                numerator,
                denominator: context.exact_one().clone(),
            },
        )
    }

    fn rational(context: &Context, mut numerator: Integer, mut denominator: Integer) -> Self {
        if denominator.is_zero() {
            return match numerator.sign() {
                Ordering::Less => Self::neg_infty(context),
                Ordering::Equal => Self::nan(context),
                Ordering::Greater => Self::infty(context),
            };
        }
        context.normalize_rational(&mut numerator, &mut denominator);
        Self::new(
            context,
            ExactValue::Rational {
                numerator,
                denominator,
            },
        )
    }

    #[inline]
    fn value(&self) -> &ExactValue {
        &self.handle.get().value
    }

    #[inline]
    fn is_infinite(&self) -> bool {
        matches!(
            self.value(),
            ExactValue::PositiveInfinity | ExactValue::NegativeInfinity
        )
    }

    #[inline]
    fn assert_same_context(&self, other: &Val) {
        assert!(
            self.ctx().same_context(other.ctx()),
            "values belong to different Contexts"
        );
    }

    fn set_nan(mut self) -> Self {
        self.handle.make_mut().value = ExactValue::NaN;
        self
    }

    fn set_zero(mut self) -> Self {
        let zero = self.ctx().exact_zero().clone();
        let one = self.ctx().exact_one().clone();
        self.handle.make_mut().value = ExactValue::Rational {
            numerator: zero,
            denominator: one,
        };
        self
    }

    fn negate(mut self) -> Self {
        if self.is_nan() || self.is_zero() {
            return self;
        }
        match &mut self.handle.make_mut().value {
            ExactValue::Rational { numerator, .. } => numerator.neg_assign(),
            value @ ExactValue::PositiveInfinity => {
                *value = ExactValue::NegativeInfinity;
            }
            value @ ExactValue::NegativeInfinity => {
                *value = ExactValue::PositiveInfinity;
            }
            ExactValue::NaN => unreachable!(),
        }
        self
    }

    fn add_value(mut self, other: Val) -> Val {
        self.assert_same_context(&other);
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        if (self.is_infty() && other.is_neg_infty()) || (self.is_neg_infty() && other.is_infty()) {
            return self.set_nan();
        }
        if self.is_infinite() {
            return self;
        }
        if other.is_infinite() {
            return other;
        }
        if self.is_zero() {
            return other;
        }
        if other.is_zero() {
            return self;
        }

        let context = self.ctx().clone();
        let ExactValue::Rational {
            numerator: rhs_numerator,
            denominator: rhs_denominator,
        } = other.value()
        else {
            unreachable!()
        };
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        if denominator.is_one() && rhs_denominator.is_one() {
            numerator.add_assign(rhs_numerator);
            return self;
        }
        if denominator == rhs_denominator {
            numerator.add_assign(rhs_numerator);
        } else {
            numerator.mul_assign(rhs_denominator);
            numerator.add_mul(rhs_numerator, denominator);
            denominator.mul_assign(rhs_denominator);
        }
        context.normalize_rational(numerator, denominator);
        self
    }

    fn sub_value(mut self, other: Val) -> Val {
        self.assert_same_context(&other);
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        if (self.is_infty() && other.is_infty()) || (self.is_neg_infty() && other.is_neg_infty()) {
            return self.set_nan();
        }
        if self.is_infinite() {
            return self;
        }
        if other.is_infinite() {
            return other.negate();
        }
        if other.is_zero() {
            return self;
        }
        if self.is_zero() {
            return other.negate();
        }

        let context = self.ctx().clone();
        let ExactValue::Rational {
            numerator: rhs_numerator,
            denominator: rhs_denominator,
        } = other.value()
        else {
            unreachable!()
        };
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        if denominator.is_one() && rhs_denominator.is_one() {
            numerator.sub_assign(rhs_numerator);
            return self;
        }
        if denominator == rhs_denominator {
            numerator.sub_assign(rhs_numerator);
        } else {
            numerator.mul_assign(rhs_denominator);
            numerator.sub_mul(rhs_numerator, denominator);
            denominator.mul_assign(rhs_denominator);
        }
        context.normalize_rational(numerator, denominator);
        self
    }

    fn mul_value(mut self, other: Val) -> Val {
        self.assert_same_context(&other);
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        if (self.is_infinite() && other.is_zero()) || (self.is_zero() && other.is_infinite()) {
            return self.set_nan();
        }
        if self.is_zero() {
            return self;
        }
        if other.is_zero() {
            return other;
        }
        if self.is_infinite() {
            return if other.is_negative() {
                self.negate()
            } else {
                self
            };
        }
        if other.is_infinite() {
            return if self.is_negative() {
                other.negate()
            } else {
                other
            };
        }

        let context = self.ctx().clone();
        let ExactValue::Rational {
            numerator: rhs_numerator,
            denominator: rhs_denominator,
        } = other.value()
        else {
            unreachable!()
        };
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        numerator.mul_assign(rhs_numerator);
        denominator.mul_assign(rhs_denominator);
        context.normalize_rational(numerator, denominator);
        self
    }

    fn div_value(mut self, other: Val) -> Val {
        self.assert_same_context(&other);
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        if other.is_zero() || (self.is_infinite() && other.is_infinite()) {
            return self.set_nan();
        }
        if self.is_zero() {
            return self;
        }
        if self.is_infinite() {
            return if other.is_negative() {
                self.negate()
            } else {
                self
            };
        }
        if other.is_infinite() {
            return self.set_zero();
        }

        let context = self.ctx().clone();
        let ExactValue::Rational {
            numerator: rhs_numerator,
            denominator: rhs_denominator,
        } = other.value()
        else {
            unreachable!()
        };
        let ExactValue::Rational {
            numerator,
            denominator,
        } = &mut self.handle.make_mut().value
        else {
            unreachable!()
        };
        denominator.mul_assign(rhs_numerator);
        numerator.mul_assign(rhs_denominator);
        context.normalize_rational(numerator, denominator);
        self
    }
}

impl Clone for Val {
    /// Increments one non-atomic reference count without cloning exact integers.
    #[inline]
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl Parse for Val {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        private::syntax::parse_complete(text, "value", |parser| {
            Self::parse_from_parser(ctx, parser)
        })
    }
}

impl PartialEq for Val {
    fn eq(&self, other: &Self) -> bool {
        match (self.value(), other.value()) {
            (ExactValue::NaN, _) | (_, ExactValue::NaN) => false,
            (ExactValue::PositiveInfinity, ExactValue::PositiveInfinity)
            | (ExactValue::NegativeInfinity, ExactValue::NegativeInfinity) => true,
            (
                ExactValue::Rational {
                    numerator: lhs_numerator,
                    denominator: lhs_denominator,
                },
                ExactValue::Rational {
                    numerator: rhs_numerator,
                    denominator: rhs_denominator,
                },
            ) => lhs_numerator == rhs_numerator && lhs_denominator == rhs_denominator,
            _ => false,
        }
    }

    fn ne(&self, other: &Self) -> bool {
        match (self.value(), other.value()) {
            // isl_val_ne deliberately returns false when either operand is
            // NaN; it is not the logical negation of isl_val_eq.
            (ExactValue::NaN, _) | (_, ExactValue::NaN) => false,
            _ => !self.eq(other),
        }
    }
}

impl PartialOrd for Val {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        match (self.value(), other.value()) {
            (ExactValue::NaN, _) | (_, ExactValue::NaN) => None,
            (ExactValue::PositiveInfinity, ExactValue::PositiveInfinity)
            | (ExactValue::NegativeInfinity, ExactValue::NegativeInfinity) => Some(Ordering::Equal),
            (ExactValue::NegativeInfinity, _) | (_, ExactValue::PositiveInfinity) => {
                Some(Ordering::Less)
            }
            (ExactValue::PositiveInfinity, _) | (_, ExactValue::NegativeInfinity) => {
                Some(Ordering::Greater)
            }
            (
                ExactValue::Rational {
                    numerator: lhs_numerator,
                    denominator: lhs_denominator,
                },
                ExactValue::Rational {
                    numerator: rhs_numerator,
                    denominator: rhs_denominator,
                },
            ) => {
                if lhs_denominator == rhs_denominator {
                    Some(lhs_numerator.cmp(rhs_numerator))
                } else {
                    Some(Integer::product_difference_sign(
                        lhs_numerator,
                        rhs_denominator,
                        rhs_numerator,
                        lhs_denominator,
                    ))
                }
            }
        }
    }
}

impl DefaultFormat for Val {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        match self.value() {
            ExactValue::Rational {
                numerator,
                denominator,
            } => {
                sink.write_display(numerator)?;
                if !denominator.is_one() {
                    sink.write_display("/")?;
                    sink.write_display(denominator)?;
                }
                Ok(())
            }
            ExactValue::PositiveInfinity => sink.write_display("infty"),
            ExactValue::NegativeInfinity => sink.write_display("-infty"),
            ExactValue::NaN => sink.write_display("NaN"),
        }
    }
}

impl fmt::Display for Val {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl fmt::Debug for Val {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "Val({self})")
    }
}

impl private::Sealed for Val {}
impl private::Sealed for &Val {}

impl IntoVal for Val {
    fn into_val(self, ctx: &Context) -> Val {
        assert!(
            self.ctx().same_context(ctx),
            "value belongs to a different Context"
        );
        self
    }
}

impl IntoVal for &Val {
    fn into_val(self, ctx: &Context) -> Val {
        assert!(
            self.ctx().same_context(ctx),
            "value belongs to a different Context"
        );
        self.clone()
    }
}

macro_rules! impl_integer_into_val {
    ($($integer:ty),+ $(,)?) => {
        $(
            impl private::Sealed for $integer {}

            impl IntoVal for $integer {
                #[inline]
                fn into_val(self, ctx: &Context) -> Val {
                    Val::integer(ctx, Integer::from(self))
                }
            }
        )+
    };
}

impl_integer_into_val!(
    i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize
);

macro_rules! impl_binary_operator {
    ($trait:ident, $method:ident, $operation:ident) => {
        impl<R: IntoVal> $trait<R> for Val {
            type Output = Val;

            #[inline]
            fn $method(self, rhs: R) -> Val {
                let rhs = rhs.into_val(self.ctx());
                self.$operation(rhs)
            }
        }

        impl<R: IntoVal> $trait<R> for &Val {
            type Output = Val;

            #[inline]
            fn $method(self, rhs: R) -> Val {
                let rhs = rhs.into_val(self.ctx());
                self.clone().$operation(rhs)
            }
        }
    };
}

impl_binary_operator!(Add, add, add_value);
impl_binary_operator!(Sub, sub, sub_value);
impl_binary_operator!(Mul, mul, mul_value);
impl_binary_operator!(Div, div, div_value);

impl Neg for Val {
    type Output = Val;

    #[inline]
    fn neg(self) -> Val {
        self.negate()
    }
}

impl Neg for &Val {
    type Output = Val;

    #[inline]
    fn neg(self) -> Val {
        self.clone().negate()
    }
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    use super::*;

    assert_not_impl_any!(Val: Send, Sync);

    fn val(context: &Context, text: &str) -> Val {
        Val::parse(context, text).unwrap()
    }

    #[test]
    fn parsing_normalizes_finite_and_non_finite_values() {
        let context = Context::new();
        assert_eq!(val(&context, " -42 / 56 # reduced\n").to_string(), "-3/4");
        assert_eq!(val(&context, "2/0").to_string(), "infty");
        assert_eq!(val(&context, "-2/0").to_string(), "-infty");
        assert!(val(&context, "0/0").is_nan());
        assert!(val(&context, "NaN").is_nan());
        assert!(val(&context, "- infty").is_neg_infty());

        let error = Val::parse(&context, "1/").unwrap_err();
        assert!(matches!(error.kind(), ParseErrorKind::UnexpectedEnd { .. }));
        assert_eq!(error.span().byte_range(), 2..2);
        assert_eq!(error.contexts(), ["value"]);
    }

    #[test]
    fn predicates_and_conversion_boundaries_are_exact() {
        let context = Context::new();
        let integer = Val::from_i64(&context, -1);
        assert!(integer.is_integer());
        assert!(integer.is_rational());
        assert!(integer.is_neg_one());
        assert!(integer.is_negative());
        assert!(integer.is_non_positive());
        assert_eq!(integer.sign(), Some(Ordering::Less));
        assert_eq!(integer.num_i64(), Some(-1));
        assert_eq!(integer.den_i64(), Some(1));
        assert_eq!(integer.denominator().unwrap(), Val::one(&context));

        let huge = val(&context, "184467440737095516160/3");
        assert_eq!(huge.num_i64(), None);
        assert_eq!(huge.den_i64(), Some(3));
        assert!(catch_unwind(AssertUnwindSafe(|| Val::infty(&context).to_f64())).is_err());
        assert!(catch_unwind(AssertUnwindSafe(|| Val::nan(&context).to_f64())).is_err());
        assert!(!Val::nan(&context).is_non_negative());
        assert!(!Val::nan(&context).is_non_positive());
        assert_eq!(Val::nan(&context).sign(), None);
        assert!(!(Val::nan(&context) != Val::zero(&context)));
        assert!(!(Val::zero(&context) != Val::nan(&context)));
        assert!(!(Val::nan(&context) != Val::nan(&context)));
    }

    #[test]
    fn arithmetic_normalizes_and_matches_special_value_rules() {
        let context = Context::new();
        assert_eq!(
            (&val(&context, "1/6") + &val(&context, "1/3")).to_string(),
            "1/2"
        );
        assert_eq!(
            (val(&context, "7/10") - val(&context, "1/5")).to_string(),
            "1/2"
        );
        assert_eq!(
            (val(&context, "6/35") * val(&context, "14/15")).to_string(),
            "4/25"
        );
        assert_eq!(
            (val(&context, "6/35") / val(&context, "9/14")).to_string(),
            "4/15"
        );
        assert_eq!(val(&context, "3/4").inv().to_string(), "4/3");
        assert_eq!(val(&context, "-3/4").inv().to_string(), "-4/3");
        assert!(Val::zero(&context).inv().is_nan());
        assert!(Val::infty(&context).inv().is_zero());

        assert!((Val::infty(&context) + Val::neg_infty(&context)).is_nan());
        assert!((Val::infty(&context) - Val::infty(&context)).is_nan());
        assert!((Val::infty(&context) * Val::zero(&context)).is_nan());
        assert!((Val::infty(&context) / Val::infty(&context)).is_nan());
        assert!((Val::one(&context) / Val::zero(&context)).is_nan());
        assert!((Val::neg_infty(&context) * -2_i32).is_infty());
        assert!((Val::infty(&context) / -2_i32).is_neg_infty());
        assert!((Val::one(&context) / Val::infty(&context)).is_zero());
    }

    #[test]
    fn rounding_and_power_use_all_sign_quadrants() {
        let context = Context::new();
        assert_eq!(val(&context, "-7/3").floor().to_string(), "-3");
        assert_eq!(val(&context, "-7/3").ceil().to_string(), "-2");
        assert_eq!(val(&context, "-7/3").trunc().to_string(), "-2");
        assert_eq!(val(&context, "7/3").floor().to_string(), "2");
        assert_eq!(val(&context, "7/3").ceil().to_string(), "3");
        assert_eq!(Val::from_i64(&context, 12).pow2().to_string(), "4096");
        assert_eq!(Val::from_i64(&context, -5).pow2().to_string(), "1/32");
    }

    #[test]
    fn comparison_is_context_independent_and_nan_is_unordered() {
        let first = Context::new();
        let second = Context::new();
        assert_eq!(val(&first, "2/3"), val(&second, "4/6"));
        assert!(val(&first, "-7/8") < val(&second, "-3/4"));
        assert!(Val::neg_infty(&first) < val(&second, "-999999999999999999"));
        assert!(Val::infty(&first) > val(&second, "999999999999999999"));
        let nan = Val::nan(&first);
        assert_ne!(nan, nan);
        assert_eq!(nan.partial_cmp(&Val::zero(&second)), None);
        assert!(Val::infty(&first).abs_eq(&Val::neg_infty(&second)));
        assert!(val(&first, "-3/5").abs_eq(&val(&second, "3/5")));
    }

    #[test]
    fn gcd_modulo_and_bezout_follow_isl_integer_semantics() {
        let context = Context::new();
        assert_eq!(
            val(&context, "84").gcd(val(&context, "-30")).to_string(),
            "6"
        );
        assert_eq!(
            val(&context, "-6").gcd(val(&context, "-6")).to_string(),
            "-6"
        );
        assert_eq!(
            val(&context, "-17")
                .mod_floor(val(&context, "5"))
                .to_string(),
            "3"
        );
        assert_eq!(
            val(&context, "17")
                .mod_floor(val(&context, "-5"))
                .to_string(),
            "-3"
        );
        assert!(val(&context, "84").is_divisible_by(&val(&context, "-7")));
        assert!(Val::zero(&context).is_divisible_by(&Val::zero(&context)));

        for (lhs, rhs) in [(84, 30), (-84, 30), (84, -30), (0, 0), (0, 7), (7, 0)] {
            let (gcd, x, y) = Val::from_i64(&context, lhs).gcdext(Val::from_i64(&context, rhs));
            assert_eq!(
                &Val::from_i64(&context, lhs) * &x + (&Val::from_i64(&context, rhs) * &y),
                gcd
            );
            assert!(gcd.is_non_negative());
        }
    }

    #[test]
    fn small_rational_grid_matches_independent_i128_arithmetic() {
        fn gcd(mut lhs: i128, mut rhs: i128) -> i128 {
            lhs = lhs.abs();
            rhs = rhs.abs();
            while rhs != 0 {
                (lhs, rhs) = (rhs, lhs % rhs);
            }
            lhs
        }

        fn canonical(mut numerator: i128, mut denominator: i128) -> String {
            if denominator < 0 {
                numerator = -numerator;
                denominator = -denominator;
            }
            let factor = gcd(numerator, denominator);
            numerator /= factor;
            denominator /= factor;
            if denominator == 1 {
                numerator.to_string()
            } else {
                format!("{numerator}/{denominator}")
            }
        }

        let context = Context::new();
        for lhs_numerator in -5_i128..=5 {
            for lhs_denominator in 1_i128..=5 {
                let lhs = val(&context, &format!("{lhs_numerator}/{lhs_denominator}"));
                assert_eq!(
                    lhs.clone().floor().to_string(),
                    lhs_numerator.div_euclid(lhs_denominator).to_string()
                );
                assert_eq!(
                    lhs.clone().ceil().to_string(),
                    (-(-lhs_numerator).div_euclid(lhs_denominator)).to_string()
                );
                assert_eq!(
                    lhs.clone().trunc().to_string(),
                    (lhs_numerator / lhs_denominator).to_string()
                );

                for rhs_numerator in -5_i128..=5 {
                    for rhs_denominator in 1_i128..=5 {
                        let rhs = val(&context, &format!("{rhs_numerator}/{rhs_denominator}"));
                        assert_eq!(
                            (&lhs + &rhs).to_string(),
                            canonical(
                                lhs_numerator * rhs_denominator + rhs_numerator * lhs_denominator,
                                lhs_denominator * rhs_denominator,
                            )
                        );
                        assert_eq!(
                            (&lhs - &rhs).to_string(),
                            canonical(
                                lhs_numerator * rhs_denominator - rhs_numerator * lhs_denominator,
                                lhs_denominator * rhs_denominator,
                            )
                        );
                        assert_eq!(
                            (&lhs * &rhs).to_string(),
                            canonical(
                                lhs_numerator * rhs_numerator,
                                lhs_denominator * rhs_denominator,
                            )
                        );
                        if rhs_numerator != 0 {
                            assert_eq!(
                                (&lhs / &rhs).to_string(),
                                canonical(
                                    lhs_numerator * rhs_denominator,
                                    lhs_denominator * rhs_numerator,
                                )
                            );
                        }
                        assert_eq!(
                            lhs.partial_cmp(&rhs),
                            Some(
                                (lhs_numerator * rhs_denominator)
                                    .cmp(&(rhs_numerator * lhs_denominator))
                            )
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn chunks_round_trip_with_padding_and_zero_chunk() {
        let context = Context::new();
        let source = if cfg!(target_endian = "little") {
            [0x78, 0x56, 0x34, 0x12, 0xab, 0xcd]
        } else {
            [0x56, 0x78, 0x12, 0x34, 0xcd, 0xab]
        };
        let value = Val::from_chunks(&context, 2, &source);
        assert_eq!(value.abs_num_chunks(2), Some(source.to_vec()));
        assert_eq!(Val::zero(&context).abs_num_chunks(4), Some(vec![0; 4]));
        assert_eq!(Val::infty(&context).abs_num_chunks(4), None);
    }

    #[test]
    fn all_operator_ownership_combinations_and_primitive_widths_work() {
        let context = Context::new();
        let one = Val::one(&context);
        let two = Val::from_i64(&context, 2);
        assert_eq!((&one + &two).to_string(), "3");
        assert_eq!((&one + two.clone()).to_string(), "3");
        assert_eq!((one.clone() + &two).to_string(), "3");
        assert_eq!((one.clone() + two).to_string(), "3");
        assert_eq!((&one + i128::MAX).num_i64(), None);
        assert_eq!(
            (&one + u128::MAX).to_string(),
            "340282366920938463463374607431768211456"
        );
        assert_eq!((-&one).to_string(), "-1");
    }

    #[test]
    fn consuming_operations_reject_mixed_contexts() {
        let first = Context::new();
        let second = Context::new();
        let panic = catch_unwind(AssertUnwindSafe(|| {
            let _ = black_box(Val::one(&first) + Val::one(&second));
        }))
        .unwrap_err();
        assert_eq!(
            panic.downcast_ref::<&str>().copied(),
            Some("value belongs to a different Context")
        );
    }

    #[test]
    fn clone_is_allocation_free_and_mutation_is_copy_on_write() {
        let context = Context::new();
        let original = val(&context, "1000000000000000000000000000001/7");
        let allocations = measure(|| {
            let _ = black_box(original.clone());
        });
        assert_eq!(allocations.count_total, 0);

        let unique = val(&context, "1000000000000000000000000000001/7");
        let allocations = measure(|| {
            let _ = black_box(-unique);
        });
        assert_eq!(allocations.count_total, 0);

        let shared = original.clone();
        assert!(original.handle.ptr_eq(&shared.handle));
        let negated = -shared;
        assert!(!original.handle.ptr_eq(&negated.handle));
        assert_eq!(original.to_string(), "1000000000000000000000000000001/7");
        assert_eq!(negated.to_string(), "-1000000000000000000000000000001/7");
    }

    #[test]
    fn min_max_and_formatting_propagate_nan() {
        let context = Context::new();
        assert_eq!(
            val(&context, "2/3").min(val(&context, "3/4")).to_string(),
            "2/3"
        );
        assert_eq!(
            val(&context, "2/3").max(val(&context, "3/4")).to_string(),
            "3/4"
        );
        assert!(Val::nan(&context).min(Val::one(&context)).is_nan());
        assert_eq!(format!("{:?}", val(&context, "-2/3")), "Val(-2/3)");
    }
}
