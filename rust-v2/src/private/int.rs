//! Exact-integer substrate.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::str::FromStr;

use rug::integer::Order;
use rug::ops::NegAssign;
use rug::{Assign, Complete, Integer as BackendInteger};

/// A backend-independent exact signed integer.
///
/// This adapter is the only production module allowed to name Rug's integer
/// type. Its mutating operations assign into an existing destination so dense
/// coefficient code can reuse backend allocations.
#[derive(Clone, Default, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Integer(BackendInteger);

/// The reason a decimal integer lexeme is invalid.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ParseIntegerError {
    /// The input contains no bytes.
    Empty,
    /// A sign is not followed by a digit.
    MissingDigits,
    /// A non-decimal byte occurs at the given byte offset.
    InvalidDigit { offset: usize },
}

impl Integer {
    /// Returns zero.
    #[inline]
    pub(crate) fn zero() -> Self {
        Self(BackendInteger::new())
    }

    /// Returns one.
    #[inline]
    pub(crate) fn one() -> Self {
        Self(BackendInteger::from(1))
    }

    /// Returns $2^\text{exponent}$.
    #[inline]
    pub(crate) fn pow2(exponent: u32) -> Self {
        Self(BackendInteger::from(1) << exponent)
    }

    /// Builds a non-negative integer from little-endian magnitude bytes.
    #[inline]
    pub(crate) fn from_unsigned_bytes_le(bytes: &[u8]) -> Self {
        Self(BackendInteger::from_digits(bytes, Order::Lsf))
    }

    /// Returns canonical little-endian bytes of the absolute value.
    #[inline]
    pub(crate) fn abs_bytes_le(&self) -> Vec<u8> {
        self.0.to_digits(Order::Lsf)
    }

    /// Parses one strict signed decimal lexeme.
    pub(crate) fn parse_decimal(text: &str) -> Result<Self, ParseIntegerError> {
        let bytes = text.as_bytes();
        if bytes.is_empty() {
            return Err(ParseIntegerError::Empty);
        }
        let first_digit = usize::from(matches!(bytes[0], b'+' | b'-'));
        if first_digit == bytes.len() {
            return Err(ParseIntegerError::MissingDigits);
        }
        if let Some((offset, _)) = bytes
            .iter()
            .enumerate()
            .skip(first_digit)
            .find(|(_, byte)| !byte.is_ascii_digit())
        {
            return Err(ParseIntegerError::InvalidDigit { offset });
        }

        let parsed = BackendInteger::parse_radix(text, 10)
            .expect("validated decimal lexeme must be accepted by Rug");
        Ok(Self(parsed.complete()))
    }

    /// Writes the canonical decimal representation.
    #[inline]
    pub(crate) fn write_decimal<W: fmt::Write + ?Sized>(&self, output: &mut W) -> fmt::Result {
        write!(output, "{}", self.0)
    }

    /// Replaces this value while retaining its destination allocation.
    #[inline]
    pub(crate) fn assign(&mut self, source: &Self) {
        self.0.assign(&source.0);
    }

    /// Replaces this value with a signed native integer.
    #[inline]
    pub(crate) fn assign_i64(&mut self, source: i64) {
        self.0.assign(source);
    }

    /// Replaces this value with an unsigned native integer.
    #[inline]
    pub(crate) fn assign_u64(&mut self, source: u64) {
        self.0.assign(source);
    }

    /// Exchanges two destination allocations and values.
    #[inline]
    pub(crate) fn swap(&mut self, other: &mut Self) {
        std::mem::swap(&mut self.0, &mut other.0);
    }

    /// Assigns the absolute value of `source`.
    #[inline]
    pub(crate) fn set_abs(&mut self, source: &Self) {
        self.0.assign(source.0.abs_ref());
    }

    /// Assigns the negation of `source`.
    #[inline]
    pub(crate) fn set_neg(&mut self, source: &Self) {
        self.0.assign(-&source.0);
    }

    /// Negates this value in place.
    #[inline]
    pub(crate) fn neg_assign(&mut self) {
        self.0.neg_assign();
    }

    /// Assigns `lhs + rhs`.
    #[inline]
    pub(crate) fn set_add(&mut self, lhs: &Self, rhs: &Self) {
        self.0.assign(&lhs.0 + &rhs.0);
    }

    /// Adds `rhs` in place.
    #[inline]
    pub(crate) fn add_assign(&mut self, rhs: &Self) {
        self.0 += &rhs.0;
    }

    /// Adds a signed native integer in place.
    #[inline]
    pub(crate) fn add_i64_assign(&mut self, rhs: i64) {
        self.0 += rhs;
    }

    /// Assigns `lhs - rhs`.
    #[inline]
    pub(crate) fn set_sub(&mut self, lhs: &Self, rhs: &Self) {
        self.0.assign(&lhs.0 - &rhs.0);
    }

    /// Subtracts `rhs` in place.
    #[inline]
    pub(crate) fn sub_assign(&mut self, rhs: &Self) {
        self.0 -= &rhs.0;
    }

    /// Assigns `lhs * rhs`.
    #[inline]
    pub(crate) fn set_mul(&mut self, lhs: &Self, rhs: &Self) {
        self.0.assign(&lhs.0 * &rhs.0);
    }

    /// Multiplies by `rhs` in place.
    #[inline]
    pub(crate) fn mul_assign(&mut self, rhs: &Self) {
        self.0 *= &rhs.0;
    }

    /// Multiplies by a signed native integer in place.
    #[inline]
    pub(crate) fn mul_i64_assign(&mut self, rhs: i64) {
        self.0 *= rhs;
    }

    /// Multiplies by a power of two in place.
    #[inline]
    pub(crate) fn mul_pow2_assign(&mut self, exponent: usize) {
        self.0 <<= exponent;
    }

    /// Adds `lhs * rhs` without materializing the product.
    #[inline]
    pub(crate) fn add_mul(&mut self, lhs: &Self, rhs: &Self) {
        self.0 += &lhs.0 * &rhs.0;
    }

    /// Subtracts `lhs * rhs` without materializing the product.
    #[inline]
    pub(crate) fn sub_mul(&mut self, lhs: &Self, rhs: &Self) {
        self.0 -= &lhs.0 * &rhs.0;
    }

    /// Assigns the non-negative greatest common divisor.
    #[inline]
    pub(crate) fn set_gcd(&mut self, lhs: &Self, rhs: &Self) {
        self.0.assign(lhs.0.gcd_ref(&rhs.0));
    }

    /// Assigns the non-negative least common multiple.
    #[inline]
    pub(crate) fn set_lcm(&mut self, lhs: &Self, rhs: &Self) {
        self.0.assign(lhs.0.lcm_ref(&rhs.0));
    }

    /// Returns the gcd and the same canonical Bézout coefficients as C isl.
    pub(crate) fn extended_gcd(lhs: &Self, rhs: &Self) -> (Self, Self, Self) {
        let lhs_copy = lhs.clone();
        let rhs_copy = rhs.clone();
        let mut gcd = Self::zero();
        let mut divisor = Self::zero();
        let mut lhs_cofactor = Self::one();
        let mut rhs_cofactor = Self::zero();
        gcd.set_abs(&lhs_copy);
        divisor.set_abs(&rhs_copy);

        while divisor.sign() == Ordering::Greater {
            let (quotient, _) = Self::div_rem_floor(&gcd, &divisor);
            lhs_cofactor.sub_mul(&quotient, &rhs_cofactor);
            gcd.sub_mul(&quotient, &divisor);
            gcd.swap(&mut divisor);
            lhs_cofactor.swap(&mut rhs_cofactor);
        }

        if lhs_copy.is_zero() {
            lhs_cofactor.assign_i64(0);
        } else if lhs_copy.sign() == Ordering::Less {
            lhs_cofactor.neg_assign();
        }
        if rhs_copy.is_zero() {
            rhs_cofactor.assign_i64(0);
        } else {
            let mut residual = Self::zero();
            residual.set_mul(&lhs_copy, &lhs_cofactor);
            residual.neg_assign();
            residual.add_assign(&gcd);
            residual.div_exact_assign(&rhs_copy);
            rhs_cofactor = residual;
        }

        (gcd, lhs_cofactor, rhs_cofactor)
    }

    /// Assigns an exact quotient.
    ///
    /// Panics when the divisor is zero or the division is not exact.
    #[inline]
    pub(crate) fn set_div_exact(&mut self, dividend: &Self, divisor: &Self) {
        assert!(!divisor.is_zero(), "exact division by zero");
        assert!(
            dividend.is_divisible_by(divisor),
            "inexact exact-integer division"
        );
        self.0.assign(dividend.0.div_exact_ref(&divisor.0));
    }

    /// Divides this destination exactly in place.
    #[inline]
    pub(crate) fn div_exact_assign(&mut self, divisor: &Self) {
        assert!(!divisor.is_zero(), "exact division by zero");
        assert!(
            self.is_divisible_by(divisor),
            "inexact exact-integer division"
        );
        self.0.div_exact_mut(&divisor.0);
    }

    /// Returns a quotient rounded toward zero and its remainder.
    #[inline]
    pub(crate) fn div_rem_trunc(dividend: &Self, divisor: &Self) -> (Self, Self) {
        assert!(!divisor.is_zero(), "division by zero");
        let (quotient, remainder) = dividend.0.div_rem_ref(&divisor.0).complete();
        (Self(quotient), Self(remainder))
    }

    /// Assigns a quotient rounded toward zero and its remainder.
    #[inline]
    pub(crate) fn set_div_rem_trunc(
        quotient: &mut Self,
        remainder: &mut Self,
        dividend: &Self,
        divisor: &Self,
    ) {
        assert!(!divisor.is_zero(), "division by zero");
        (&mut quotient.0, &mut remainder.0).assign(dividend.0.div_rem_ref(&divisor.0));
    }

    /// Replaces this value with its truncating quotient and the divisor with
    /// the corresponding remainder.
    #[inline]
    pub(crate) fn div_rem_trunc_assign(&mut self, divisor_remainder: &mut Self) {
        assert!(!divisor_remainder.is_zero(), "division by zero");
        self.0.div_rem_mut(&mut divisor_remainder.0);
    }

    /// Returns a quotient rounded down and its remainder.
    #[inline]
    pub(crate) fn div_rem_floor(dividend: &Self, divisor: &Self) -> (Self, Self) {
        assert!(!divisor.is_zero(), "division by zero");
        let (quotient, remainder) = dividend.0.div_rem_floor_ref(&divisor.0).complete();
        (Self(quotient), Self(remainder))
    }

    /// Assigns a quotient rounded down and its remainder.
    #[inline]
    pub(crate) fn set_div_rem_floor(
        quotient: &mut Self,
        remainder: &mut Self,
        dividend: &Self,
        divisor: &Self,
    ) {
        assert!(!divisor.is_zero(), "division by zero");
        (&mut quotient.0, &mut remainder.0).assign(dividend.0.div_rem_floor_ref(&divisor.0));
    }

    /// Replaces this value with its floor quotient and the divisor with the
    /// corresponding remainder.
    #[inline]
    pub(crate) fn div_rem_floor_assign(&mut self, divisor_remainder: &mut Self) {
        assert!(!divisor_remainder.is_zero(), "division by zero");
        self.0.div_rem_floor_mut(&mut divisor_remainder.0);
    }

    /// Returns a quotient rounded up and its remainder.
    #[inline]
    pub(crate) fn div_rem_ceil(dividend: &Self, divisor: &Self) -> (Self, Self) {
        assert!(!divisor.is_zero(), "division by zero");
        let (quotient, remainder) = dividend.0.div_rem_ceil_ref(&divisor.0).complete();
        (Self(quotient), Self(remainder))
    }

    /// Assigns a quotient rounded up and its remainder.
    #[inline]
    pub(crate) fn set_div_rem_ceil(
        quotient: &mut Self,
        remainder: &mut Self,
        dividend: &Self,
        divisor: &Self,
    ) {
        assert!(!divisor.is_zero(), "division by zero");
        (&mut quotient.0, &mut remainder.0).assign(dividend.0.div_rem_ceil_ref(&divisor.0));
    }

    /// Replaces this value with its ceiling quotient and the divisor with the
    /// corresponding remainder.
    #[inline]
    pub(crate) fn div_rem_ceil_assign(&mut self, divisor_remainder: &mut Self) {
        assert!(!divisor_remainder.is_zero(), "division by zero");
        self.0.div_rem_ceil_mut(&mut divisor_remainder.0);
    }

    /// Returns whether this value is exactly divisible by `divisor`.
    ///
    /// As in GMP, zero is divisible by zero and no non-zero value is.
    #[inline]
    pub(crate) fn is_divisible_by(&self, divisor: &Self) -> bool {
        if divisor.is_zero() {
            return self.is_zero();
        }
        self.0.is_divisible(&divisor.0)
    }

    /// Replaces this value with its non-negative gcd with `other`.
    #[inline]
    pub(crate) fn gcd_assign(&mut self, other: &Self) {
        self.0.gcd_mut(&other.0);
    }

    /// Returns the sign of `lhs_a * lhs_b - rhs_a * rhs_b`.
    pub(crate) fn product_difference_sign(
        lhs_a: &Self,
        lhs_b: &Self,
        rhs_a: &Self,
        rhs_b: &Self,
    ) -> Ordering {
        let mut difference = Self::zero();
        difference.set_mul(lhs_a, lhs_b);
        difference.sub_mul(rhs_a, rhs_b);
        difference.sign()
    }

    /// Returns the sign as an ordering relative to zero.
    #[inline]
    pub(crate) fn sign(&self) -> Ordering {
        if self.0 < 0 {
            Ordering::Less
        } else if self.0 > 0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }

    /// Returns whether this value is zero.
    #[inline]
    pub(crate) fn is_zero(&self) -> bool {
        self.0 == 0
    }

    /// Returns whether this value is one.
    #[inline]
    pub(crate) fn is_one(&self) -> bool {
        self.0 == 1
    }

    /// Compares absolute values without allocating.
    #[inline]
    pub(crate) fn cmp_abs(&self, other: &Self) -> Ordering {
        self.0.cmp_abs(&other.0)
    }

    /// Converts to `i64` when representable.
    #[inline]
    pub(crate) fn to_i64(&self) -> Option<i64> {
        self.0.to_i64()
    }

    /// Converts to `u64` when representable.
    #[inline]
    pub(crate) fn to_u64(&self) -> Option<u64> {
        self.0.to_u64()
    }

    /// Converts to `i128` when representable.
    #[inline]
    pub(crate) fn to_i128(&self) -> Option<i128> {
        self.0.to_i128()
    }

    /// Converts to `u128` when representable.
    #[inline]
    pub(crate) fn to_u128(&self) -> Option<u128> {
        self.0.to_u128()
    }

    /// Converts to the nearest representable `f64`.
    #[inline]
    pub(crate) fn to_f64(&self) -> f64 {
        self.0.to_f64()
    }
}

impl fmt::Display for Integer {
    #[inline]
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, formatter)
    }
}

impl fmt::Debug for Integer {
    #[inline]
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

impl fmt::Display for ParseIntegerError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Empty => formatter.write_str("empty integer"),
            Self::MissingDigits => formatter.write_str("integer sign is not followed by digits"),
            Self::InvalidDigit { offset } => {
                write!(formatter, "invalid decimal digit at byte {offset}")
            }
        }
    }
}

impl std::error::Error for ParseIntegerError {}

impl FromStr for Integer {
    type Err = ParseIntegerError;

    #[inline]
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse_decimal(text)
    }
}

impl Hash for Integer {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let sign = match self.sign() {
            Ordering::Less => 0_u8,
            Ordering::Equal => 1,
            Ordering::Greater => 2,
        };
        let bits = self.0.significant_bits();
        let byte_count = bits.div_ceil(8);
        state.write(&[sign]);
        state.write(&u64::from(byte_count).to_le_bytes());

        let mut byte = 0_u8;
        let mut carry = self.sign() == Ordering::Less;
        for index in 0..byte_count * 8 {
            let source_bit = self.0.get_bit(index);
            let magnitude_bit = if self.sign() == Ordering::Less {
                let inverted = !source_bit;
                let bit = inverted ^ carry;
                carry &= inverted;
                bit
            } else {
                source_bit
            };
            byte |= u8::from(magnitude_bit) << (index % 8);
            if index % 8 == 7 {
                state.write(&[byte]);
                byte = 0;
            }
        }
    }
}

macro_rules! impl_from_primitive {
    ($($primitive:ty),+ $(,)?) => {
        $(
            impl From<$primitive> for Integer {
                #[inline]
                fn from(value: $primitive) -> Self {
                    Self(BackendInteger::from(value))
                }
            }
        )+
    };
}

impl_from_primitive!(
    i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize,
);

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Default)]
    struct ByteRecorder(Vec<u8>);

    impl Hasher for ByteRecorder {
        fn finish(&self) -> u64 {
            0
        }

        fn write(&mut self, bytes: &[u8]) {
            self.0.extend_from_slice(bytes);
        }
    }

    fn recorded_hash(value: &Integer) -> Vec<u8> {
        let mut recorder = ByteRecorder::default();
        value.hash(&mut recorder);
        recorder.0
    }

    fn expected_floor(numerator: i128, divisor: i128) -> (i128, i128) {
        let quotient = numerator / divisor;
        let remainder = numerator % divisor;
        if remainder != 0 && (remainder < 0) != (divisor < 0) {
            (quotient - 1, remainder + divisor)
        } else {
            (quotient, remainder)
        }
    }

    fn expected_ceil(numerator: i128, divisor: i128) -> (i128, i128) {
        let quotient = numerator / divisor;
        let remainder = numerator % divisor;
        if remainder != 0 && (remainder < 0) == (divisor < 0) {
            (quotient + 1, remainder - divisor)
        } else {
            (quotient, remainder)
        }
    }

    fn gcd_i128(mut lhs: i128, mut rhs: i128) -> i128 {
        lhs = lhs.abs();
        rhs = rhs.abs();
        while rhs != 0 {
            (lhs, rhs) = (rhs, lhs % rhs);
        }
        lhs
    }

    #[test]
    fn decimal_parse_format_and_chunks_are_exact() {
        let cases = [
            ("0", "0"),
            ("-0", "0"),
            ("+00042", "42"),
            ("-00042", "-42"),
            (
                "1234567890123456789012345678901234567890",
                "1234567890123456789012345678901234567890",
            ),
        ];
        for (input, canonical) in cases {
            let value = Integer::parse_decimal(input).unwrap();
            assert_eq!(value.to_string(), canonical);
            assert_eq!(Integer::parse_decimal(&value.to_string()).unwrap(), value);
            let mut output = String::new();
            value.write_decimal(&mut output).unwrap();
            assert_eq!(output, canonical);
        }

        assert_eq!(Integer::parse_decimal(""), Err(ParseIntegerError::Empty));
        assert_eq!(
            Integer::parse_decimal("+"),
            Err(ParseIntegerError::MissingDigits)
        );
        assert_eq!(
            Integer::parse_decimal("-"),
            Err(ParseIntegerError::MissingDigits)
        );
        assert_eq!(
            Integer::parse_decimal("1_0"),
            Err(ParseIntegerError::InvalidDigit { offset: 1 })
        );
        assert_eq!(
            Integer::parse_decimal(" 1"),
            Err(ParseIntegerError::InvalidDigit { offset: 0 })
        );
        assert_eq!(
            Integer::parse_decimal("1 "),
            Err(ParseIntegerError::InvalidDigit { offset: 1 })
        );

        let bytes = [0x02, 0x01, 0xff];
        let magnitude = Integer::from_unsigned_bytes_le(&bytes);
        assert_eq!(magnitude.abs_bytes_le(), bytes);
        let mut negative = magnitude.clone();
        negative.neg_assign();
        assert_eq!(negative.abs_bytes_le(), bytes);
        assert_eq!(Integer::from_unsigned_bytes_le(&[]), Integer::zero());
    }

    #[test]
    fn destination_operations_cover_large_values_and_cancellation() {
        let large = Integer::parse_decimal("10000000000000000000000000000000000000000").unwrap();
        let seven = Integer::from(7);
        let mut accumulator =
            Integer::parse_decimal("-70000000000000000000000000000000000000000").unwrap();
        accumulator.add_mul(&large, &seven);
        assert!(accumulator.is_zero());
        accumulator.sub_mul(&large, &seven);
        assert_eq!(
            accumulator.to_string(),
            "-70000000000000000000000000000000000000000"
        );

        let mut destination = Integer::zero();
        destination.set_add(&Integer::from(12), &Integer::from(-5));
        assert_eq!(destination, Integer::from(7));
        destination.add_assign(&Integer::from(8));
        destination.add_i64_assign(-3);
        assert_eq!(destination, Integer::from(12));
        destination.set_sub(&Integer::from(-4), &Integer::from(9));
        destination.sub_assign(&Integer::from(-2));
        assert_eq!(destination, Integer::from(-11));
        destination.set_mul(&Integer::from(-11), &Integer::from(-3));
        destination.mul_assign(&Integer::from(2));
        destination.mul_i64_assign(-1);
        assert_eq!(destination, Integer::from(-66));
        destination.mul_pow2_assign(3);
        assert_eq!(destination, Integer::from(-528));

        let mut copy = Integer::one();
        copy.assign(&large);
        assert_eq!(copy, large);
        copy.assign_i64(-9);
        assert_eq!(copy, Integer::from(-9));
        copy.assign_u64(u64::MAX);
        assert_eq!(copy.to_u64(), Some(u64::MAX));

        let mut lhs = Integer::from(1);
        let mut rhs = Integer::from(2);
        lhs.swap(&mut rhs);
        assert_eq!((lhs, rhs), (Integer::from(2), Integer::from(1)));

        let source = Integer::from(-17);
        let mut absolute = Integer::zero();
        let mut negated = Integer::zero();
        absolute.set_abs(&source);
        negated.set_neg(&source);
        assert_eq!(absolute, Integer::from(17));
        assert_eq!(negated, Integer::from(17));
    }

    #[test]
    fn gcd_lcm_exact_division_and_bezout_are_canonical() {
        let cases = [
            (0, 0, 0, 0),
            (0, -18, 18, 0),
            (-24, 0, 24, 0),
            (-24, 18, 6, 72),
            (24, -18, 6, 72),
        ];
        for (lhs, rhs, expected_gcd, expected_lcm) in cases {
            let lhs = Integer::from(lhs);
            let rhs = Integer::from(rhs);
            let mut gcd = Integer::from(99);
            let mut lcm = Integer::from(99);
            gcd.set_gcd(&lhs, &rhs);
            lcm.set_lcm(&lhs, &rhs);
            assert_eq!(gcd, Integer::from(expected_gcd));
            assert_eq!(lcm, Integer::from(expected_lcm));
        }

        let mut quotient = Integer::zero();
        quotient.set_div_exact(&Integer::from(-84), &Integer::from(7));
        assert_eq!(quotient, Integer::from(-12));

        let lhs = Integer::from(240);
        let rhs = Integer::from(46);
        let (gcd, lhs_cofactor, rhs_cofactor) = Integer::extended_gcd(&lhs, &rhs);
        assert_eq!(gcd, Integer::from(2));
        let mut identity = Integer::zero();
        identity.add_mul(&lhs, &lhs_cofactor);
        identity.add_mul(&rhs, &rhs_cofactor);
        assert_eq!(identity, gcd);
    }

    #[test]
    #[should_panic(expected = "inexact exact-integer division")]
    fn exact_division_rejects_a_remainder() {
        let mut quotient = Integer::zero();
        quotient.set_div_exact(&Integer::from(7), &Integer::from(3));
    }

    #[test]
    fn every_division_rounding_mode_obeys_its_identity() {
        for numerator in -200_i128..=200 {
            for divisor in -23_i128..=23 {
                if divisor == 0 {
                    continue;
                }
                let numerator_value = Integer::from(numerator);
                let divisor_value = Integer::from(divisor);

                let expected_trunc = (numerator / divisor, numerator % divisor);
                let expected_floor = expected_floor(numerator, divisor);
                let expected_ceil = expected_ceil(numerator, divisor);

                let trunc = Integer::div_rem_trunc(&numerator_value, &divisor_value);
                let floor = Integer::div_rem_floor(&numerator_value, &divisor_value);
                let ceil = Integer::div_rem_ceil(&numerator_value, &divisor_value);
                assert_eq!(
                    (trunc.0.to_i128().unwrap(), trunc.1.to_i128().unwrap()),
                    expected_trunc
                );
                assert_eq!(
                    (floor.0.to_i128().unwrap(), floor.1.to_i128().unwrap()),
                    expected_floor
                );
                assert_eq!(
                    (ceil.0.to_i128().unwrap(), ceil.1.to_i128().unwrap()),
                    expected_ceil
                );

                for (quotient, remainder) in [&trunc, &floor, &ceil] {
                    let mut recomposed = Integer::zero();
                    recomposed.add_mul(quotient, &divisor_value);
                    recomposed.add_assign(remainder);
                    assert_eq!(recomposed, numerator_value);
                    assert!(
                        remainder.is_zero() || remainder.cmp_abs(&divisor_value) == Ordering::Less
                    );
                }

                let mut quotient = Integer::from(999);
                let mut remainder = Integer::from(999);
                Integer::set_div_rem_trunc(
                    &mut quotient,
                    &mut remainder,
                    &numerator_value,
                    &divisor_value,
                );
                assert_eq!((quotient, remainder), trunc);
                let mut quotient = Integer::from(999);
                let mut remainder = Integer::from(999);
                Integer::set_div_rem_floor(
                    &mut quotient,
                    &mut remainder,
                    &numerator_value,
                    &divisor_value,
                );
                assert_eq!((quotient, remainder), floor);
                let mut quotient = Integer::from(999);
                let mut remainder = Integer::from(999);
                Integer::set_div_rem_ceil(
                    &mut quotient,
                    &mut remainder,
                    &numerator_value,
                    &divisor_value,
                );
                assert_eq!((quotient, remainder), ceil);
            }
        }
    }

    #[test]
    fn divisibility_comparison_and_hash_are_value_based() {
        assert!(Integer::zero().is_divisible_by(&Integer::zero()));
        assert!(!Integer::one().is_divisible_by(&Integer::zero()));
        assert!(Integer::from(-42).is_divisible_by(&Integer::from(7)));
        assert!(!Integer::from(43).is_divisible_by(&Integer::from(7)));
        assert_eq!(
            Integer::from(-100).cmp_abs(&Integer::from(99)),
            Ordering::Greater
        );
        assert!(Integer::one().is_one());

        let positive = Integer::from(258);
        let negative = Integer::from(-258);
        let mut expected_positive = vec![2];
        expected_positive.extend_from_slice(&2_u64.to_le_bytes());
        expected_positive.extend_from_slice(&[2, 1]);
        let mut expected_negative = vec![0];
        expected_negative.extend_from_slice(&2_u64.to_le_bytes());
        expected_negative.extend_from_slice(&[2, 1]);
        assert_eq!(recorded_hash(&positive), expected_positive);
        assert_eq!(recorded_hash(&negative), expected_negative);
        assert_eq!(
            recorded_hash(&Integer::parse_decimal("+0258").unwrap()),
            expected_positive
        );
        assert_ne!(recorded_hash(&positive), recorded_hash(&negative));
    }

    #[test]
    fn native_conversion_boundaries_do_not_truncate() {
        assert_eq!(Integer::from(i64::MIN).to_i64(), Some(i64::MIN));
        assert_eq!(Integer::from(i64::MAX).to_i64(), Some(i64::MAX));
        assert_eq!(Integer::from(u64::MAX).to_u64(), Some(u64::MAX));
        assert_eq!(Integer::from(u64::MAX).to_i64(), None);
        assert_eq!(Integer::from(-1).to_u64(), None);
        assert_eq!(Integer::from(i128::MIN).to_i128(), Some(i128::MIN));
        assert_eq!(Integer::from(u128::MAX).to_u128(), Some(u128::MAX));
        assert_eq!(Integer::from(u128::MAX).to_i128(), None);
        assert_eq!(
            Integer::parse_decimal("9223372036854775808")
                .unwrap()
                .to_i64(),
            None
        );
        assert_eq!(
            Integer::pow2(100).to_string(),
            "1267650600228229401496703205376"
        );
        assert_eq!(Integer::from(42).to_f64(), 42.0);
    }

    #[test]
    fn deterministic_i128_arithmetic_properties_hold() {
        for lhs in -113_i128..=113 {
            for rhs in -37_i128..=37 {
                let lhs_value = Integer::from(lhs);
                let rhs_value = Integer::from(rhs);
                let mut value = Integer::zero();
                value.set_add(&lhs_value, &rhs_value);
                assert_eq!(value.to_i128(), Some(lhs + rhs));
                value.set_sub(&lhs_value, &rhs_value);
                assert_eq!(value.to_i128(), Some(lhs - rhs));
                value.set_mul(&lhs_value, &rhs_value);
                assert_eq!(value.to_i128(), Some(lhs * rhs));
                value.set_gcd(&lhs_value, &rhs_value);
                assert_eq!(value.to_i128(), Some(gcd_i128(lhs, rhs)));
            }
        }
    }
}
