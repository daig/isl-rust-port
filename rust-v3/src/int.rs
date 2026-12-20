use core::cmp::Ordering;
use core::fmt;
use core::ops::{Add, AddAssign, Div, Mul, MulAssign, Neg, Rem, Sub, SubAssign};
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::ToPrimitive;

const SMALL_MAX: i64 = i64::MAX;
const SMALL_MIN: i64 = -i64::MAX;

#[derive(Clone, PartialEq, Eq, Hash)]
enum IntRepr {
    // Excluding i64::MIN makes negation and absolute value closed over Small.
    Small(i64),
    Big(Box<BigInt>),
}

#[derive(PartialEq, Eq, Hash)]
pub(crate) struct Int(IntRepr);

#[cfg(test)]
std::thread_local! {
    static INT_CLONES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static INT_HEAP_ALLOCATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_int_clones() {
    INT_CLONES.with(|count| count.set(0));
}

#[cfg(test)]
pub(crate) fn int_clones() -> usize {
    INT_CLONES.with(std::cell::Cell::get)
}

#[cfg(test)]
pub(crate) fn reset_int_heap_allocations() {
    INT_HEAP_ALLOCATIONS.with(|count| count.set(0));
}

// Counts new boxed payloads, including clones. BigInt manages its own limb buffers.
#[cfg(test)]
pub(crate) fn int_heap_allocations() -> usize {
    INT_HEAP_ALLOCATIONS.with(std::cell::Cell::get)
}

impl Clone for Int {
    fn clone(&self) -> Self {
        #[cfg(test)]
        {
            INT_CLONES.with(|count| count.set(count.get() + 1));
            if matches!(self.0, IntRepr::Big(_)) {
                INT_HEAP_ALLOCATIONS.with(|count| count.set(count.get() + 1));
            }
        }
        Self(self.0.clone())
    }
}

impl Int {
    pub(crate) const fn zero() -> Self {
        Self(IntRepr::Small(0))
    }

    pub(crate) const fn one() -> Self {
        Self(IntRepr::Small(1))
    }

    pub(crate) fn from_i64(value: i64) -> Self {
        Self::from_i128(i128::from(value))
    }

    pub(crate) fn from_i128(value: i128) -> Self {
        if let Ok(small @ SMALL_MIN..=SMALL_MAX) = i64::try_from(value) {
            Self(IntRepr::Small(small))
        } else {
            Self::from_bigint(BigInt::from(value))
        }
    }

    pub(crate) fn from_bigint(value: BigInt) -> Self {
        if let Some(small) = Self::small_bigint(&value) {
            Self(IntRepr::Small(small))
        } else {
            #[cfg(test)]
            INT_HEAP_ALLOCATIONS.with(|count| count.set(count.get() + 1));
            Self(IntRepr::Big(Box::new(value)))
        }
    }

    fn small_bigint(value: &BigInt) -> Option<i64> {
        value.to_i64().filter(|value| *value >= SMALL_MIN)
    }

    fn demote(&mut self) {
        if let IntRepr::Big(value) = &self.0
            && let Some(small) = Self::small_bigint(value)
        {
            self.0 = IntRepr::Small(small);
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        matches!(self.0, IntRepr::Small(0))
    }

    pub(crate) fn to_i64(&self) -> Option<i64> {
        match &self.0 {
            IntRepr::Small(value) => Some(*value),
            IntRepr::Big(value) => value.to_i64(),
        }
    }

    pub(crate) fn to_u64(&self) -> Option<u64> {
        match &self.0 {
            IntRepr::Small(value) => u64::try_from(*value).ok(),
            IntRepr::Big(value) => value.to_u64(),
        }
    }

    pub(crate) fn pow(&self, exponent: u32) -> Self {
        match &self.0 {
            IntRepr::Small(value) => Self::from_bigint(BigInt::from(*value).pow(exponent)),
            IntRepr::Big(value) => Self::from_bigint(value.pow(exponent)),
        }
    }

    pub(crate) fn abs(&self) -> Self {
        match &self.0 {
            IntRepr::Small(value) => Self(IntRepr::Small(value.abs())),
            IntRepr::Big(value) if value.sign() == Sign::Minus => {
                Self::from_bigint(-value.as_ref())
            }
            IntRepr::Big(_) => self.clone(),
        }
    }

    pub(crate) fn cmp_abs(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => a.unsigned_abs().cmp(&b.unsigned_abs()),
            (IntRepr::Small(_), IntRepr::Big(_)) => Ordering::Less,
            (IntRepr::Big(_), IntRepr::Small(_)) => Ordering::Greater,
            (IntRepr::Big(a), IntRepr::Big(b)) => a.magnitude().cmp(b.magnitude()),
        }
    }

    pub(crate) fn neg_assign(&mut self) {
        match &mut self.0 {
            IntRepr::Small(value) => *value = -*value,
            IntRepr::Big(value) => **value = -core::mem::take(value.as_mut()),
        }
    }

    pub(crate) fn addmul(&mut self, a: &Self, b: &Self) {
        if let (IntRepr::Small(a), IntRepr::Small(b)) = (&a.0, &b.0) {
            let product = i128::from(*a) * i128::from(*b);
            self.add_wide(product);
        } else {
            *self += &(a * b);
        }
    }

    pub(crate) fn submul(&mut self, a: &Self, b: &Self) {
        if let (IntRepr::Small(a), IntRepr::Small(b)) = (&a.0, &b.0) {
            let product = i128::from(*a) * i128::from(*b);
            self.add_wide(-product);
        } else {
            *self -= &(a * b);
        }
    }

    // The addend is the product of two inline integers, so the sum fits in i128.
    fn add_wide(&mut self, addend: i128) {
        match &mut self.0 {
            IntRepr::Small(value) => *self = Self::from_i128(i128::from(*value) + addend),
            IntRepr::Big(value) => {
                **value += addend;
                self.demote();
            }
        }
    }

    pub(crate) fn sum_products(a: &Self, b: &Self, c: &Self, d: &Self) -> Self {
        if let (IntRepr::Small(a), IntRepr::Small(b), IntRepr::Small(c), IntRepr::Small(d)) =
            (&a.0, &b.0, &c.0, &d.0)
        {
            // Two products of inline integers still fit in i128.
            return Self::from_i128(
                i128::from(*a) * i128::from(*b) + i128::from(*c) * i128::from(*d),
            );
        }
        let mut result = a * b;
        result.addmul(c, d);
        result
    }

    // The small division operations are safe even at the boundaries of Small.
    fn binary(
        &self,
        other: &Self,
        small: impl FnOnce(&i64, &i64) -> i64,
        big: impl FnOnce(&BigInt, &BigInt) -> BigInt,
    ) -> Self {
        match (&self.0, &other.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => Self(IntRepr::Small(small(a, b))),
            (IntRepr::Small(a), IntRepr::Big(b)) => Self::from_bigint(big(&BigInt::from(*a), b)),
            (IntRepr::Big(a), IntRepr::Small(b)) => Self::from_bigint(big(a, &BigInt::from(*b))),
            (IntRepr::Big(a), IntRepr::Big(b)) => Self::from_bigint(big(a, b)),
        }
    }

    pub(crate) fn div_floor(&self, other: &Self) -> Self {
        self.binary(other, Integer::div_floor, Integer::div_floor)
    }

    pub(crate) fn div_ceil(&self, other: &Self) -> Self {
        self.binary(other, Integer::div_ceil, Integer::div_ceil)
    }

    pub(crate) fn mod_floor(&self, other: &Self) -> Self {
        self.binary(other, Integer::mod_floor, Integer::mod_floor)
    }

    pub(crate) fn div_trunc(&self, other: &Self) -> Self {
        self.binary(other, |a, b| a / b, |a, b| a / b)
    }

    pub(crate) fn rem_trunc(&self, other: &Self) -> Self {
        self.binary(other, |a, b| a % b, |a, b| a % b)
    }

    /// The caller guarantees that the divisor is nonzero and divides exactly.
    pub(crate) fn div_exact(&self, other: &Self) -> Self {
        self / other
    }

    pub(crate) fn div_exact_assign(&mut self, other: &Self) {
        if *other == 1 {
            return;
        }
        if let IntRepr::Big(value) = &mut self.0 {
            match &other.0 {
                IntRepr::Small(divisor) => **value /= *divisor,
                IntRepr::Big(divisor) => **value /= divisor.as_ref(),
            }
            self.demote();
        } else {
            *self = self.div_exact(other);
        }
    }

    pub(crate) fn is_divisible_by(&self, other: &Self) -> bool {
        if other.is_zero() {
            self.is_zero()
        } else {
            (self % other).is_zero()
        }
    }

    pub(crate) fn gcd(&self, other: &Self) -> Self {
        if self == &1 || self == &-1 || other == &1 || other == &-1 {
            return Self::one();
        }
        self.binary(
            other,
            |a, b| {
                let gcd = a.unsigned_abs().gcd(&b.unsigned_abs());
                i64::try_from(gcd).expect("gcd of inline integers fits in i64")
            },
            Integer::gcd,
        )
    }

    pub(crate) fn lcm(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut result = &self.div_exact(&self.gcd(other)) * other;
        if result < 0 {
            result.neg_assign();
        }
        result
    }

    pub(crate) fn gcdext(&self, other: &Self) -> (Self, Self, Self) {
        // Follow isl_val.c's quotient sequence to select the same Bezout coefficients.
        let mut g = self.abs();
        let mut d = other.abs();
        let mut x = Self::one();
        let mut y = Self::zero();
        while d > 0 {
            let quotient = g.div_floor(&d);
            x.submul(&quotient, &y);
            g.submul(&quotient, &d);
            core::mem::swap(&mut g, &mut d);
            core::mem::swap(&mut x, &mut y);
        }
        if self.is_zero() {
            x = Self::zero();
        } else if *self < 0 {
            x.neg_assign();
        }
        y = if other.is_zero() {
            Self::zero()
        } else {
            (&g - &(self * &x)).div_exact(other)
        };
        (g, x, y)
    }

    pub(crate) fn significant_bits(&self) -> usize {
        match &self.0 {
            IntRepr::Small(value) => (u64::BITS - value.unsigned_abs().leading_zeros()) as usize,
            IntRepr::Big(value) => usize::try_from(value.bits()).expect("integer bit width"),
        }
    }

    pub(crate) fn to_f64_trunc_zero(&self) -> f64 {
        let bits = self.significant_bits();
        if bits == 0 {
            return 0.0;
        }
        let sign = u64::from(*self < 0) << 63;
        if bits > 1024 {
            return f64::from_bits(sign | f64::INFINITY.to_bits());
        }

        // Read at most the two most significant limbs to recover the top 53 bits.
        let significand = match &self.0 {
            IntRepr::Small(value) if bits <= 53 => value.unsigned_abs() << (53 - bits),
            IntRepr::Small(value) => value.unsigned_abs() >> (bits - 53),
            IntRepr::Big(value) => {
                let mut digits = value.iter_u64_digits().rev();
                let high = digits.next().expect("nonzero magnitude");
                let high_bits = 64 - high.leading_zeros();
                if high_bits >= 53 {
                    high >> (high_bits - 53)
                } else {
                    let shift = 53 - high_bits;
                    (high << shift) | (digits.next().expect("lower magnitude limb") >> (64 - shift))
                }
            }
        };
        let exponent = ((bits as u64) - 1 + 1023) << 52;
        let fraction = significand & ((1 << 52) - 1);
        f64::from_bits(sign | exponent | fraction)
    }

    pub(crate) fn from_abs_le_bytes(bytes: &[u8]) -> Self {
        let Some(last) = bytes.iter().rposition(|&byte| byte != 0) else {
            return Self::zero();
        };
        let bytes = &bytes[..=last];
        if bytes.len() <= 8 {
            let mut word = [0; 8];
            word[..bytes.len()].copy_from_slice(bytes);
            Self::from_i128(i128::from(u64::from_le_bytes(word)))
        } else {
            Self::from_bigint(BigInt::from_bytes_le(Sign::Plus, bytes))
        }
    }

    pub(crate) fn abs_le_bytes(&self) -> Vec<u8> {
        match &self.0 {
            IntRepr::Small(value) => {
                value.unsigned_abs().to_le_bytes()[..self.significant_bits().div_ceil(8)].to_vec()
            }
            IntRepr::Big(value) => value.magnitude().to_bytes_le(),
        }
    }

    pub(crate) fn abs_num_chunks(&self, chunk_bytes: usize) -> Vec<u8> {
        let chunk_bits = chunk_bytes.checked_mul(8).expect("chunk width overflow");
        let n_chunks = self.significant_bits().div_ceil(chunk_bits).max(1);
        let len = n_chunks
            .checked_mul(chunk_bytes)
            .expect("chunk buffer overflow");
        let mut bytes = self.abs_le_bytes();
        bytes.resize(len, 0);
        #[cfg(target_endian = "big")]
        for chunk in bytes.chunks_exact_mut(chunk_bytes) {
            chunk.reverse();
        }
        bytes
    }

    pub(crate) fn shl_u32(&self, shift: u32) -> Self {
        match &self.0 {
            IntRepr::Small(0) => Self::zero(),
            IntRepr::Small(value) if shift < 64 => Self::from_i128(i128::from(*value) << shift),
            IntRepr::Small(value) => Self::from_bigint(BigInt::from(*value) << shift),
            IntRepr::Big(value) => Self::from_bigint(value.as_ref() << shift),
        }
    }
}

impl Ord for Int {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (IntRepr::Small(a), IntRepr::Small(b)) => a.cmp(b),
            (IntRepr::Small(_), IntRepr::Big(b)) => {
                if b.sign() == Sign::Plus {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (IntRepr::Big(_), IntRepr::Small(_)) => other.cmp(self).reverse(),
            (IntRepr::Big(a), IntRepr::Big(b)) => a.cmp(b),
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq<i64> for Int {
    fn eq(&self, other: &i64) -> bool {
        self.to_i64() == Some(*other)
    }
}

impl PartialOrd<i64> for Int {
    fn partial_cmp(&self, other: &i64) -> Option<Ordering> {
        Some(match self.to_i64() {
            Some(value) => value.cmp(other),
            None if matches!(&self.0, IntRepr::Big(value) if value.sign() == Sign::Plus) => {
                Ordering::Greater
            }
            None => Ordering::Less,
        })
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            IntRepr::Small(value) => value.fmt(f),
            IntRepr::Big(value) => value.fmt(f),
        }
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

macro_rules! from_primitive {
    ($($ty:ty),+ $(,)?) => {
        $(
            impl From<$ty> for Int {
                fn from(value: $ty) -> Self {
                    Self::from_i128(i128::from(value))
                }
            }
        )+
    };
}

from_primitive!(i8, i16, i32, i64, i128, u8, u16, u32, u64);

impl From<isize> for Int {
    fn from(value: isize) -> Self {
        Self::from_i128(value as i128)
    }
}

impl From<usize> for Int {
    fn from(value: usize) -> Self {
        Self::from_i128(value as i128)
    }
}

impl From<u128> for Int {
    fn from(value: u128) -> Self {
        match i128::try_from(value) {
            Ok(value) => Self::from_i128(value),
            Err(_) => Self::from_bigint(BigInt::from(value)),
        }
    }
}

macro_rules! arithmetic {
    ($trait:ident, $method:ident, $op:tt, $assign_trait:ident, $assign_method:ident, $assign_op:tt) => {
        impl $trait for &Int {
            type Output = Int;

            fn $method(self, other: Self) -> Int {
                match (&self.0, &other.0) {
                    (IntRepr::Small(a), IntRepr::Small(b)) => {
                        Int::from_i128(i128::from(*a) $op i128::from(*b))
                    }
                    (IntRepr::Small(a), IntRepr::Big(b)) => Int::from_bigint(*a $op b.as_ref()),
                    (IntRepr::Big(a), IntRepr::Small(b)) => Int::from_bigint(a.as_ref() $op *b),
                    (IntRepr::Big(a), IntRepr::Big(b)) => Int::from_bigint(a.as_ref() $op b.as_ref()),
                }
            }
        }

        impl $assign_trait<&Self> for Int {
            fn $assign_method(&mut self, other: &Self) {
                if let IntRepr::Big(a) = &mut self.0 {
                    match &other.0 {
                        IntRepr::Small(b) => **a $assign_op *b,
                        IntRepr::Big(b) => **a $assign_op b.as_ref(),
                    }
                    self.demote();
                } else {
                    *self = &*self $op other;
                }
            }
        }
    };
}

arithmetic!(Add, add, +, AddAssign, add_assign, +=);
arithmetic!(Sub, sub, -, SubAssign, sub_assign, -=);
arithmetic!(Mul, mul, *, MulAssign, mul_assign, *=);

impl Neg for &Int {
    type Output = Int;

    fn neg(self) -> Int {
        match &self.0 {
            IntRepr::Small(value) => Int(IntRepr::Small(-value)),
            IntRepr::Big(value) => Int::from_bigint(-value.as_ref()),
        }
    }
}

impl Neg for Int {
    type Output = Self;

    fn neg(mut self) -> Self {
        self.neg_assign();
        self
    }
}

impl Div for &Int {
    type Output = Int;

    fn div(self, other: Self) -> Int {
        self.div_trunc(other)
    }
}

impl Rem for &Int {
    type Output = Int;

    fn rem(self, other: Self) -> Int {
        self.rem_trunc(other)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_promotes_and_recovers_the_canonical_inline_range() {
        let max = Int::from_i64(i64::MAX);
        let min = Int::from_i64(i64::MIN);
        let one = Int::one();
        let two = Int::from(2);
        assert!(matches!(max.0, IntRepr::Small(SMALL_MAX)));
        assert!(matches!(min.0, IntRepr::Big(_)));
        assert_eq!(min.to_i64(), Some(i64::MIN));
        assert!(min < -&max);

        let mut promoted = &max + &one;
        assert!(matches!(promoted.0, IntRepr::Big(_)));
        assert_eq!(-&promoted, min);
        assert_eq!(min.abs(), promoted);
        assert!(max < promoted);
        promoted -= &one;
        assert!(matches!(promoted.0, IntRepr::Small(SMALL_MAX)));
        assert_eq!(promoted, max);

        let mut product = -&max;
        reset_int_heap_allocations();
        product.addmul(&max, &two);
        assert_eq!(product, max);
        product.submul(&max, &two);
        assert_eq!(product, -&max);
        assert_eq!(Int::sum_products(&max, &two, &max, &Int::from(-2)), 0);
        assert_eq!(int_heap_allocations(), 0);

        let quotient = min.div_exact(&two);
        assert!(matches!(quotient.0, IntRepr::Small(_)));
        assert_eq!(quotient, i64::MIN / 2);
        assert!(Int::zero().is_divisible_by(&Int::zero()));
        assert!(!min.is_divisible_by(&Int::zero()));
    }

    #[test]
    fn float_conversion_truncates_inline_and_heap_magnitudes() {
        // Conversion to nearest-even would round these magnitudes up.
        let inline = Int::from((1_i64 << 54) + 3);
        let heap = Int::from((1_i128 << 96) + (3_i128 << 42));
        for (integer, expected) in [(inline, 2.0_f64.powi(54)), (heap, 2.0_f64.powi(96))] {
            assert_eq!(integer.to_f64_trunc_zero().to_bits(), expected.to_bits());
            assert_eq!(
                (-integer).to_f64_trunc_zero().to_bits(),
                (-expected).to_bits()
            );
        }

        let limit = Int::one().shl_u32(1024);
        let max_finite = &limit - &Int::one();
        assert_eq!(max_finite.to_f64_trunc_zero().to_bits(), f64::MAX.to_bits());
        assert_eq!(limit.to_f64_trunc_zero().to_bits(), f64::INFINITY.to_bits());
        assert_eq!(
            (-limit).to_f64_trunc_zero().to_bits(),
            f64::NEG_INFINITY.to_bits()
        );
    }
}
