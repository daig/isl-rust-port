use crate::Context;
use core::cmp::Ordering;
use core::fmt;
use rug::integer::Order;
use rug::ops::{DivRoundingAssign, NegAssign, RemRounding, RemRoundingAssign};
use rug::{Assign, Integer};
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::rc::Rc;

#[cfg(test)]
use std::cell::Cell;

#[cfg(test)]
thread_local! {
    static INTEGER_CLONES: Cell<usize> = const { Cell::new(0) };
    static INTEGER_REALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    static NORMALIZATIONS: Cell<usize> = const { Cell::new(0) };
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
    #[cfg(test)]
    NORMALIZATIONS.set(NORMALIZATIONS.get() + 1);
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

    /// Build a non-negative integer from least-significant-first absolute chunks.
    ///
    /// Bytes use native endianness within each `chunk_bytes`-wide chunk.
    ///
    /// # Panics
    ///
    /// Panics if `chunk_bytes` is zero or `chunks` contains a partial chunk.
    #[must_use]
    #[track_caller]
    pub fn val_from_chunks(&self, chunk_bytes: usize, chunks: &[u8]) -> Val<'id> {
        Val::from_chunks(self, chunk_bytes, chunks)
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
    fn from_chunks(ctx: &Context<'id>, chunk_bytes: usize, chunks: &[u8]) -> Self {
        assert_ne!(chunk_bytes, 0, "chunk width must be nonzero");
        ctx.checkpoint();
        if chunks.is_empty() {
            return Self::from_integer(ctx, Integer::new());
        }
        assert_eq!(
            chunks.len() % chunk_bytes,
            0,
            "chunk buffer length must be a multiple of the chunk width"
        );
        let n_chunks = chunks.len() / chunk_bytes;
        // GMP mpz_import uses least-significant chunk first and native endian
        // within each chunk.
        let value = match chunk_bytes {
            1 => Integer::from_digits(chunks, Order::Lsf),
            2 => {
                let mut digits = Vec::with_capacity(n_chunks);
                for chunk in chunks.chunks_exact(2) {
                    digits.push(u16::from_ne_bytes([chunk[0], chunk[1]]));
                }
                Integer::from_digits(&digits, Order::Lsf)
            }
            4 => {
                let mut digits = Vec::with_capacity(n_chunks);
                for chunk in chunks.chunks_exact(4) {
                    digits.push(u32::from_ne_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
                }
                Integer::from_digits(&digits, Order::Lsf)
            }
            8 => {
                let mut digits = Vec::with_capacity(n_chunks);
                for chunk in chunks.chunks_exact(8) {
                    digits.push(u64::from_ne_bytes([
                        chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6],
                        chunk[7],
                    ]));
                }
                Integer::from_digits(&digits, Order::Lsf)
            }
            _ => {
                let mut bytes = Vec::with_capacity(chunks.len());
                for chunk in chunks.chunks_exact(chunk_bytes) {
                    #[cfg(target_endian = "little")]
                    bytes.extend_from_slice(chunk);
                    #[cfg(target_endian = "big")]
                    bytes.extend(chunk.iter().rev().copied());
                }
                Integer::from_digits(&bytes, Order::Lsf)
            }
        };
        Self::from_integer(ctx, value)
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
        ctx.checkpoint();
        Self(crate::cow::new(ValInner {
            ctx: ctx.clone(),
            kind: ValKind::Finite(Finite {
                numerator: value,
                denominator: Integer::from(1),
            }),
        }))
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

    #[must_use]
    pub fn is_rational(&self) -> bool {
        matches!(self.0.kind, ValKind::Finite(_))
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        matches!(&self.0.kind, ValKind::Finite(value) if value.numerator == 0)
    }

    #[must_use]
    pub fn is_one(&self) -> bool {
        matches!(&self.0.kind, ValKind::Finite(value) if value.numerator == 1 && value.denominator == 1)
    }

    #[must_use]
    pub fn is_neg_one(&self) -> bool {
        matches!(&self.0.kind, ValKind::Finite(value) if value.numerator == -1 && value.denominator == 1)
    }

    #[must_use]
    pub fn is_positive(&self) -> bool {
        match &self.0.kind {
            ValKind::Finite(value) => value.numerator > 0,
            ValKind::PosInfinity => true,
            ValKind::NegInfinity | ValKind::NaN => false,
        }
    }

    #[must_use]
    pub fn is_negative(&self) -> bool {
        match &self.0.kind {
            ValKind::Finite(value) => value.numerator < 0,
            ValKind::NegInfinity => true,
            ValKind::PosInfinity | ValKind::NaN => false,
        }
    }

    #[must_use]
    pub fn is_non_negative(&self) -> bool {
        !self.is_nan() && !self.is_negative()
    }

    #[must_use]
    pub fn is_non_positive(&self) -> bool {
        !self.is_nan() && !self.is_positive()
    }

    /// Sign of this value, or `None` for NaN.
    #[must_use]
    pub fn sign(&self) -> Option<Ordering> {
        if self.is_nan() {
            None
        } else if self.is_zero() {
            Some(Ordering::Equal)
        } else if self.is_positive() {
            Some(Ordering::Greater)
        } else {
            Some(Ordering::Less)
        }
    }

    #[must_use]
    pub fn num_i64(&self) -> Option<i64> {
        match &self.0.kind {
            ValKind::Finite(value) => value.numerator.to_i64(),
            _ => None,
        }
    }

    #[must_use]
    pub fn den_i64(&self) -> Option<i64> {
        match &self.0.kind {
            ValKind::Finite(value) => value.denominator.to_i64(),
            _ => None,
        }
    }

    #[must_use]
    pub fn numerator(&self) -> Option<Val<'id>> {
        match &self.0.kind {
            ValKind::Finite(value) => Some(Val::from_integer(
                self.ctx(),
                clone_integer(&value.numerator),
            )),
            _ => None,
        }
    }

    #[must_use]
    pub fn denominator(&self) -> Option<Val<'id>> {
        match &self.0.kind {
            ValKind::Finite(value) => Some(Val::from_integer(
                self.ctx(),
                clone_integer(&value.denominator),
            )),
            _ => None,
        }
    }

    /// Approximate a rational as `f64`.
    ///
    /// # Panics
    ///
    /// Panics if this value is not rational.
    #[must_use]
    #[track_caller]
    pub fn to_f64(&self) -> f64 {
        match &self.0.kind {
            ValKind::Finite(value) => value.numerator.to_f64() / value.denominator.to_f64(),
            _ => panic!("to_f64 requires a rational value"),
        }
    }

    /// C-compatible inequality (`isl_val_ne`), false if either operand is NaN.
    #[must_use]
    pub fn is_ne(&self, other: &Val<'_>) -> bool {
        !self.is_nan() && !other.is_nan() && self != other
    }

    #[must_use]
    pub fn abs_eq(&self, other: &Val<'_>) -> bool {
        match (&self.0.kind, &other.0.kind) {
            (ValKind::NaN, _) | (_, ValKind::NaN) => false,
            (
                ValKind::PosInfinity | ValKind::NegInfinity,
                ValKind::PosInfinity | ValKind::NegInfinity,
            ) => true,
            (ValKind::Finite(left), ValKind::Finite(right)) => {
                left.numerator.cmp_abs(&right.numerator) == Ordering::Equal
                    && left.denominator == right.denominator
            }
            _ => false,
        }
    }

    #[must_use]
    #[track_caller]
    pub fn is_divisible_by(&self, other: &Val<'_>) -> bool {
        match (&self.0.kind, &other.0.kind) {
            (ValKind::Finite(left), ValKind::Finite(right))
                if left.denominator == 1 && right.denominator == 1 =>
            {
                left.numerator.is_divisible(&right.numerator)
            }
            _ => panic!("is_divisible_by requires two integers"),
        }
    }

    /// Absolute value of the numerator exported as least-significant-first chunks.
    ///
    /// Returns `None` for non-rationals. Zero yields a single zero chunk, matching C.
    #[must_use]
    #[track_caller]
    pub fn abs_num_chunks(&self, chunk_bytes: usize) -> Option<Vec<u8>> {
        assert_ne!(chunk_bytes, 0, "chunk width must be nonzero");
        let ValKind::Finite(value) = &self.0.kind else {
            return None;
        };
        let bits = usize::try_from(value.numerator.significant_bits()).expect("bit width");
        let chunk_bits = chunk_bytes.checked_mul(8).expect("chunk width overflow");
        let n_chunks = if value.numerator == 0 {
            1
        } else {
            bits.div_ceil(chunk_bits).max(1)
        };
        let mut out = vec![
            0u8;
            n_chunks
                .checked_mul(chunk_bytes)
                .expect("chunk buffer overflow")
        ];
        if value.numerator != 0 {
            let abs = value.numerator.clone().abs();
            // write_digits is available without rug's `std` feature; LSF matches GMP order -1.
            match chunk_bytes {
                1 => {
                    let mut digits = vec![0u8; n_chunks];
                    abs.write_digits(&mut digits, Order::Lsf);
                    out.copy_from_slice(&digits);
                }
                2 => {
                    let mut digits = vec![0u16; n_chunks];
                    abs.write_digits(&mut digits, Order::Lsf);
                    for (dst, digit) in out.chunks_exact_mut(2).zip(digits.iter().copied()) {
                        dst.copy_from_slice(&digit.to_ne_bytes());
                    }
                }
                4 => {
                    let mut digits = vec![0u32; n_chunks];
                    abs.write_digits(&mut digits, Order::Lsf);
                    for (dst, digit) in out.chunks_exact_mut(4).zip(digits.iter().copied()) {
                        dst.copy_from_slice(&digit.to_ne_bytes());
                    }
                }
                8 => {
                    let mut digits = vec![0u64; n_chunks];
                    abs.write_digits(&mut digits, Order::Lsf);
                    for (dst, digit) in out.chunks_exact_mut(8).zip(digits.iter().copied()) {
                        dst.copy_from_slice(&digit.to_ne_bytes());
                    }
                }
                _ => {
                    let total_bytes = n_chunks * chunk_bytes;
                    let mut digits = vec![0u8; total_bytes];
                    abs.write_digits(&mut digits, Order::Lsf);
                    #[cfg(target_endian = "little")]
                    out.copy_from_slice(&digits);
                    #[cfg(target_endian = "big")]
                    for (dst, src) in out
                        .chunks_exact_mut(chunk_bytes)
                        .zip(digits.chunks_exact(chunk_bytes))
                    {
                        dst.iter_mut()
                            .zip(src.iter().rev())
                            .for_each(|(dst, src)| *dst = *src);
                    }
                }
            }
        }
        Some(out)
    }

    #[must_use]
    pub fn abs(self) -> Self {
        if self.is_nan() || self.is_non_negative() {
            self
        } else {
            self.negate_owned()
        }
    }

    #[must_use]
    pub fn floor(self) -> Self {
        self.unary_owned(UnaryOperation::Floor)
    }

    #[must_use]
    pub fn ceil(self) -> Self {
        self.unary_owned(UnaryOperation::Ceil)
    }

    #[must_use]
    pub fn trunc(self) -> Self {
        self.unary_owned(UnaryOperation::Trunc)
    }

    #[must_use]
    pub fn inv(self) -> Self {
        self.unary_owned(UnaryOperation::Inv)
    }

    /// Compute `2^self` for an integer exponent that fits in `u32`.
    ///
    /// # Panics
    ///
    /// Panics if the exponent is not an integer or does not fit in `u32`.
    #[must_use]
    #[track_caller]
    pub fn pow2(self) -> Self {
        self.ctx().checkpoint();
        let mut this = self;
        let kind = &mut crate::cow::make_mut(&mut this.0).kind;
        match kind {
            ValKind::Finite(value) if value.denominator == 1 => {
                let mut exp = clone_integer(&value.numerator);
                let negative = exp < 0;
                if negative {
                    exp.neg_assign();
                }
                let exp_u32 = exp
                    .to_u32()
                    .unwrap_or_else(|| panic!("pow2 exponent too large"));
                if negative {
                    value.numerator.assign(1);
                    value.denominator = Integer::from(1) << exp_u32;
                } else {
                    // C: isl_int_mul_2exp(v->n, v->d, exp) with d == 1 for integers.
                    value.numerator = Integer::from(1) << exp_u32;
                    value.denominator.assign(1);
                }
            }
            _ => panic!("pow2 requires an integer exponent"),
        }
        this
    }

    #[must_use]
    pub fn min(self, other: Self) -> Self {
        self.binary_select(other, SelectOperation::Min)
    }

    #[must_use]
    pub fn max(self, other: Self) -> Self {
        self.binary_select(other, SelectOperation::Max)
    }

    /// Floored modulo of two integers (`isl_int_fdiv_r`).
    ///
    /// # Panics
    ///
    /// Panics if either operand is not an integer.
    #[must_use]
    pub fn mod_floor(self, other: Self) -> Self {
        self.ctx().checkpoint();
        match (&self.0.kind, &other.0.kind) {
            (ValKind::Finite(left), ValKind::Finite(right))
                if left.denominator == 1 && right.denominator == 1 =>
            {
                if left.numerator >= 0 && self < other && right.numerator > 0 {
                    return self;
                }
                let left_unique = Rc::strong_count(&self.0) == 1 && Rc::weak_count(&self.0) == 0;
                if left_unique {
                    let mut this = self;
                    let divisor = match &other.0.kind {
                        ValKind::Finite(value) => clone_integer(&value.numerator),
                        _ => unreachable!(),
                    };
                    match &mut crate::cow::make_mut(&mut this.0).kind {
                        ValKind::Finite(value) => {
                            mutate_finite(value, |value| {
                                value.numerator.rem_floor_assign(&divisor);
                            });
                        }
                        _ => unreachable!(),
                    }
                    this
                } else {
                    let (dividend, divisor) = match (&self.0.kind, &other.0.kind) {
                        (ValKind::Finite(l), ValKind::Finite(r)) => (&l.numerator, &r.numerator),
                        _ => unreachable!(),
                    };
                    Val::from_integer(self.ctx(), dividend.clone().rem_floor(divisor))
                }
            }
            _ => panic!("mod_floor requires two integers"),
        }
    }

    /// Greatest common divisor of two integers.
    ///
    /// # Panics
    ///
    /// Panics if either operand is not an integer.
    #[must_use]
    #[track_caller]
    pub fn gcd(self, other: Self) -> Self {
        self.ctx().checkpoint();
        match (&self.0.kind, &other.0.kind) {
            (ValKind::Finite(left), ValKind::Finite(right))
                if left.denominator == 1 && right.denominator == 1 =>
            {
                if self == other || self.is_one() {
                    return self;
                }
                if other.is_one() {
                    return other;
                }
                let mut this = self;
                let left_unique = Rc::strong_count(&this.0) == 1 && Rc::weak_count(&this.0) == 0;
                if left_unique {
                    let other_n = match &other.0.kind {
                        ValKind::Finite(value) => clone_integer(&value.numerator),
                        _ => unreachable!(),
                    };
                    match &mut crate::cow::make_mut(&mut this.0).kind {
                        ValKind::Finite(value) => {
                            mutate_finite(value, |value| {
                                value.numerator.gcd_mut(&other_n);
                            });
                        }
                        _ => unreachable!(),
                    }
                    this
                } else {
                    let (a, b) = match (&this.0.kind, &other.0.kind) {
                        (ValKind::Finite(l), ValKind::Finite(r)) => (&l.numerator, &r.numerator),
                        _ => unreachable!(),
                    };
                    Val::from_integer(this.ctx(), Integer::from(a.gcd_ref(b)))
                }
            }
            _ => panic!("gcd requires two integers"),
        }
    }

    /// Extended gcd: returns `(g, x, y)` with `g = gcd(self, other)` and `x*self + y*other = g`.
    ///
    /// # Panics
    ///
    /// Panics if either operand is not an integer.
    #[must_use]
    #[track_caller]
    pub fn gcdext(self, other: Self) -> (Self, Self, Self) {
        self.ctx().checkpoint();
        match (&self.0.kind, &other.0.kind) {
            (ValKind::Finite(left), ValKind::Finite(right))
                if left.denominator == 1 && right.denominator == 1 =>
            {
                let a = clone_integer(&left.numerator);
                let b = clone_integer(&right.numerator);
                let (g, x, y) = a.extended_gcd(b, Integer::new());
                let ctx = self.ctx();
                (
                    Val::from_integer(ctx, g),
                    Val::from_integer(ctx, x),
                    Val::from_integer(ctx, y),
                )
            }
            _ => panic!("gcdext requires two integers"),
        }
    }

    /// Extract the integer payload, moving when uniquely owned and cloning when shared.
    pub(crate) fn into_integer(self) -> Integer {
        match Rc::try_unwrap(self.0)
            .map(|inner| inner.kind)
            .unwrap_or_else(|shared| shared.kind.clone())
        {
            ValKind::Finite(value) if value.denominator == 1 => value.numerator,
            ValKind::Finite(value) => panic!(
                "into_integer requires an integer value, got {}/{}",
                value.numerator, value.denominator
            ),
            ValKind::PosInfinity => panic!("into_integer requires an integer value, got +∞"),
            ValKind::NegInfinity => panic!("into_integer requires an integer value, got -∞"),
            ValKind::NaN => panic!("into_integer requires an integer value, got NaN"),
        }
    }

    /// Extract a finite integer for storage element setters.
    pub(crate) fn into_storage_integer(self) -> Integer {
        match &self.0.kind {
            ValKind::Finite(value) if value.denominator == 1 => {}
            _ => panic!("storage element values must be finite integers"),
        }
        self.into_integer()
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
    fn unary_owned(mut self, operation: UnaryOperation) -> Self {
        self.ctx().checkpoint();
        apply_unary(&mut crate::cow::make_mut(&mut self.0).kind, operation);
        self
    }

    fn binary_select(self, other: Self, operation: SelectOperation) -> Self {
        self.ctx().checkpoint();
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        let take_self = match operation {
            SelectOperation::Min => self <= other,
            SelectOperation::Max => self >= other,
        };
        if take_self { self } else { other }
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

#[derive(Clone, Copy)]
enum UnaryOperation {
    Floor,
    Ceil,
    Trunc,
    Inv,
}

#[derive(Clone, Copy)]
enum SelectOperation {
    Min,
    Max,
}

fn apply_unary(value: &mut ValKind, operation: UnaryOperation) {
    match operation {
        UnaryOperation::Floor => {
            if let ValKind::Finite(finite) = value {
                if finite.denominator != 1 {
                    mutate_finite(finite, |finite| {
                        finite.numerator.div_floor_assign(&finite.denominator);
                        finite.denominator.assign(1);
                    });
                }
            }
        }
        UnaryOperation::Ceil => {
            if let ValKind::Finite(finite) = value {
                if finite.denominator != 1 {
                    mutate_finite(finite, |finite| {
                        finite.numerator.div_ceil_assign(&finite.denominator);
                        finite.denominator.assign(1);
                    });
                }
            }
        }
        UnaryOperation::Trunc => {
            if let ValKind::Finite(finite) = value {
                if finite.denominator != 1 {
                    mutate_finite(finite, |finite| {
                        // Truncate toward zero.
                        finite.numerator /= &finite.denominator;
                        finite.denominator.assign(1);
                    });
                }
            }
        }
        UnaryOperation::Inv => match value {
            ValKind::NaN => {}
            ValKind::Finite(finite) if finite.numerator == 0 => *value = ValKind::NaN,
            ValKind::PosInfinity | ValKind::NegInfinity => *value = zero_kind(),
            ValKind::Finite(finite) => {
                mutate_finite(finite, |finite| {
                    std::mem::swap(&mut finite.numerator, &mut finite.denominator);
                    normalize_finite(finite);
                });
            }
        },
    }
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
                    if left.denominator == 1 && right.denominator == 1 {
                        if subtract {
                            left.numerator -= &right.numerator;
                        } else {
                            left.numerator += &right.numerator;
                        }
                        return;
                    }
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
                    if left.denominator == 1 && right.denominator == 1 {
                        return;
                    }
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

mod private {
    pub trait Sealed {}

    impl<'id> Sealed for super::Val<'id> {}
    impl<'id> Sealed for &super::Val<'id> {}
    macro_rules! seal_int {
        ($($t:ty),+ $(,)?) => { $(impl Sealed for $t {})+ };
    }
    seal_int!(
        i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize
    );
}

/// Converts a scalar argument into an exact value in a target context.
pub trait IntoVal<'id>: private::Sealed {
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
    use super::{NORMALIZATIONS, integer_costs, reset_integer_costs};
    use crate::Context;
    use crate::cow::{outer_allocations, reset_outer_allocations};

    #[test]
    fn integer_construction_skips_normalization() {
        Context::with(|ctx| {
            NORMALIZATIONS.set(0);
            for input in [0, 1, -1, i128::MAX, i128::MIN] {
                let value = ctx.val(input);
                assert!(value.is_integer());
                assert_eq!(value.into_integer(), input);
            }
            assert_eq!(NORMALIZATIONS.get(), 0);
        });
    }

    #[test]
    fn integer_arithmetic_skips_normalization() {
        Context::with(|ctx| {
            for (a, b) in [(7, -3), (7, 7), (7, -7), (0, 7), (1_i128 << 95, -17)] {
                let left = ctx.val(a);
                let right = ctx.val(b);
                let unique_left = ctx.val(a);
                let unique_right = ctx.val(b);
                let sum = ctx.val(a + b);
                let difference = ctx.val(a - b);
                let product = ctx.val(a * b);

                NORMALIZATIONS.set(0);
                assert_eq!(unique_left + &right, sum);
                assert_eq!(&left - unique_right, difference);
                assert_eq!(&left * &right, product);
                assert_eq!(NORMALIZATIONS.get(), 0);
                assert_eq!(left.into_integer(), a);
                assert_eq!(right.into_integer(), b);
            }
        });
    }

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

    #[test]
    fn unary_ops_match_c_floor_semantics_and_reuse_unique_storage() {
        use core::cmp::Ordering;
        Context::with(|ctx| {
            assert_eq!(ctx.val_fraction(-7, 3).floor(), ctx.val(-3));
            assert_eq!(ctx.val_fraction(-7, 3).ceil(), ctx.val(-2));
            assert_eq!(ctx.val_fraction(-7, 3).trunc(), ctx.val(-2));
            assert_eq!(ctx.val_fraction(7, 3).floor(), ctx.val(2));
            assert_eq!(ctx.val_fraction(7, 3).ceil(), ctx.val(3));
            assert_eq!(ctx.val_fraction(7, 3).trunc(), ctx.val(2));
            assert_eq!(ctx.val_fraction(-3, 4).abs(), ctx.val_fraction(3, 4));
            assert_eq!(ctx.val_fraction(3, 4).inv(), ctx.val_fraction(4, 3));
            assert_eq!(ctx.val(0).inv().is_nan(), true);
            assert_eq!(ctx.val_infty().inv(), ctx.val(0));
            assert_eq!(ctx.val(-3).pow2(), ctx.val_fraction(1, 8));
            assert_eq!(ctx.val(3).pow2(), ctx.val(8));
            assert_eq!(ctx.val(-5).min(ctx.val(2)), ctx.val(-5));
            assert_eq!(ctx.val(-5).max(ctx.val(2)), ctx.val(2));
            assert!(ctx.val_nan().min(ctx.val(1)).is_nan());
            assert_eq!(ctx.val(-7).mod_floor(ctx.val(3)), ctx.val(2));
            assert_eq!(ctx.val(7).mod_floor(ctx.val(3)), ctx.val(1));
            assert_eq!(ctx.val(-15).gcd(ctx.val(25)), ctx.val(5));
            let (g, x, y) = ctx.val(240).gcdext(ctx.val(46));
            assert_eq!(g, ctx.val(2));
            assert_eq!(x * 240 + y * 46, g);

            assert_eq!(ctx.val(-3).sign(), Some(Ordering::Less));
            assert_eq!(ctx.val(0).sign(), Some(Ordering::Equal));
            assert_eq!(ctx.val_nan().sign(), None);
            assert!(ctx.val_fraction(3, 2).is_rational());
            assert!(ctx.val(1).is_one());
            assert!(ctx.val(-1).is_neg_one());
            assert!(ctx.val(0).is_zero());
            assert!(ctx.val_infty().is_positive());
            assert!(ctx.val_neg_infty().is_non_positive());
            assert_eq!(ctx.val_fraction(-6, 4).num_i64(), Some(-3));
            assert_eq!(ctx.val_fraction(-6, 4).den_i64(), Some(2));
            assert_eq!(ctx.val_fraction(3, 2).numerator().unwrap(), ctx.val(3));
            assert_eq!(ctx.val_fraction(3, 2).denominator().unwrap(), ctx.val(2));
            assert_eq!(ctx.val_fraction(1, 2).to_f64(), 0.5);
            assert!(ctx.val(-3).abs_eq(&ctx.val(3)));
            assert!(ctx.val(6).is_divisible_by(&ctx.val(3)));
            assert!(!ctx.val(6).is_divisible_by(&ctx.val(4)));

            let chunks = ctx.val(0x01020304u32).abs_num_chunks(1).unwrap();
            assert_eq!(chunks, vec![0x04, 0x03, 0x02, 0x01]);
            assert_eq!(ctx.val(0).abs_num_chunks(4).unwrap(), vec![0, 0, 0, 0]);
            let rebuilt = ctx.val_from_chunks(1, &chunks);
            assert_eq!(rebuilt, ctx.val(0x01020304u32));
            let chunk_value = ctx.val(0x0102030405060708_u64);
            for chunk_bytes in [1, 2, 3, 4, 8] {
                let chunks = chunk_value.abs_num_chunks(chunk_bytes).unwrap();
                assert_eq!(
                    ctx.val_from_chunks(chunk_bytes, &chunks),
                    chunk_value,
                    "chunk width {chunk_bytes}"
                );
            }

            let unique = ctx.val_fraction(-7, 3);
            let expected_floor = ctx.val(-3);
            reset_outer_allocations();
            reset_integer_costs();
            let floored = unique.floor();
            assert_eq!(outer_allocations(), 0);
            assert_eq!(floored, expected_floor);

            let shared = ctx.val_fraction(-7, 3);
            let preserved = shared.clone();
            let expected_floor = ctx.val(-3);
            let expected_preserved = ctx.val_fraction(-7, 3);
            reset_outer_allocations();
            let floored = shared.floor();
            assert_eq!(outer_allocations(), 1);
            assert_eq!(floored, expected_floor);
            assert_eq!(preserved, expected_preserved);
        });
    }
}
