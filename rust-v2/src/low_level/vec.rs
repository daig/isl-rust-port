//! Initialized exact-integer vectors.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Bound, Neg, RangeBounds};

use crate::private::coeff::DenseMatrix;
use crate::private::int::Integer;
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::{Context, IntoVal, Val};

use super::IntMat;

/// An opaque initialized exact-integer vector.
#[must_use]
pub struct IntVec {
    handle: CowHandle<IntVecData>,
}

pub(crate) struct IntVecData {
    context: Context,
    matrix: DenseMatrix,
}

impl CloneForWrite for IntVecData {
    fn clone_for_write(&self) -> Self {
        Self {
            context: self.context.clone(),
            matrix: self.matrix.clone(),
        }
    }
}

impl IntVec {
    /// Creates an initialized zero vector of length `len`.
    pub fn zero(ctx: &Context, len: usize) -> Self {
        let operation = ctx.operation();
        let matrix = DenseMatrix::zero(1, len);
        for _ in 0..len {
            operation.checkpoint();
        }
        Self::from_matrix(ctx, matrix)
    }

    /// Returns the Context retained by this vector.
    pub fn ctx(&self) -> &Context {
        &self.handle.get().context
    }

    /// Writes the C `isl_vec_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns the number of elements.
    pub fn len(&self) -> usize {
        self.matrix().cols()
    }

    /// Returns whether this vector contains no elements.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns one element as an exact integer [`Val`].
    pub fn element(&self, pos: usize) -> Val {
        assert!(pos < self.len(), "vector position is out of bounds");
        integer_to_val(self.ctx(), self.matrix().element(0, pos))
    }

    /// Replaces one element with an integral value.
    pub fn set_element(mut self, pos: usize, value: impl IntoVal) -> Self {
        assert!(pos < self.len(), "vector position is out of bounds");
        let value = integer_from_val(self.ctx(), value.into_val(self.ctx()));
        self.ctx().operation().checkpoint();
        self.handle.make_mut().matrix.set_element(0, pos, &value);
        self
    }

    /// Replaces every element with an integral value.
    pub fn fill(mut self, value: impl IntoVal) -> Self {
        let value = integer_from_val(self.ctx(), value.into_val(self.ctx()));
        let context = self.ctx().clone();
        let operation = context.operation();
        let data = self.handle.make_mut().matrix.data_mut();
        for element in data {
            operation.checkpoint();
            element.assign(&value);
        }
        self
    }

    /// Replaces every element with zero.
    pub fn clear(mut self) -> Self {
        let context = self.ctx().clone();
        let operation = context.operation();
        for element in self.handle.make_mut().matrix.data_mut() {
            operation.checkpoint();
            element.assign_i64(0);
        }
        self
    }

    /// Grows to at least `len`, initializing appended elements to zero.
    pub fn resize_zeroed(mut self, len: usize) -> Self {
        if len <= self.len() {
            return self;
        }
        let operation = self.ctx().operation();
        for _ in self.len()..len {
            operation.checkpoint();
        }
        let added = len - self.len();
        let old_len = self.len();
        self.handle
            .make_mut()
            .matrix
            .insert_zero_cols(old_len, added);
        self
    }

    /// Inserts `n` zero elements before `pos`.
    pub fn insert_zeros(mut self, pos: usize, n: usize) -> Self {
        if n == 0 {
            return self;
        }
        assert!(pos <= self.len(), "vector position is out of bounds");
        let operation = self.ctx().operation();
        for _ in 0..n {
            operation.checkpoint();
        }
        self.handle.make_mut().matrix.insert_zero_cols(pos, n);
        self
    }

    /// Removes the normalized element range.
    pub fn drop(mut self, range: impl RangeBounds<usize>) -> Self {
        let range = range_bounds(range, self.len());
        if range.is_empty() {
            return self;
        }
        assert!(range.end <= self.len(), "vector range is out of bounds");
        self.handle.make_mut().matrix.drop_cols(range);
        self
    }

    /// Moves a source range to the destination range beginning at `dst`.
    pub fn move_elements(mut self, dst: usize, src: impl RangeBounds<usize>) -> Self {
        let src = normalize_range(src, self.len());
        assert!(
            dst.checked_add(src.len())
                .is_some_and(|end| end <= self.len()),
            "destination vector range is out of bounds"
        );
        if src.is_empty() || dst == src.start {
            return self;
        }
        let operation = self.ctx().operation();
        for _ in 0..self.len() {
            operation.checkpoint();
        }
        self.handle.make_mut().matrix.move_cols(dst, src);
        self
    }

    /// Returns this vector followed by `other`.
    pub fn concat(self, other: Self) -> Self {
        assert_compatible(self.ctx(), other.ctx());
        if other.is_empty() {
            return self;
        }
        if self.is_empty() {
            return other;
        }
        let operation = self.ctx().operation();
        let mut data = Vec::with_capacity(
            self.len()
                .checked_add(other.len())
                .expect("vector length overflow"),
        );
        for value in self.matrix().data().iter().chain(other.matrix().data()) {
            operation.checkpoint();
            data.push(value.clone());
        }
        Self::from_matrix(self.ctx(), DenseMatrix::from_data(1, data.len(), data))
    }

    /// Sorts elements into ascending exact-integer order.
    pub fn sort(mut self) -> Self {
        let operation = self.ctx().operation();
        for _ in 0..self.len() {
            operation.checkpoint();
        }
        self.handle.make_mut().matrix.data_mut().sort();
        self
    }

    /// Divides by the non-negative gcd while preserving the coefficient signs.
    pub fn normalize(mut self) -> Self {
        let context = self.ctx().clone();
        normalize_row(self.handle.make_mut().matrix.data_mut(), &context);
        self
    }

    /// Treats element zero as a nonzero denominator and ceiling-divides all coordinates.
    pub fn ceil(mut self) -> Self {
        assert!(!self.is_empty(), "rational vector requires a denominator");
        let denominator = self.matrix().element(0, 0).clone();
        assert!(
            !denominator.is_zero(),
            "rational vector denominator is zero"
        );
        let context = self.ctx().clone();
        let operation = context.operation();
        let row = self.handle.make_mut().matrix.data_mut();
        for coordinate in &mut row[1..] {
            operation.checkpoint();
            let (quotient, _) = Integer::div_rem_ceil(coordinate, &denominator);
            *coordinate = quotient;
        }
        row[0].assign_i64(1);
        self
    }

    /// Compares one coordinate after checking Context and bounds.
    pub fn cmp_element(&self, other: &Self, pos: usize) -> Ordering {
        assert_compatible(self.ctx(), other.ctx());
        assert!(
            pos < self.len() && pos < other.len(),
            "vector position is out of bounds"
        );
        self.matrix()
            .element(0, pos)
            .cmp(other.matrix().element(0, pos))
    }

    /// Returns exact structural equality after checking Context compatibility.
    pub fn is_equal(&self, other: &Self) -> bool {
        assert_compatible(self.ctx(), other.ctx());
        self.matrix() == other.matrix()
    }

    /// Multiplies this row vector by `matrix`.
    pub fn mul_matrix(self, matrix: IntMat) -> Self {
        matrix.left_mul_vector(self)
    }

    pub(crate) fn from_matrix(context: &Context, matrix: DenseMatrix) -> Self {
        assert_eq!(matrix.rows(), 1, "IntVec storage must contain one row");
        Self {
            handle: CowHandle::new(IntVecData {
                context: context.clone(),
                matrix,
            }),
        }
    }

    pub(crate) fn matrix(&self) -> &DenseMatrix {
        &self.handle.get().matrix
    }

    pub(crate) fn matrix_mut(&mut self) -> &mut DenseMatrix {
        &mut self.handle.make_mut().matrix
    }

    pub(crate) fn same_allocation(&self, other: &Self) -> bool {
        self.handle.ptr_eq(&other.handle)
    }
}

impl Clone for IntVec {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl Add for IntVec {
    type Output = Self;

    fn add(mut self, other: Self) -> Self::Output {
        assert_compatible(self.ctx(), other.ctx());
        assert_eq!(self.len(), other.len(), "vector lengths do not match");
        let context = self.ctx().clone();
        let operation = context.operation();
        for (left, right) in self
            .handle
            .make_mut()
            .matrix
            .data_mut()
            .iter_mut()
            .zip(other.matrix().data())
        {
            operation.checkpoint();
            left.add_assign(right);
        }
        self
    }
}

impl Neg for IntVec {
    type Output = Self;

    fn neg(mut self) -> Self::Output {
        for value in self.handle.make_mut().matrix.data_mut() {
            value.neg_assign();
        }
        self
    }
}

impl fmt::Display for IntVec {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("[")?;
        for (index, value) in self.matrix().data().iter().enumerate() {
            if index != 0 {
                formatter.write_str(",")?;
            }
            fmt::Display::fmt(value, formatter)?;
        }
        formatter.write_str("]")
    }
}

impl fmt::Debug for IntVec {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("IntVec(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

pub(crate) fn integer_from_val(context: &Context, value: Val) -> Integer {
    assert_compatible(context, value.ctx());
    assert!(value.is_integer(), "coefficient value must be an integer");
    let bytes = value
        .abs_num_chunks(1)
        .expect("integer value must have a finite numerator");
    let mut result = Integer::from_unsigned_bytes_le(&bytes);
    if value.is_negative() {
        result.neg_assign();
    }
    result
}

pub(crate) fn integer_to_val(context: &Context, value: &Integer) -> Val {
    let mut result = Val::from_chunks(context, 1, &value.abs_bytes_le());
    if value.sign() == Ordering::Less {
        result = -result;
    }
    result
}

pub(crate) fn assert_compatible(left: &Context, right: &Context) {
    assert!(
        left.same_context(right),
        "coefficient values belong to different Contexts"
    );
}

pub(crate) fn normalize_row(values: &mut [Integer], context: &Context) {
    let operation = context.operation();
    let mut gcd = Integer::zero();
    for value in values.iter() {
        operation.checkpoint();
        gcd.gcd_assign(value);
    }
    if gcd.is_zero() {
        return;
    }
    for value in values.iter_mut() {
        operation.checkpoint();
        value.div_exact_assign(&gcd);
    }
}

fn normalize_range(range: impl RangeBounds<usize>, len: usize) -> std::ops::Range<usize> {
    let range = range_bounds(range, len);
    assert!(range.end <= len, "vector range is out of bounds");
    range
}

fn range_bounds(range: impl RangeBounds<usize>, len: usize) -> std::ops::Range<usize> {
    let start = match range.start_bound() {
        Bound::Included(&start) => start,
        Bound::Excluded(&start) => start
            .checked_add(1)
            .expect("excluded range start overflows usize"),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(&end) => end
            .checked_add(1)
            .expect("included range end overflows usize"),
        Bound::Excluded(&end) => end,
        Bound::Unbounded => len,
    };
    assert!(start <= end, "vector range is out of bounds");
    start..end
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    use super::*;

    assert_not_impl_any!(IntVec: Send, Sync);

    fn vector(context: &Context, values: &[i64]) -> IntVec {
        values.iter().enumerate().fold(
            IntVec::zero(context, values.len()),
            |vector, (pos, value)| vector.set_element(pos, *value),
        )
    }

    #[test]
    fn initialized_edits_and_formatting_are_exact() {
        let context = Context::new();
        let coefficients = vector(&context, &[3, -6, 9]);
        assert_eq!(coefficients.to_string(), "[3,-6,9]");
        assert_eq!(format!("{coefficients:?}"), "IntVec([3,-6,9])");
        assert_eq!(coefficients.clone().normalize().to_string(), "[1,-2,3]");
        assert_eq!(
            vector(&context, &[-3, 6, -9]).normalize().to_string(),
            "[-1,2,-3]"
        );
        assert_eq!(
            coefficients
                .clone()
                .insert_zeros(1, 2)
                .drop(2..3)
                .move_elements(0, 2..4)
                .to_string(),
            "[-6,9,3,0]"
        );
        assert_eq!(
            coefficients.clone().resize_zeroed(5).to_string(),
            "[3,-6,9,0,0]"
        );
        assert_eq!(coefficients.clone().clear().to_string(), "[0,0,0]");
        assert_eq!(coefficients.clone().fill(4).to_string(), "[4,4,4]");
        assert_eq!(coefficients.clone().sort().to_string(), "[-6,3,9]");
        assert_eq!((-coefficients).to_string(), "[-3,6,-9]");
    }

    #[test]
    fn arithmetic_ceil_comparison_and_context_contracts_hold() {
        let context = Context::new();
        let left = vector(&context, &[2, 3, -3]);
        let right = vector(&context, &[1, 4, 8]);
        assert_eq!((left.clone() + right.clone()).to_string(), "[3,7,5]");
        assert_eq!(left.clone().ceil().to_string(), "[1,2,-1]");
        assert_eq!(left.cmp_element(&right, 1), Ordering::Less);
        assert!(right.is_equal(&right.clone()));
        let other = Context::new();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                right.clone() + IntVec::zero(&other, 3)
            }))
            .is_err()
        );
    }

    #[test]
    fn clone_is_allocation_free_and_unique_write_reuses_the_handle() {
        let context = Context::new();
        let vector = IntVec::zero(&context, 4);
        let clone_allocations = measure(|| {
            let clone = black_box(vector.clone());
            let _ = black_box(clone);
        });
        assert_eq!(clone_allocations.count_total, 0);

        let unique = IntVec::zero(&context, 4);
        let identity = unique.handle.identity();
        let written = unique.set_element(2, 7);
        assert_eq!(identity, written.handle.identity());

        let original = written.clone();
        let changed = written.set_element(0, 9);
        assert!(!original.same_allocation(&changed));
        assert_eq!(original.element(0).num_i64(), Some(0));
        assert_eq!(changed.element(0).num_i64(), Some(9));
    }

    #[test]
    fn cancellation_does_not_publish_a_partial_shared_update() {
        let context = Context::new();
        let original = vector(&context, &[1, 2, 3]);
        let branch = original.clone();
        let result = context.with_checkpoint_budget(1, |_| branch.fill(9));
        assert!(result.is_err());
        assert_eq!(original.to_string(), "[1,2,3]");
    }
}
