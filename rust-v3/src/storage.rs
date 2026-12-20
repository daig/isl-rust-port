use crate::int::Int;
use crate::math::{raw_mat::RawMat, seq};
use crate::{Context, IntoVal, IslResult, MatrixError, Val};
use core::cmp::Ordering;
use core::fmt;
use std::ops::{Add, Neg, Range, Sub};
use std::rc::Rc;

#[cfg(test)]
pub(crate) use crate::int::{int_clones, reset_int_clones};

#[derive(Clone)]
struct IntVecInner {
    ctx: Context,
    values: Vec<Int>,
}

/// An opaque dense arbitrary-precision integer vector.
#[derive(Clone)]
pub struct IntVec(Rc<IntVecInner>);

impl Context {
    #[must_use]
    pub fn int_vec(&self, values: impl IntoIterator<Item = i64>) -> IntVec {
        self.record_op();
        IntVec(crate::cow::new(IntVecInner {
            ctx: self.clone(),
            values: values.into_iter().map(Int::from_i64).collect(),
        }))
    }
}

impl IntVec {
    /// Construct a zero-filled vector.
    #[must_use]
    pub fn zero(ctx: &Context, len: usize) -> Self {
        ctx.record_op();
        Self(crate::cow::new(IntVecInner {
            ctx: ctx.clone(),
            values: vec![Int::zero(); len],
        }))
    }

    pub(crate) fn from_ints(ctx: &Context, values: Vec<Int>) -> Self {
        Self(crate::cow::new(IntVecInner {
            ctx: ctx.clone(),
            values,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0.ctx
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.values.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.values.is_empty()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the vector.
    fn get(&self, position: usize) -> Val {
        let value = self
            .0
            .values
            .get(position)
            .expect("vector position out of bounds");
        Val::from_integer(self.ctx(), value.clone())
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the vector.
    fn set(mut self, position: usize, value: impl IntoVal) -> Self {
        assert!(position < self.len(), "vector position out of bounds");
        let integer = value.into_val(self.ctx()).into_storage_integer();
        crate::cow::make_mut(&mut self.0).values[position] = integer;
        self
    }

    #[must_use]
    pub fn element(&self, position: usize) -> Val {
        self.get(position)
    }

    #[must_use]
    #[track_caller]
    pub fn set_element(self, position: usize, value: impl IntoVal) -> Self {
        self.set(position, value)
    }

    #[must_use]
    pub fn is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0) || self.0.values == other.0.values
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        !seq::any_non_zero(&self.0.values)
    }

    /// # Panics
    ///
    /// Panics if `pos` is out of bounds for either vector.
    #[must_use]
    #[track_caller]
    pub fn cmp_element(&self, other: &Self, pos: usize) -> Ordering {
        assert!(
            pos < self.len() && pos < other.len(),
            "vector position out of bounds"
        );
        self.0.values[pos].cmp(&other.0.values[pos])
    }

    #[must_use]
    pub fn clear(mut self) -> Self {
        self.ctx().record_op();
        seq::clr(&mut crate::cow::make_mut(&mut self.0).values);
        self
    }

    /// # Panics
    ///
    /// Panics if `value` is not an integer or belongs to another context.
    #[must_use]
    #[track_caller]
    pub fn fill(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.ctx().record_op();
        assert!(value.is_integer(), "vector fill requires an integer");
        let integer = value.into_integer();
        seq::set(&mut crate::cow::make_mut(&mut self.0).values, &integer);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn scale(mut self, value: impl IntoVal) -> Self {
        let factor = value.into_val(self.ctx()).into_storage_integer();
        if factor == 1 {
            return self;
        }
        self.ctx().record_op();
        seq::scale(&mut crate::cow::make_mut(&mut self.0).values, &factor);
        self
    }

    /// # Panics
    ///
    /// Panics if `value` belongs to another context, is not a nonzero integer,
    /// or fails to divide every element exactly.
    #[must_use]
    #[track_caller]
    pub fn scale_down(mut self, value: impl IntoVal) -> Self {
        let divisor = value.into_val(self.ctx()).into_storage_integer();
        assert_ne!(divisor, 0, "vector scale-down divisor must be nonzero");
        assert!(
            self.0
                .values
                .iter()
                .all(|element| element.is_divisible_by(&divisor)),
            "vector scale-down must divide every element exactly"
        );
        if divisor == 1 {
            return self;
        }
        self.ctx().record_op();
        seq::scale_down(&mut crate::cow::make_mut(&mut self.0).values, &divisor);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn insert_zeros(self, pos: usize, n: usize) -> Self {
        self.insert(pos, n)
    }

    #[must_use]
    #[track_caller]
    pub fn drop(self, range: impl std::ops::RangeBounds<usize>) -> Self {
        let (start, end) = resolve_range(range, self.len());
        self.remove(start, end - start)
    }

    /// # Panics
    ///
    /// Panics if the source range or the resulting destination range is invalid.
    #[must_use]
    #[track_caller]
    pub fn move_elements(mut self, dst: usize, src: impl std::ops::RangeBounds<usize>) -> Self {
        let (start, end) = resolve_range(src, self.len());
        let count = end - start;
        let destination_end = dst
            .checked_add(count)
            .expect("vector destination range overflow");
        assert!(
            destination_end <= self.len(),
            "vector destination range out of bounds"
        );
        if count == 0 || dst == start {
            return self;
        }
        self.ctx().record_op();
        let values = &mut crate::cow::make_mut(&mut self.0).values;
        if dst < start {
            values[dst..end].rotate_right(count);
        } else {
            values[start..destination_end].rotate_left(count);
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn concat(mut self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        if other.is_empty() {
            return self;
        }
        if self.is_empty() {
            return other;
        }
        self.ctx().record_op();
        let mut values = other.into_values();
        crate::cow::make_mut(&mut self.0).values.append(&mut values);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn resize_zeroed(mut self, len: usize) -> Self {
        if len <= self.len() {
            return self;
        }
        self.ctx().record_op();
        let extra = len - self.len();
        crate::cow::make_mut(&mut self.0)
            .values
            .extend(std::iter::repeat_with(Int::zero).take(extra));
        self
    }

    /// # Panics
    ///
    /// Panics if the affine vector length overflows.
    #[must_use]
    pub fn linear_to_affine(mut self) -> Self {
        self.len()
            .checked_add(1)
            .expect("affine vector length overflow");
        self.ctx().record_op();
        crate::cow::make_mut(&mut self.0)
            .values
            .insert(0, Int::zero());
        self
    }

    #[must_use]
    pub fn sort(mut self) -> Self {
        self.ctx().record_op();
        crate::cow::make_mut(&mut self.0).values.sort_unstable();
        self
    }

    #[must_use]
    pub fn normalize(mut self) -> Self {
        self.ctx().record_op();
        seq::normalize(&mut crate::cow::make_mut(&mut self.0).values);
        self
    }

    /// # Panics
    ///
    /// Panics if the vector is empty or if the denominator is zero and there are numerators.
    #[must_use]
    pub fn ceil(mut self) -> Self {
        assert!(
            !self.is_empty(),
            "rational vector requires a denominator element"
        );
        assert!(
            self.len() == 1 || !self.0.values[0].is_zero(),
            "rational vector denominator must be nonzero"
        );
        self.ctx().record_op();
        let values = &mut crate::cow::make_mut(&mut self.0).values;
        let denominator = core::mem::replace(&mut values[0], Int::one());
        seq::cdiv_q(&mut values[1..], &denominator);
        self
    }

    /// # Panics
    ///
    /// Panics if the contexts differ or the vector length differs from the matrix row count.
    #[must_use]
    #[track_caller]
    #[allow(clippy::needless_pass_by_value)] // Preserve the consuming public API.
    pub fn mul_matrix(self, matrix: IntMat) -> Self {
        self.ctx().assert_same(matrix.ctx());
        assert_eq!(self.len(), matrix.rows(), "vector-matrix shape mismatch");
        self.ctx().record_op();
        let columns = matrix.columns();
        let mut product = vec![Int::zero(); columns];
        for (row, factor) in self.0.values.iter().enumerate() {
            if factor.is_zero() {
                continue;
            }
            let source = &matrix.0.values[row * columns..(row + 1) * columns];
            seq::addmul(&mut product, factor, source);
        }
        Self::from_ints(self.ctx(), product)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the insertion range.
    fn insert(mut self, position: usize, count: usize) -> Self {
        assert!(position <= self.len(), "vector position out of bounds");
        if count == 0 {
            return self;
        }
        self.ctx().record_op();
        crate::cow::make_mut(&mut self.0)
            .values
            .splice(
                position..position,
                std::iter::repeat_with(Int::zero).take(count),
            )
            .for_each(drop);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the range overflows or lies outside the vector.
    fn remove(mut self, position: usize, count: usize) -> Self {
        let end = position.checked_add(count).expect("vector range overflow");
        assert!(end <= self.len(), "vector range out of bounds");
        if count == 0 {
            return self;
        }
        crate::cow::make_mut(&mut self.0)
            .values
            .drain(position..end)
            .for_each(drop);
        self
    }

    pub(crate) fn values(&self) -> &[Int] {
        &self.0.values
    }

    pub(crate) fn into_values(self) -> Vec<Int> {
        Rc::try_unwrap(self.0).map_or_else(|shared| shared.values.clone(), |inner| inner.values)
    }
}

impl fmt::Debug for IntVec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(&self.0.values).finish()
    }
}

macro_rules! vector_binary {
    ($trait:ident, $method:ident, $op:tt) => {
        impl $trait<&IntVec> for IntVec {
            type Output = IntVec;

            #[track_caller]
            fn $method(mut self, other: &IntVec) -> IntVec {
                self.ctx().assert_same(other.ctx());
                assert_eq!(self.len(), other.len(), "vector length mismatch");
                self.ctx().record_op();
                let left = &mut crate::cow::make_mut(&mut self.0).values;
                for (dst, src) in left.iter_mut().zip(other.values()) {
                    *dst $op src;
                }
                self
            }
        }

        impl $trait for &IntVec {
            type Output = IntVec;

            #[track_caller]
            fn $method(self, other: Self) -> IntVec {
                self.clone().$method(other)
            }
        }
    };
}

vector_binary!(Add, add, +=);
vector_binary!(Sub, sub, -=);

impl Add for IntVec {
    type Output = Self;

    #[track_caller]
    fn add(self, other: Self) -> Self {
        if Rc::strong_count(&self.0) > 1 && Rc::strong_count(&other.0) == 1 {
            other + &self
        } else {
            self + &other
        }
    }
}

impl Sub for IntVec {
    type Output = Self;

    #[track_caller]
    fn sub(self, other: Self) -> Self {
        self - &other
    }
}

impl Add<IntVec> for &IntVec {
    type Output = IntVec;
    #[track_caller]
    fn add(self, other: IntVec) -> IntVec {
        other + self
    }
}

impl Sub<IntVec> for &IntVec {
    type Output = IntVec;
    #[track_caller]
    fn sub(self, other: IntVec) -> IntVec {
        self - &other
    }
}

impl Neg for &IntVec {
    type Output = IntVec;
    fn neg(self) -> IntVec {
        -self.clone()
    }
}

impl Neg for IntVec {
    type Output = Self;

    fn neg(mut self) -> Self::Output {
        self.ctx().record_op();
        for value in &mut crate::cow::make_mut(&mut self.0).values {
            value.neg_assign();
        }
        self
    }
}

fn resolve_range(range: impl std::ops::RangeBounds<usize>, len: usize) -> (usize, usize) {
    use std::ops::Bound;
    let start = match range.start_bound() {
        Bound::Included(&s) => s,
        Bound::Excluded(&s) => s.checked_add(1).expect("range overflow"),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(&e) => e.checked_add(1).expect("range overflow"),
        Bound::Excluded(&e) => e,
        Bound::Unbounded => len,
    };
    assert!(start <= end && end <= len, "range out of bounds");
    (start, end)
}

#[derive(Clone)]
struct IntMatInner {
    ctx: Context,
    rows: usize,
    columns: usize,
    values: Vec<Int>,
}

/// An opaque row-major arbitrary-precision integer matrix.
#[derive(Clone)]
pub struct IntMat(Rc<IntMatInner>);

impl Context {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the rows have different widths.
    pub fn int_mat(&self, rows: Vec<Vec<i64>>) -> IntMat {
        let columns = rows.first().map_or(0, Vec::len);
        assert!(
            rows.iter().all(|row| row.len() == columns),
            "matrix rows have different widths"
        );
        self.record_op();
        let row_count = rows.len();
        IntMat(crate::cow::new(IntMatInner {
            ctx: self.clone(),
            rows: row_count,
            columns,
            values: rows.into_iter().flatten().map(Int::from_i64).collect(),
        }))
    }
}

impl IntMat {
    /// Construct a zero-filled matrix.
    ///
    /// # Panics
    ///
    /// Panics if `rows * columns` exceeds [`usize::MAX`].
    #[must_use]
    #[track_caller]
    pub fn zero(ctx: &Context, rows: usize, columns: usize) -> Self {
        ctx.record_op();
        Self::zeroed(ctx, rows, columns)
    }

    #[track_caller]
    fn zeroed(ctx: &Context, rows: usize, columns: usize) -> Self {
        let len = rows.checked_mul(columns).expect("matrix size overflow");
        Self(crate::cow::new(IntMatInner {
            ctx: ctx.clone(),
            rows,
            columns,
            values: vec![Int::zero(); len],
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0.ctx
    }

    #[must_use]
    pub fn rows(&self) -> usize {
        self.0.rows
    }

    #[must_use]
    fn columns(&self) -> usize {
        self.0.columns
    }

    #[must_use]
    #[track_caller]
    fn get(&self, row: usize, column: usize) -> Val {
        Val::from_integer(self.ctx(), self.integer(row, column).clone())
    }

    #[track_caller]
    fn integer(&self, row: usize, column: usize) -> &Int {
        &self.0.values[self.index(row, column)]
    }

    #[must_use]
    #[track_caller]
    fn set(mut self, row: usize, column: usize, value: impl IntoVal) -> Self {
        let index = self.index(row, column);
        let integer = value.into_val(self.ctx()).into_storage_integer();
        crate::cow::make_mut(&mut self.0).values[index] = integer;
        self
    }

    #[must_use]
    pub fn element(&self, row: usize, column: usize) -> Val {
        self.get(row, column)
    }

    #[must_use]
    #[track_caller]
    pub fn set_element(self, row: usize, column: usize, value: impl IntoVal) -> Self {
        self.set(row, column, value)
    }

    #[must_use]
    pub fn cols(&self) -> usize {
        self.columns()
    }

    #[must_use]
    pub fn is_equal(&self, other: &Self) -> bool {
        self.plain_is_equal(other)
    }

    #[must_use]
    pub fn is_scaled_identity(&self) -> bool {
        if self.rows() != self.columns() {
            return false;
        }
        if self.rows() == 0 {
            return true;
        }
        let columns = self.columns();
        let scale = &self.0.values[0];
        (0..self.rows()).all(|row| {
            (0..columns).all(|column| {
                let value = &self.0.values[row * columns + column];
                if row == column {
                    value == scale
                } else {
                    value.is_zero()
                }
            })
        })
    }

    #[must_use]
    fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.rows == other.0.rows
                && self.0.columns == other.0.columns
                && self.0.values == other.0.values)
    }

    #[must_use]
    pub fn identity(ctx: &Context, size: usize) -> Self {
        ctx.record_op();
        Self::identity_matrix(ctx, size)
    }

    fn identity_matrix(ctx: &Context, size: usize) -> Self {
        let mut mat = Self::zeroed(ctx, size, size);
        let inner = crate::cow::make_mut(&mut mat.0);
        for i in 0..size {
            inner.values[i * size + i] = Int::from_i64(1);
        }
        mat
    }

    #[must_use]
    pub fn from_row(row: IntVec) -> Self {
        let ctx = row.ctx().clone();
        let values = row.into_values();
        let columns = values.len();
        Self(crate::cow::new(IntMatInner {
            ctx,
            rows: 1,
            columns,
            values,
        }))
    }

    /// # Panics
    ///
    /// Panics if the resulting row count or matrix size overflows.
    #[must_use]
    #[track_caller]
    pub fn append_zero_rows(mut self, n: usize) -> Self {
        if n == 0 {
            return self;
        }
        let rows = self
            .rows()
            .checked_add(n)
            .expect("matrix row count overflow");
        let cols = self.columns();
        let added = n.checked_mul(cols).expect("matrix size overflow");
        self.ctx().record_op();
        let inner = crate::cow::make_mut(&mut self.0);
        inner.rows = rows;
        inner
            .values
            .extend(std::iter::repeat_with(Int::zero).take(added));
        self
    }

    /// # Panics
    ///
    /// Panics if the resulting column count or matrix size overflows.
    #[must_use]
    #[track_caller]
    pub fn append_zero_cols(mut self, n: usize) -> Self {
        if n == 0 {
            return self;
        }
        let rows = self.rows();
        let old_cols = self.columns();
        let columns = old_cols
            .checked_add(n)
            .expect("matrix column count overflow");
        let capacity = rows.checked_mul(columns).expect("matrix size overflow");
        self.ctx().record_op();
        let inner = crate::cow::make_mut(&mut self.0);
        let source = core::mem::take(&mut inner.values);
        let mut source = source.into_iter();
        let mut next = Vec::with_capacity(capacity);
        for _ in 0..rows {
            next.extend(source.by_ref().take(old_cols));
            next.extend(std::iter::repeat_with(Int::zero).take(n));
        }
        inner.columns = columns;
        inner.values = next;
        self
    }

    /// # Panics
    ///
    /// Panics if `pos` is past the end of the rows or the resulting matrix size overflows.
    #[must_use]
    #[track_caller]
    pub fn insert_zero_rows(mut self, pos: usize, n: usize) -> Self {
        assert!(pos <= self.rows(), "row position out of bounds");
        if n == 0 {
            return self;
        }
        let rows = self
            .rows()
            .checked_add(n)
            .expect("matrix row count overflow");
        let cols = self.columns();
        let added = n.checked_mul(cols).expect("matrix size overflow");
        self.ctx().record_op();
        let inner = crate::cow::make_mut(&mut self.0);
        let idx = pos * cols;
        inner
            .values
            .splice(idx..idx, std::iter::repeat_with(Int::zero).take(added));
        inner.rows = rows;
        self
    }

    /// # Panics
    ///
    /// Panics if `pos` is past the end of the columns or the resulting matrix size overflows.
    #[must_use]
    #[track_caller]
    pub fn insert_zero_cols(mut self, pos: usize, n: usize) -> Self {
        assert!(pos <= self.columns(), "column position out of bounds");
        if n == 0 {
            return self;
        }
        let rows = self.rows();
        let old_cols = self.columns();
        let columns = old_cols
            .checked_add(n)
            .expect("matrix column count overflow");
        let capacity = rows.checked_mul(columns).expect("matrix size overflow");
        self.ctx().record_op();
        let inner = crate::cow::make_mut(&mut self.0);
        let source = core::mem::take(&mut inner.values);
        let mut source = source.into_iter();
        let mut next = Vec::with_capacity(capacity);
        for _ in 0..rows {
            next.extend(source.by_ref().take(pos));
            next.extend(std::iter::repeat_with(Int::zero).take(n));
            next.extend(source.by_ref().take(old_cols - pos));
        }
        inner.columns = columns;
        inner.values = next;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn drop_rows(mut self, range: impl std::ops::RangeBounds<usize>) -> Self {
        let (start, end) = resolve_range(range, self.rows());
        if start == end {
            return self;
        }
        self.ctx().record_op();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        inner.values.drain(start * cols..end * cols);
        inner.rows -= end - start;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn drop_cols(mut self, range: impl std::ops::RangeBounds<usize>) -> Self {
        let (start, end) = resolve_range(range, self.columns());
        if start == end {
            return self;
        }
        self.ctx().record_op();
        let rows = self.rows();
        let old_cols = self.columns();
        let n = end - start;
        let inner = crate::cow::make_mut(&mut self.0);
        let source = core::mem::take(&mut inner.values);
        let mut source = source.into_iter();
        let mut next = Vec::with_capacity(rows * (old_cols - n));
        for _ in 0..rows {
            next.extend(source.by_ref().take(start));
            source.by_ref().take(n).for_each(drop);
            next.extend(source.by_ref().take(old_cols - end));
        }
        inner.columns -= n;
        inner.values = next;
        self
    }

    /// # Panics
    ///
    /// Panics if the contexts or column counts differ, or the resulting matrix size overflows.
    #[must_use]
    #[track_caller]
    pub fn concat_rows(mut self, bottom: Self) -> Self {
        self.ctx().assert_same(bottom.ctx());
        assert_eq!(self.columns(), bottom.columns(), "column mismatch");
        let add_rows = bottom.rows();
        let total_rows = self
            .rows()
            .checked_add(add_rows)
            .expect("matrix row count overflow");
        if bottom.rows() == 0 {
            return self;
        }
        if self.rows() == 0 {
            return bottom;
        }
        self.ctx().record_op();
        let mut values = match Rc::try_unwrap(bottom.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let inner = crate::cow::make_mut(&mut self.0);
        inner.rows = total_rows;
        inner.values.append(&mut values);
        self
    }

    /// # Panics
    ///
    /// Panics if the contexts differ, the row has the wrong width, or the resulting matrix size overflows.
    #[must_use]
    #[track_caller]
    pub fn append_row(self, bottom: IntVec) -> Self {
        self.ctx().assert_same(bottom.ctx());
        assert_eq!(self.columns(), bottom.len(), "row width mismatch");
        self.concat_rows(Self::from_row(bottom))
    }

    /// # Panics
    ///
    /// Panics if `a` and `b` differ and either row index is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn swap_rows(mut self, a: usize, b: usize) -> Self {
        if a == b {
            return self;
        }
        assert!(a < self.rows() && b < self.rows(), "row out of bounds");
        self.ctx().record_op();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        for c in 0..cols {
            inner.values.swap(a * cols + c, b * cols + c);
        }
        self
    }

    /// # Panics
    ///
    /// Panics if `row` is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn negate_row(mut self, row: usize) -> Self {
        assert!(row < self.rows(), "row out of bounds");
        let columns = self.columns();
        if self.0.values[row * columns..(row + 1) * columns]
            .iter()
            .all(Int::is_zero)
        {
            return self;
        }
        self.ctx().record_op();
        for value in
            &mut crate::cow::make_mut(&mut self.0).values[row * columns..(row + 1) * columns]
        {
            value.neg_assign();
        }
        self
    }

    /// # Panics
    ///
    /// Panics if `a` and `b` differ and either column index is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn swap_cols(mut self, a: usize, b: usize) -> Self {
        if a == b {
            return self;
        }
        assert!(
            a < self.columns() && b < self.columns(),
            "column out of bounds"
        );
        self.ctx().record_op();
        let rows = self.rows();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        for r in 0..rows {
            inner.values.swap(r * cols + a, r * cols + b);
        }
        self
    }

    /// # Panics
    ///
    /// Panics if the source range is invalid, or the destination range for a move
    /// is invalid.
    #[must_use]
    #[track_caller]
    pub fn move_cols(mut self, dst: usize, src: impl std::ops::RangeBounds<usize>) -> Self {
        let (start, end) = resolve_range(src, self.columns());
        let count = end - start;
        if count == 0 || dst == start {
            return self;
        }
        let destination_end = dst
            .checked_add(count)
            .expect("matrix destination range overflow");
        assert!(
            destination_end <= self.columns(),
            "matrix destination range out of bounds"
        );
        self.ctx().record_op();
        let rows = self.rows();
        let columns = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        for row in inner.values.chunks_mut(columns).take(rows) {
            if dst < start {
                row[dst..end].rotate_right(count);
            } else {
                row[start..destination_end].rotate_left(count);
            }
        }
        self
    }

    #[must_use]
    pub fn transpose(mut self) -> Self {
        self.ctx().record_op();
        let rows = self.rows();
        let columns = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        if !inner.values.is_empty() {
            let mut destination_for_source = (0..inner.values.len())
                .map(|index| (index % columns) * rows + index / columns)
                .collect::<Vec<_>>();
            for destination in 0..inner.values.len() {
                while destination_for_source[destination] != destination {
                    let source = destination_for_source[destination];
                    inner.values.swap(destination, source);
                    destination_for_source.swap(destination, source);
                }
            }
        }
        inner.rows = columns;
        inner.columns = rows;
        self
    }

    /// # Panics
    ///
    /// Panics if `row` is out of bounds.
    #[must_use]
    pub fn normalize_row(mut self, row: usize) -> Self {
        assert!(row < self.rows(), "row out of bounds");
        self.ctx().record_op();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        let start = row * cols;
        seq::normalize(&mut inner.values[start..start + cols]);
        self
    }

    /// # Panics
    ///
    /// Panics if the matrix has entries and they are all zero.
    #[must_use]
    pub fn normalize(mut self) -> Self {
        self.ctx().record_op();
        let gcd = seq::gcd(&self.0.values);
        if gcd == 1 {
            return self;
        }
        assert!(
            !gcd.is_zero() || self.0.values.is_empty(),
            "cannot normalize an all-zero nonempty matrix"
        );
        if gcd > 1 {
            seq::scale_down(&mut crate::cow::make_mut(&mut self.0).values, &gcd);
        }
        self
    }

    /// # Panics
    ///
    /// Panics if the contexts differ, the left column count differs from the right
    /// row count, or the resulting matrix size overflows.
    #[must_use]
    #[track_caller]
    #[allow(clippy::needless_pass_by_value)] // Preserve the consuming public API.
    pub fn product(self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        assert_eq!(
            self.columns(),
            other.rows(),
            "matrix product shape mismatch"
        );
        self.ctx().record_op();
        let m = self.rows();
        let n = self.columns();
        let p = other.columns();
        let ctx = self.ctx().clone();
        let mut values = vec![Int::zero(); m.checked_mul(p).expect("matrix product size overflow")];
        for i in 0..m {
            let dst = &mut values[i * p..(i + 1) * p];
            for k in 0..n {
                let factor = &self.0.values[i * n + k];
                if factor.is_zero() {
                    continue;
                }
                seq::addmul(dst, factor, &other.0.values[k * p..(k + 1) * p]);
            }
        }
        Self(crate::cow::new(IntMatInner {
            ctx,
            rows: m,
            columns: p,
            values,
        }))
    }

    /// # Panics
    ///
    /// Panics if the contexts differ or the matrix column count differs from the vector length.
    #[must_use]
    #[track_caller]
    #[allow(clippy::needless_pass_by_value)] // Preserve the consuming public API.
    pub fn mul_vector(self, vector: IntVec) -> IntVec {
        self.ctx().assert_same(vector.ctx());
        assert_eq!(self.columns(), vector.len(), "matrix-vector shape mismatch");
        self.ctx().record_op();
        let rows = self.rows();
        let cols = self.columns();
        let ctx = self.ctx().clone();
        let out = (0..rows)
            .map(|row| {
                seq::inner_product(
                    &self.0.values[row * cols..(row + 1) * cols],
                    &vector.0.values,
                )
            })
            .collect();
        IntVec::from_ints(&ctx, out)
    }

    #[must_use]
    #[track_caller]
    pub fn block_diagonal(self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        let ctx = self.ctx().clone();
        ctx.record_op();
        let result = RawMat::block_diagonal(self.into_raw(), other.into_raw(), || ctx.record_op());
        Self::from_raw(&ctx, result)
    }

    /// # Panics
    ///
    /// Panics if the contexts or row counts differ, either matrix has no denominator
    /// row or column, either denominator row has a zero denominator or nonzero
    /// coefficients, or the resulting matrix size overflows.
    #[must_use]
    #[track_caller]
    pub fn affine_direct_sum(self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        assert_eq!(
            self.rows(),
            other.rows(),
            "affine direct sum requires equal row counts"
        );
        assert!(
            self.rows() >= 1,
            "affine direct sum requires at least one row"
        );
        assert!(
            self.columns() >= 1 && other.columns() >= 1,
            "affine direct sum requires denominator columns"
        );
        assert!(
            (1..self.columns()).all(|column| self.0.values[column].is_zero()),
            "left affine denominator row has nonzero coefficients"
        );
        assert!(
            (1..other.columns()).all(|column| other.0.values[column].is_zero()),
            "right affine denominator row has nonzero coefficients"
        );
        assert!(
            !self.0.values[0].is_zero() && !other.0.values[0].is_zero(),
            "affine direct sum denominators must be nonzero"
        );
        let rows = self.rows();
        let left_columns = self.columns();
        let right_columns = other.columns();
        let columns = left_columns
            .checked_add(right_columns)
            .and_then(|sum| sum.checked_sub(1))
            .expect("affine direct sum column count overflow");
        self.ctx().record_op();
        let ctx = self.ctx().clone();
        let denominator = seq::lcm([&self.0.values[0], &other.0.values[0]]);
        let left_scale = denominator.div_exact(&self.0.values[0]);
        let right_scale = denominator.div_exact(&other.0.values[0]);
        let left = match Rc::try_unwrap(self.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let right = match Rc::try_unwrap(other.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let mut values = vec![
            Int::zero();
            rows.checked_mul(columns)
                .expect("affine matrix size overflow")
        ];
        values[0] = denominator;
        for row in 1..rows {
            values[row * columns] = Int::sum_products(
                &left_scale,
                &left[row * left_columns],
                &right_scale,
                &right[row * right_columns],
            );
            for column in 1..left_columns {
                values[row * columns + column] = &left_scale * &left[row * left_columns + column];
            }
            for column in 1..right_columns {
                values[row * columns + left_columns + column - 1] =
                    &right_scale * &right[row * right_columns + column];
            }
        }
        Self(crate::cow::new(IntMatInner {
            ctx,
            rows,
            columns,
            values,
        }))
    }

    /// # Panics
    ///
    /// Panics if the dimensions or size of the affine matrix overflow.
    #[must_use]
    pub fn linear_to_affine(self) -> Self {
        let rows = self.rows();
        let columns = self.columns();
        let affine_rows = rows.checked_add(1).expect("affine row count overflow");
        let affine_columns = columns
            .checked_add(1)
            .expect("affine column count overflow");
        self.ctx().record_op();
        let ctx = self.ctx().clone();
        let source = match Rc::try_unwrap(self.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let mut source = source.into_iter();
        let capacity = affine_rows
            .checked_mul(affine_columns)
            .expect("affine matrix size overflow");
        let mut values = Vec::with_capacity(capacity);
        values.push(Int::from_i64(1));
        values.extend((0..columns).map(|_| Int::zero()));
        for _ in 0..rows {
            values.push(Int::zero());
            values.extend(source.by_ref().take(columns));
        }
        debug_assert_eq!(values.len(), capacity);
        Self(crate::cow::new(IntMatInner {
            ctx,
            rows: affine_rows,
            columns: affine_columns,
            values,
        }))
    }

    /// # Panics
    ///
    /// Panics unless the matrix has a row and column and its first row starts with
    /// one followed by zeros.
    #[must_use]
    #[track_caller]
    pub fn affine_to_linear(self) -> Self {
        assert!(
            self.rows() >= 1 && self.columns() >= 1,
            "affine_to_linear requires a homogeneous row and column"
        );
        assert!(
            self.0.values[0] == 1
                && (1..self.columns()).all(|column| self.0.values[column].is_zero()),
            "affine_to_linear requires a normalized homogeneous row"
        );
        let rows = self.rows();
        let columns = self.columns();
        let linear_rows = rows - 1;
        let linear_columns = columns - 1;
        self.ctx().record_op();
        let ctx = self.ctx().clone();
        let source = match Rc::try_unwrap(self.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let capacity = linear_rows
            .checked_mul(linear_columns)
            .expect("linear matrix size overflow");
        let mut values = Vec::with_capacity(capacity);
        let mut source = source.into_iter();
        source.by_ref().take(columns).for_each(drop);
        for _ in 0..linear_rows {
            let _ = source.next().expect("affine row has a constant column");
            values.extend(source.by_ref().take(linear_columns));
        }
        debug_assert_eq!(values.len(), capacity);
        Self(crate::cow::new(IntMatInner {
            ctx,
            rows: linear_rows,
            columns: linear_columns,
            values,
        }))
    }

    #[must_use]
    pub fn initial_non_zero_cols(&self) -> usize {
        let cols = self.columns();
        let rows = self.rows();
        let mut count = 0;
        for c in 0..cols {
            let nonzero = (0..rows).any(|r| !self.0.values[r * cols + c].is_zero());
            if nonzero {
                count += 1;
            } else {
                break;
            }
        }
        count
    }

    #[must_use]
    pub fn rank(&self) -> usize {
        let matrix = RawMat::from_packed(self.rows(), self.columns(), self.0.values.clone());
        let (h, _, _) = matrix.hermite_left(false, false, false, || self.ctx().record_op());
        h.hermite_first_zero_col(0, self.rows())
    }

    /// # Panics
    ///
    /// Panics if the contexts or column counts differ.
    #[must_use]
    pub fn has_linearly_independent_rows(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        assert_eq!(self.columns(), other.columns(), "column mismatch");
        let stacked = self.clone().concat_rows(other.clone());
        stacked.rank() == self.rank() + other.rank()
    }

    /// Left Hermite normal form: returns `(H, U, Q)` with `M * U = H` and `M = H * Q`.
    ///
    /// Port of `isl_mat_left_hermite`.
    #[must_use]
    pub fn left_hermite(self, neg: bool) -> (Self, Self, Self) {
        let ctx = self.ctx().clone();
        let (h, u, q) = self
            .into_raw()
            .hermite_left(neg, true, true, || ctx.record_op());
        (
            Self::from_raw(&ctx, h),
            Self::from_raw(&ctx, u),
            Self::from_raw(&ctx, q),
        )
    }

    /// Computes an integral matrix whose product on the right is a scaled identity.
    ///
    /// # Errors
    ///
    /// Returns [`MatrixError::RankDeficient`] if the matrix lacks full row rank.
    #[track_caller]
    pub fn right_inverse(self) -> Result<Self, MatrixError> {
        let ctx = self.ctx().clone();
        ctx.record_op();
        let inverse = self.into_raw().hermite_right_inverse(|| {
            ctx.record_op();
            Ok(())
        })?;
        Ok(Self::from_raw(&ctx, inverse))
    }

    /// Computes the same integer right inverse as [`Self::right_inverse`], checking the
    /// context's abort flag and operation quota during Hermite reduction.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted, the quota is exhausted, or the
    /// matrix lacks full row rank.
    pub fn try_right_inverse(&self) -> IslResult<Self> {
        let ctx = self.ctx();
        ctx.check_tick()?;
        let inverse = self
            .clone()
            .into_raw()
            .hermite_right_inverse(|| ctx.check_tick())?;
        Ok(Self::from_raw(ctx, inverse))
    }

    /// Compress an affine equality system and return both coordinate transforms.
    ///
    /// # Panics
    ///
    /// Panics if the compression fails or the context interrupts the computation.
    #[must_use]
    pub fn variable_compression(self) -> (Self, Self) {
        self.try_variable_compression()
            .expect("invalid compression")
    }

    /// Compute the compression with cancellation and operation quota checks.
    ///
    /// # Errors
    ///
    /// Returns an error if the system is invalid, lacks the required rank,
    /// or the context interrupts the computation.
    pub fn try_variable_compression(&self) -> IslResult<(Self, Self)> {
        let ctx = self.ctx();
        ctx.check_tick()?;
        let (t, inverse) =
            crate::math::equalities::variable_compression(&self.clone().into_raw(), true, || {
                ctx.check_tick()
            })?;
        Ok((
            Self::from_raw(ctx, t),
            Self::from_raw(
                ctx,
                inverse.ok_or_else(|| {
                    crate::IslError::Internal("missing compression inverse".into())
                })?,
            ),
        ))
    }

    /// Compress the variables starting at `first` and return both coordinate transforms.
    ///
    /// # Panics
    ///
    /// Panics if the compression fails or the context interrupts the computation.
    #[must_use]
    pub fn final_variable_compression(self, first: usize) -> (Self, Self) {
        self.try_final_variable_compression(first)
            .expect("invalid compression")
    }

    /// Compute the compression with cancellation and operation quota checks.
    ///
    /// # Errors
    ///
    /// Returns an error if the system is invalid, lacks the required rank,
    /// or the context interrupts the computation.
    pub fn try_final_variable_compression(&self, first: usize) -> IslResult<(Self, Self)> {
        let ctx = self.ctx();
        ctx.check_tick()?;
        let (t, inverse) = crate::math::equalities::final_variable_compression(
            &self.clone().into_raw(),
            first,
            true,
            || ctx.check_tick(),
        )?;
        Ok((
            Self::from_raw(ctx, t),
            Self::from_raw(
                ctx,
                inverse.ok_or_else(|| {
                    crate::IslError::Internal("missing compression inverse".into())
                })?,
            ),
        ))
    }

    /// Return the affine lattice of solutions to the row-wise congruences modulo `d`.
    ///
    /// # Panics
    ///
    /// Panics if the compression fails or the context interrupts the computation.
    #[must_use]
    pub fn parameter_compression(self, d: IntVec) -> Self {
        self.ctx().assert_same(d.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick().expect("context unavailable");
        let transform = crate::math::equalities::parameter_compression(
            &self.into_raw(),
            d.into_values(),
            || ctx.check_tick(),
        )
        .expect("invalid compression");
        Self::from_raw(&ctx, transform)
    }

    /// Compute the compression with cancellation and operation quota checks.
    ///
    /// # Errors
    ///
    /// Returns an error if the system is invalid, lacks the required rank,
    /// or the context interrupts the computation.
    pub fn try_parameter_compression(&self, d: &IntVec) -> IslResult<Self> {
        self.ctx().assert_same(d.ctx());
        let ctx = self.ctx();
        ctx.check_tick()?;
        let t = crate::math::equalities::parameter_compression(
            &self.clone().into_raw(),
            d.clone().into_values(),
            || ctx.check_tick(),
        )?;
        Ok(Self::from_raw(ctx, t))
    }

    /// Return the affine lattice of parameters for which the equality system admits integer variables.
    ///
    /// # Panics
    ///
    /// Panics if the compression fails or the context interrupts the computation.
    #[must_use]
    pub fn parameter_compression_ext(self, a: Self) -> Self {
        self.ctx().assert_same(a.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick().expect("context unavailable");
        let transform = crate::math::equalities::parameter_compression_ext(
            &self.into_raw(),
            a.into_raw(),
            || ctx.check_tick(),
        )
        .expect("invalid compression");
        Self::from_raw(&ctx, transform)
    }

    /// Compute the compression with cancellation and operation quota checks.
    ///
    /// # Errors
    ///
    /// Returns an error if the system is invalid, lacks the required rank,
    /// or the context interrupts the computation.
    pub fn try_parameter_compression_ext(&self, a: &Self) -> IslResult<Self> {
        self.ctx().assert_same(a.ctx());
        let ctx = self.ctx();
        ctx.check_tick()?;
        let t = crate::math::equalities::parameter_compression_ext(
            &self.clone().into_raw(),
            a.clone().into_raw(),
            || ctx.check_tick(),
        )?;
        Ok(Self::from_raw(ctx, t))
    }

    /// Compute a scaled integral solution `x` of `A x = d b` for square,
    /// nonsingular `A`. The positive scale `d` is the LCM of the diagonal
    /// pivots after fraction-free row elimination of `A`, as in C isl.
    /// For a zero-dimensional system, the scale is 1.
    ///
    /// # Panics
    ///
    /// Panics if `A` is nonsquare or the vector length does not match.
    ///
    /// # Errors
    ///
    /// Returns `MatrixError::Singular` if the square matrix has no inverse.
    #[track_caller]
    pub fn solve_vector(self, vector: IntVec) -> Result<IntVec, MatrixError> {
        self.ctx().assert_same(vector.ctx());
        assert_eq!(self.rows(), vector.len(), "row mismatch");
        let ctx = self.ctx().clone();
        let right = RawMat::from_packed(vector.len(), 1, vector.into_values());
        let solved = self.into_raw().inverse_product(right, || ctx.record_op())?;
        let (_, _, values) = solved.into_packed();
        Ok(IntVec::from_ints(&ctx, values))
    }

    /// Compute a scaled integral inverse product `X = d A⁻¹ B` (that is,
    /// `A X = d B`) for square, nonsingular `A`. The positive scale `d`
    /// is the LCM of the diagonal pivots after fraction-free row elimination
    /// of `A` and is independent of `B`. Matches C `isl_mat_inverse_product`.
    /// For a zero-dimensional system, the scale is 1.
    ///
    /// # Panics
    ///
    /// Panics if `A` is nonsquare or the two matrices have different row counts.
    ///
    /// # Errors
    ///
    /// Returns `MatrixError::Singular` if the square matrix has no inverse.
    #[track_caller]
    pub fn solve_matrix(self, right: Self) -> Result<Self, MatrixError> {
        self.ctx().assert_same(right.ctx());
        assert_eq!(self.rows(), right.rows(), "row mismatch");
        let ctx = self.ctx().clone();
        let solved = self
            .into_raw()
            .inverse_product(right.into_raw(), || ctx.record_op())?;
        Ok(Self::from_raw(&ctx, solved))
    }

    /// # Errors
    ///
    /// Returns [`MatrixError::RankDeficient`] if the first `rows` rows are dependent,
    /// or [`MatrixError::NonPrimitive`] if they cannot be extended to a unimodular matrix.
    ///
    /// # Panics
    ///
    /// Panics if the matrix is not square or `rows` exceeds its row count.
    #[track_caller]
    pub fn unimodular_complete(self, rows: usize) -> Result<Self, MatrixError> {
        let ctx = self.ctx().clone();
        let completed = self
            .into_raw()
            .unimodular_complete(rows, || ctx.record_op())?;
        Ok(Self::from_raw(&ctx, completed))
    }

    #[must_use]
    pub fn row_basis(self) -> Self {
        reverse_gauss(self)
    }

    /// # Panics
    ///
    /// Panics if the contexts or column counts differ, or the combined matrix size overflows.
    #[must_use]
    pub fn row_basis_extension(self, basis: Self) -> Self {
        self.ctx().assert_same(basis.ctx());
        assert_eq!(
            self.columns(),
            basis.columns(),
            "row basis extension column mismatch"
        );
        let basis_rows = basis.rows();
        let combined = basis.concat_rows(self);
        let ctx = combined.ctx().clone();
        let rows = combined.rows();
        let columns = combined.columns();
        let (hermite, _, inverse) = combined
            .into_raw()
            .hermite_left(false, false, true, || ctx.record_op());
        let basis_rank = hermite.hermite_first_zero_col(0, basis_rows);
        let combined_rank = hermite.hermite_first_zero_col(basis_rank, rows);
        let extension = inverse
            .submatrix(basis_rank..combined_rank, 0..columns)
            .to_owned();
        Self::from_raw(&ctx, extension)
    }

    #[must_use]
    pub fn right_kernel(self) -> Self {
        let ctx = self.ctx().clone();
        let kernel = self.into_raw().right_kernel(|| ctx.record_op());
        Self::from_raw(&ctx, kernel)
    }

    pub(crate) fn into_raw(self) -> RawMat {
        let (rows, columns) = (self.rows(), self.columns());
        let values = Rc::try_unwrap(self.0)
            .map_or_else(|shared| shared.values.clone(), |inner| inner.values);
        RawMat::from_packed(rows, columns, values)
    }

    pub(crate) fn from_raw(ctx: &Context, raw: RawMat) -> Self {
        let (rows, columns, values) = raw.into_packed();
        Self(crate::cow::new(IntMatInner {
            ctx: ctx.clone(),
            rows,
            columns,
            values,
        }))
    }

    #[track_caller]
    fn index(&self, row: usize, column: usize) -> usize {
        assert!(row < self.0.rows, "matrix row out of bounds");
        assert!(column < self.0.columns, "matrix column out of bounds");
        row * self.0.columns + column
    }
}

fn eliminate_integer_row(
    inner: &mut IntMatInner,
    destination: usize,
    source: usize,
    position: usize,
) {
    let columns = inner.columns;
    let (destination_row, source_row): (&mut [Int], &[Int]) = if destination < source {
        let (before, after) = inner.values.split_at_mut(source * columns);
        (
            &mut before[destination * columns..(destination + 1) * columns],
            &after[..columns],
        )
    } else {
        let (before, after) = inner.values.split_at_mut(destination * columns);
        (
            &mut after[..columns],
            &before[source * columns..(source + 1) * columns],
        )
    };
    seq::elim(destination_row, source_row, position, None);
    seq::normalize(destination_row);
}

fn reverse_gauss(mut matrix: IntMat) -> IntMat {
    let rows = matrix.rows();
    let columns = matrix.columns();
    if rows == 0 {
        return matrix;
    }
    matrix.ctx().record_op();
    let mut remaining_rows = rows;
    let mut remaining_columns = columns;
    while remaining_rows > 0 {
        matrix.ctx().record_op();
        let row = remaining_rows - 1;
        let (pivot_row, pivot_column) = loop {
            if remaining_columns == 0 {
                let drop = remaining_rows;
                let inner = crate::cow::make_mut(&mut matrix.0);
                inner.values.drain(0..drop * columns);
                inner.rows -= drop;
                return matrix;
            }
            let column = remaining_columns - 1;
            if let Some(pivot) = (0..=row)
                .rev()
                .find(|&candidate| !matrix.0.values[candidate * columns + column].is_zero())
            {
                break (pivot, column);
            }
            remaining_columns -= 1;
        };
        if pivot_row != row {
            let inner = crate::cow::make_mut(&mut matrix.0);
            for column in 0..columns {
                inner
                    .values
                    .swap(pivot_row * columns + column, row * columns + column);
            }
        }
        if matrix.0.values[row * columns + pivot_column] < 0 {
            let inner = crate::cow::make_mut(&mut matrix.0);
            for column in 0..columns {
                inner.values[row * columns + column].neg_assign();
            }
        }
        for destination in 0..rows {
            if destination == row || matrix.0.values[destination * columns + pivot_column].is_zero()
            {
                continue;
            }
            matrix.ctx().record_op();
            eliminate_integer_row(
                crate::cow::make_mut(&mut matrix.0),
                destination,
                row,
                pivot_column,
            );
        }
        remaining_rows -= 1;
    }
    matrix
}

impl Neg for IntMat {
    type Output = Self;
    fn neg(mut self) -> Self::Output {
        self.ctx().record_op();
        for value in &mut crate::cow::make_mut(&mut self.0).values {
            value.neg_assign();
        }
        self
    }
}

impl fmt::Debug for IntMat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        for row in self.0.values.chunks(self.0.columns.max(1)) {
            list.entry(&row);
        }
        list.finish()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CoeffCategory {
    Param,
    In,
    Out,
    Local,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RowLayout {
    pub(crate) parameters: usize,
    pub(crate) inputs: usize,
    pub(crate) outputs: usize,
    pub(crate) locals: usize,
}

impl RowLayout {
    pub(crate) fn for_set(n_param: usize, n_set: usize, n_local: usize) -> Self {
        Self {
            parameters: n_param,
            inputs: 0,
            outputs: n_set,
            locals: n_local,
        }
    }

    pub(crate) fn for_map(n_param: usize, n_in: usize, n_out: usize, n_local: usize) -> Self {
        Self {
            parameters: n_param,
            inputs: n_in,
            outputs: n_out,
            locals: n_local,
        }
    }

    pub(crate) fn variable_width(self) -> usize {
        self.parameters + self.inputs + self.outputs + self.locals
    }

    pub(crate) fn constraint_width(self) -> usize {
        1 + self.variable_width()
    }

    pub(crate) fn range(self, category: CoeffCategory, prefix: usize) -> Range<usize> {
        let param = prefix..prefix + self.parameters;
        let input = param.end..param.end + self.inputs;
        let output = input.end..input.end + self.outputs;
        let local = output.end..output.end + self.locals;
        match category {
            CoeffCategory::Param => param,
            CoeffCategory::In => input,
            CoeffCategory::Out => output,
            CoeffCategory::Local => local,
        }
    }
}

pub(crate) fn realign_values(
    values: &mut Vec<Int>,
    prefix: usize,
    source_len: usize,
    destination_len: usize,
    positions: &[usize],
) {
    assert_eq!(
        positions.len(),
        source_len,
        "coefficient reordering width mismatch"
    );
    assert!(
        prefix + source_len <= values.len(),
        "coefficient reordering range out of bounds"
    );
    let old_len = values.len();
    let source = core::mem::take(values);
    let mut source = source.into_iter();
    let mut target = Vec::with_capacity(old_len - source_len + destination_len);
    target.extend(source.by_ref().take(prefix));
    let mut reordered = Vec::with_capacity(destination_len);
    reordered.resize_with(destination_len, Int::zero);
    for (position, value) in positions
        .iter()
        .copied()
        .zip(source.by_ref().take(source_len))
    {
        assert!(
            position < destination_len,
            "coefficient reordering position out of bounds"
        );
        reordered[position] = value;
    }
    target.extend(reordered);
    target.extend(source);
    *values = target;
}

/// Dense coefficients with independently allocated rows and initialized trailing slack.
/// Only the first `columns` entries of each row are active; all spare entries are zero.
pub(crate) struct DenseRows {
    columns: usize,
    allocated_columns: usize,
    data: std::collections::VecDeque<Vec<Int>>,
    spare_rows: Vec<Vec<Int>>,
}

impl Clone for DenseRows {
    fn clone(&self) -> Self {
        let mut result = Self::empty(self.columns);
        for row in &self.data {
            result.push(row[..self.columns].to_vec());
        }
        result
    }
}

impl fmt::Debug for DenseRows {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list()
            .entries(self.data.iter().map(|row| &row[..self.columns]))
            .finish()
    }
}

impl PartialEq for DenseRows {
    fn eq(&self, other: &Self) -> bool {
        self.columns == other.columns
            && self.rows() == other.rows()
            && self
                .data
                .iter()
                .zip(&other.data)
                .all(|(left, right)| left[..self.columns] == right[..self.columns])
    }
}

impl Eq for DenseRows {}

impl DenseRows {
    pub(crate) fn empty(columns: usize) -> Self {
        Self {
            columns,
            allocated_columns: columns,
            data: std::collections::VecDeque::new(),
            spare_rows: Vec::new(),
        }
    }

    pub(crate) fn rows(&self) -> usize {
        self.data.len()
    }

    pub(crate) fn columns(&self) -> usize {
        self.columns
    }

    #[track_caller]
    pub(crate) fn row(&self, position: usize) -> &[Int] {
        &self.data[position][..self.columns]
    }

    #[allow(dead_code)] // Used by the context-free relation algorithms.
    pub(crate) fn row_mut(&mut self, position: usize) -> &mut [Int] {
        &mut self.data[position][..self.columns]
    }

    #[allow(dead_code)] // Used by the context-free relation algorithms.
    pub(crate) fn row_pair_mut(&mut self, i: usize, j: usize) -> (&mut [Int], &mut [Int]) {
        assert_ne!(i, j, "row pair must be distinct");
        assert!(
            i < self.rows() && j < self.rows(),
            "coefficient row out of bounds"
        );
        let (first, second) = self.data.as_mut_slices();
        let split = first.len();
        let (a, b) = if i < split && j >= split {
            (&mut first[i], &mut second[j - split])
        } else if i >= split && j < split {
            (&mut second[i - split], &mut first[j])
        } else {
            let (rows, offset) = if i < split {
                (first, 0)
            } else {
                (second, split)
            };
            let (i, j) = (i - offset, j - offset);
            if i < j {
                let (before, after) = rows.split_at_mut(j);
                (&mut before[i], &mut after[0])
            } else {
                let (before, after) = rows.split_at_mut(i);
                (&mut after[0], &mut before[j])
            }
        };
        (&mut a[..self.columns], &mut b[..self.columns])
    }

    #[allow(dead_code)] // Used by the context-free relation algorithms.
    pub(crate) fn swap_rows(&mut self, i: usize, j: usize) {
        self.data.swap(i, j);
    }

    /// Remove a row in constant time. Its backing storage includes trailing zero slack.
    pub(crate) fn swap_remove_row(&mut self, position: usize) -> Vec<Int> {
        self.data
            .swap_remove_back(position)
            .expect("coefficient row out of bounds")
    }

    /// Move an existing row (including its zero slack) to the front.
    pub(crate) fn prepend_row(&mut self, mut row: Vec<Int>) {
        assert!(row.len() >= self.columns, "coefficient row width mismatch");
        debug_assert!(row[self.columns..].iter().all(Int::is_zero));
        row.resize_with(self.allocated_columns, Int::zero);
        self.data.push_front(row);
    }

    #[allow(dead_code)] // Used by the context-free relation algorithms.
    pub(crate) fn sort_rows_by(&mut self, mut compare: impl FnMut(&[Int], &[Int]) -> Ordering) {
        let columns = self.columns;
        self.data
            .make_contiguous()
            .sort_by(|a, b| compare(&a[..columns], &b[..columns]));
    }

    #[track_caller]
    pub(crate) fn push(&mut self, mut row: Vec<Int>) {
        assert_eq!(row.len(), self.columns, "coefficient row width mismatch");
        row.resize_with(self.allocated_columns, Int::zero);
        self.data.push_back(row);
    }

    /// Initialize extra columns up front so activating reserved columns is constant-time.
    pub(crate) fn reserve_columns(&mut self, columns: usize) {
        if columns <= self.allocated_columns {
            return;
        }
        for row in self.data.iter_mut().chain(&mut self.spare_rows) {
            row.resize_with(columns, Int::zero);
        }
        self.allocated_columns = columns;
    }

    pub(crate) fn reserve_zero_rows(&mut self, count: usize) {
        self.data.reserve(count);
        while self.spare_rows.len() < count {
            self.spare_rows
                .push((0..self.allocated_columns).map(|_| Int::zero()).collect());
        }
    }

    pub(crate) fn spare_columns(&self) -> usize {
        self.allocated_columns - self.columns
    }

    pub(crate) fn spare_row_count(&self) -> usize {
        self.spare_rows.len()
    }

    pub(crate) fn push_zero_row(&mut self) {
        let row = self
            .spare_rows
            .pop()
            .unwrap_or_else(|| (0..self.allocated_columns).map(|_| Int::zero()).collect());
        self.data.push_back(row);
    }

    pub(crate) fn insert_columns(&mut self, position: usize, count: usize) {
        assert!(position <= self.columns, "column position out of bounds");
        let columns = self
            .columns
            .checked_add(count)
            .expect("coefficient column count overflow");
        self.reserve_columns(columns);
        if position != self.columns && count != 0 {
            for row in &mut self.data {
                row[position..columns].rotate_right(count);
            }
        }
        self.columns = columns;
    }

    pub(crate) fn drop_columns(&mut self, position: usize, count: usize) {
        let end = position.checked_add(count).expect("column range overflow");
        assert!(end <= self.columns, "column range out of bounds");
        if count == 0 {
            return;
        }
        let columns = self.columns - count;
        for row in &mut self.data {
            row[position..self.columns].rotate_left(count);
            for value in &mut row[columns..self.columns] {
                *value = Int::zero();
            }
        }
        self.columns = columns;
    }

    pub(crate) fn move_columns(&mut self, destination: usize, source: usize, count: usize) {
        let end = source.checked_add(count).expect("column range overflow");
        assert!(end <= self.columns, "column source range out of bounds");
        assert!(
            destination <= self.columns,
            "column destination out of bounds"
        );
        assert!(
            destination <= source || destination >= end,
            "destination cannot lie inside moved columns"
        );
        if count == 0 || destination == source || destination == end {
            return;
        }
        for row in &mut self.data {
            if destination < source {
                row[destination..end].rotate_right(count);
            } else {
                row[source..destination].rotate_left(count);
            }
        }
    }

    pub(crate) fn insert_rows(&mut self, position: usize, count: usize) {
        assert!(position <= self.rows(), "row position out of bounds");
        self.reserve_zero_rows(count);
        for _ in 0..count {
            let row = self.spare_rows.pop().expect("reserved row");
            self.data.insert(position, row);
        }
    }

    pub(crate) fn drop_rows(&mut self, position: usize, count: usize) {
        let end = position.checked_add(count).expect("row range overflow");
        assert!(end <= self.rows(), "row range out of bounds");
        self.data.drain(position..end).for_each(drop);
    }

    pub(crate) fn realign_columns(
        &mut self,
        prefix: usize,
        source_len: usize,
        destination_len: usize,
        positions: &[usize],
    ) {
        assert_eq!(
            positions.len(),
            source_len,
            "coefficient reordering width mismatch"
        );
        let end = prefix
            .checked_add(source_len)
            .expect("coefficient reordering range overflow");
        assert!(
            end <= self.columns,
            "coefficient reordering range out of bounds"
        );
        assert!(
            positions.iter().all(|&pos| pos < destination_len),
            "coefficient reordering position out of bounds"
        );
        let columns = (self.columns - source_len)
            .checked_add(destination_len)
            .expect("coefficient column count overflow");
        self.reserve_columns(columns);
        for row in &mut self.data {
            row.truncate(self.columns);
            realign_values(row, prefix, source_len, destination_len, positions);
            row.resize_with(self.allocated_columns, Int::zero);
        }
        self.columns = columns;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::assert_panics;

    fn values(row: &[Int]) -> Vec<i64> {
        row.iter()
            .map(|value| value.to_i64().expect("small test integer"))
            .collect()
    }

    #[test]
    fn matrix_rank_avoids_context_bound_scalar_allocations() {
        Context::with(|ctx| {
            let matrix = ctx.int_mat(vec![vec![12, -21, 18, 35], vec![9, 4, -7, 22]]);
            crate::cow::reset_outer_allocations();
            assert_eq!(matrix.rank(), 2);
            assert_eq!(crate::cow::outer_allocations(), 0);
        });
    }

    #[test]
    fn matrix_algorithms_allocate_only_result_handles_and_preserve_shared_inputs() {
        Context::with(|ctx| {
            let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 5]]);
            let right = ctx.int_mat(vec![vec![2], vec![4]]);
            let vector = ctx.int_vec([2, 4]);
            crate::cow::reset_outer_allocations();
            let _ = matrix.clone().left_hermite(false);
            assert_eq!(crate::cow::outer_allocations(), 3);
            crate::cow::reset_outer_allocations();
            let _ = matrix.clone().right_inverse().unwrap();
            assert_eq!(crate::cow::outer_allocations(), 1);
            crate::cow::reset_outer_allocations();
            let _ = matrix.clone().right_kernel();
            assert_eq!(crate::cow::outer_allocations(), 1);
            crate::cow::reset_outer_allocations();
            let _ = matrix.clone().unimodular_complete(1).unwrap();
            assert_eq!(crate::cow::outer_allocations(), 1);
            crate::cow::reset_outer_allocations();
            let _ = matrix.clone().solve_matrix(right.clone()).unwrap();
            assert_eq!(crate::cow::outer_allocations(), 1);
            crate::cow::reset_outer_allocations();
            let _ = matrix.clone().solve_vector(vector.clone()).unwrap();
            assert_eq!(crate::cow::outer_allocations(), 1);
            crate::cow::reset_outer_allocations();
            let _ = matrix.clone().block_diagonal(right.clone());
            assert_eq!(crate::cow::outer_allocations(), 1);
            assert_eq!(values(&matrix.0.values), [1, 2, 3, 5]);
            assert_eq!(values(&right.0.values), [2, 4]);
            assert_eq!(values(&vector.0.values), [2, 4]);
        });
    }

    #[test]
    fn matrix_algorithm_wrappers_record_operations_and_checked_inverse_observes_abort() {
        Context::with(|ctx| {
            let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 5]]);
            let vector = ctx.int_vec([2, 4]);
            ctx.abort();
            reset_int_clones();
            assert_eq!(
                matrix.try_right_inverse().unwrap_err(),
                crate::IslError::Aborted
            );
            assert_eq!(int_clones(), 0);
            ctx.resume();

            ctx.reset_operations();
            assert_eq!(matrix.rank(), 2);
            assert!(ctx.operations() > 0);
            ctx.reset_operations();
            let _ = matrix.clone().left_hermite(false);
            assert!(ctx.operations() > 0);
            ctx.reset_operations();
            let _ = matrix.clone().right_inverse().unwrap();
            assert!(ctx.operations() > 0);
            ctx.reset_operations();
            let _ = matrix.clone().right_kernel();
            assert!(ctx.operations() > 0);
            ctx.reset_operations();
            let _ = matrix.clone().unimodular_complete(1).unwrap();
            assert!(ctx.operations() > 0);
            ctx.reset_operations();
            let _ = matrix.solve_vector(vector).unwrap();
            assert!(ctx.operations() > 0);
        });
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn frozen_vector_matrix_surface_uses_canonical_operations() {
        crate::Context::with(|ctx| {
            let vector = IntVec::zero(&ctx, 3)
                .set_element(0, 3)
                .set_element(1, -6)
                .set_element(2, 9);
            assert!(vector.ctx().same_context(&ctx));
            assert_eq!(vector.len(), 3);
            assert!(!vector.is_empty());
            assert_eq!(vector.element(1).to_i64(), Some(-6));
            assert_eq!(
                vector.cmp_element(&ctx.int_vec([3, -7, 9]), 1),
                Ordering::Greater
            );
            assert!(vector.clone().is_equal(&ctx.int_vec([3, -6, 9])));
            assert_eq!(
                values(&vector.clone().insert_zeros(1, 2).0.values),
                [3, 0, 0, -6, 9]
            );
            assert!(
                vector
                    .clone()
                    .insert_zeros(1, 2)
                    .drop(1..3)
                    .is_equal(&vector)
            );
            assert_eq!(
                values(&vector.clone().move_elements(0, 1..3).0.values),
                [-6, 9, 3]
            );
            assert_eq!(
                values(&ctx.int_vec([1, 2]).concat(ctx.int_vec([3])).0.values),
                [1, 2, 3]
            );
            assert_eq!(
                values(&ctx.int_vec([1, 2]).resize_zeroed(4).0.values),
                [1, 2, 0, 0]
            );
            assert_eq!(values(&ctx.int_vec([3, -1, 2]).sort().0.values), [-1, 2, 3]);
            assert_eq!(values(&ctx.int_vec([6, -9]).normalize().0.values), [2, -3]);
            assert_eq!(
                values(&(ctx.int_vec([1, 2]) + ctx.int_vec([3, 4])).0.values),
                [4, 6]
            );
            assert_eq!(values(&(-ctx.int_vec([1, -2])).0.values), [-1, 2]);
            assert_eq!(
                values(&IntVec::zero(&ctx, 3).fill(7).clear().0.values),
                [0, 0, 0]
            );
            assert!(!vector.is_zero());
            assert!(IntVec::zero(&ctx, 3).is_zero());
            assert_eq!(values(&vector.clone().scale(-2).0.values), [-6, 12, -18]);
            assert_eq!(
                values(&vector.clone().scale(2).scale_down(2).0.values),
                [3, -6, 9]
            );
            assert_eq!(
                values(&vector.clone().linear_to_affine().0.values),
                [0, 3, -6, 9]
            );
            assert_eq!(values(&vector.0.values), [3, -6, 9]);
            let huge = ctx.val(200).pow2();
            let huge_vector = IntVec::zero(&ctx, 1)
                .set_element(0, huge.clone())
                .scale(-3)
                .scale_down(-3);
            assert_eq!(huge_vector.element(0), huge);

            let matrix = IntMat::zero(&ctx, 2, 3)
                .set_element(0, 0, 1)
                .set_element(0, 1, 2)
                .set_element(0, 2, 3)
                .set_element(1, 0, 4)
                .set_element(1, 1, 5)
                .set_element(1, 2, 6);
            assert!(matrix.ctx().same_context(&ctx));
            assert_eq!((matrix.rows(), matrix.cols()), (2, 3));
            assert_eq!(matrix.element(1, 2).to_i64(), Some(6));
            assert!(
                matrix
                    .clone()
                    .is_equal(&ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6],]))
            );
            assert_eq!(
                (matrix.clone().append_zero_rows(1).rows(), matrix.cols()),
                (3, 3)
            );
            assert_eq!(matrix.clone().append_zero_cols(1).cols(), 4);
            assert!(
                matrix
                    .clone()
                    .insert_zero_rows(1, 1)
                    .drop_rows(1..2)
                    .is_equal(&matrix)
            );
            assert!(
                matrix
                    .clone()
                    .insert_zero_cols(1, 1)
                    .drop_cols(1..2)
                    .is_equal(&matrix)
            );

            let row = IntMat::from_row(ctx.int_vec([1, 2]));
            assert_eq!((row.rows(), row.cols()), (1, 2));
            let rows = row
                .clone()
                .concat_rows(IntMat::from_row(ctx.int_vec([3, 4])));
            assert_eq!(values(&rows.0.values), [1, 2, 3, 4]);
            assert_eq!(
                values(&row.clone().append_row(ctx.int_vec([3, 4])).0.values),
                [1, 2, 3, 4]
            );
            assert_eq!(
                values(
                    &ctx.int_mat(vec![vec![1, 2]])
                        .block_diagonal(ctx.int_mat(vec![vec![3], vec![4]]))
                        .0
                        .values
                ),
                [1, 2, 0, 0, 0, 3, 0, 0, 4]
            );
            let square = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
            assert_eq!(
                values(&square.clone().swap_rows(0, 1).0.values),
                [3, 4, 1, 2]
            );
            assert_eq!(
                values(&square.clone().swap_cols(0, 1).0.values),
                [2, 1, 4, 3]
            );
            assert!(IntMat::identity(&ctx, 0).is_scaled_identity());
            assert!(IntMat::zero(&ctx, 2, 2).is_scaled_identity());
            assert!(
                ctx.int_mat(vec![vec![-7, 0], vec![0, -7]])
                    .is_scaled_identity()
            );
            assert!(!square.is_scaled_identity());
            assert!(!matrix.is_scaled_identity());
            assert_eq!(
                values(&square.clone().negate_row(1).0.values),
                [1, 2, -3, -4]
            );
            assert_eq!(values(&square.0.values), [1, 2, 3, 4]);
            assert_eq!(
                values(&matrix.clone().move_cols(0, 2..3).0.values),
                [3, 1, 2, 6, 4, 5]
            );
            assert_eq!(values(&square.clone().transpose().0.values), [1, 3, 2, 4]);
            assert!(
                square
                    .clone()
                    .product(IntMat::identity(&ctx, 2))
                    .is_equal(&square)
            );
            assert_eq!(
                values(&square.clone().mul_vector(ctx.int_vec([1, 1])).0.values),
                [3, 7]
            );
            assert_eq!(ctx.int_mat(vec![vec![1, 0, 3]]).initial_non_zero_cols(), 1);
            let first = ctx.int_mat(vec![vec![1, 0]]);
            assert!(first.has_linearly_independent_rows(&ctx.int_mat(vec![vec![0, 1]])));
            assert!(!first.has_linearly_independent_rows(&ctx.int_mat(vec![vec![2, 0]])));
        });
    }

    #[test]
    fn row_table_surgery_moves_row_ownership_and_exposes_only_active_columns() {
        let mut rows = DenseRows::empty(2);
        rows.reserve_columns(4);
        for i in 0..4 {
            rows.push([i, 10 + i].into_iter().map(Int::from_i64).collect());
        }
        let first_address = rows.row(0).as_ptr();
        let last_address = rows.row(3).as_ptr();
        reset_int_clones();
        rows.swap_rows(0, 3);
        assert_eq!(rows.row(3).as_ptr(), first_address);
        let removed = rows.swap_remove_row(1);
        assert_eq!(rows.row(1).as_ptr(), first_address);
        rows.prepend_row(removed);
        assert_eq!(rows.row(1).as_ptr(), last_address);
        // Borrow pairs in both directions across a potentially wrapped deque.
        let (first, last) = rows.row_pair_mut(0, 3);
        first[1] = Int::from_i64(40);
        last[1] = Int::from_i64(50);
        let (last, first) = rows.row_pair_mut(3, 0);
        assert_eq!(last[1], 50);
        assert_eq!(first[1], 40);
        rows.sort_rows_by(|a, b| a[0].cmp(&b[0]));
        assert_eq!(values(rows.row(0)), [0, 10]);
        assert_eq!(values(rows.row(1)), [1, 40]);
        assert_eq!(values(rows.row(2)), [2, 50]);
        assert_eq!(values(rows.row(3)), [3, 13]);
        rows.insert_columns(2, 2);
        rows.row_mut(0)[2] = Int::from_i64(99);
        rows.drop_columns(2, 2);
        rows.insert_columns(2, 2);
        assert_eq!(values(rows.row(0)), [0, 10, 0, 0]);
        assert_eq!(int_clones(), 0);
    }

    #[test]
    fn row_layout_and_dense_column_moves_keep_exact_offsets() {
        let layout = RowLayout::for_map(2, 3, 4, 5);
        assert_eq!(layout.range(CoeffCategory::Param, 1), 1..3);
        assert_eq!(layout.range(CoeffCategory::In, 1), 3..6);
        assert_eq!(layout.range(CoeffCategory::Out, 1), 6..10);
        assert_eq!(layout.range(CoeffCategory::Local, 1), 10..15);
        assert_eq!(layout.variable_width(), 14);
        assert_eq!(layout.constraint_width(), 15);

        let mut rows = DenseRows::empty(5);
        rows.push([0, 1, 2, 3, 4].into_iter().map(Int::from_i64).collect());
        rows.push([5, 6, 7, 8, 9].into_iter().map(Int::from_i64).collect());
        assert_eq!(rows.rows(), 2);
        assert_eq!(rows.columns(), 5);
        rows.move_columns(5, 1, 2);
        assert_eq!(values(rows.row(0)), [0, 3, 4, 1, 2]);
        assert_eq!(values(rows.row(1)), [5, 8, 9, 6, 7]);
    }

    #[test]
    fn unique_contiguous_coefficient_surgery_moves_without_integer_clones() {
        use crate::cow::{outer_allocations, reset_outer_allocations};
        let mut rows = DenseRows::empty(6);
        rows.push((0..6).map(Int::from_i64).collect());
        rows.push((6..12).map(Int::from_i64).collect());

        reset_int_clones();
        rows.insert_columns(2, 2);
        rows.move_columns(8, 4, 2);
        rows.drop_columns(2, 2);
        rows.realign_columns(1, 3, 4, &[2, 0, 3]);
        assert_eq!(int_clones(), 0);
        assert_eq!(rows.columns(), 7);
        assert_eq!(values(rows.row(0)), [0, 4, 0, 1, 5, 2, 3]);
        assert_eq!(values(rows.row(1)), [6, 10, 0, 7, 11, 8, 9]);

        let mut coefficients = [0, 1, 2, 3]
            .into_iter()
            .map(Int::from_i64)
            .collect::<Vec<_>>();
        reset_int_clones();
        realign_values(&mut coefficients, 1, 2, 3, &[2, 0]);
        assert_eq!(int_clones(), 0);
        assert_eq!(values(&coefficients), [0, 2, 0, 1, 3]);

        crate::Context::with(|ctx| {
            let vector = ctx.int_vec([0, 1, 2, 3, 4, 5]);
            reset_int_clones();
            let vector = vector.insert(2, 2).move_elements(6, 4..6).remove(2, 2);
            assert_eq!(int_clones(), 0);
            assert_eq!(values(&vector.0.values), [0, 1, 4, 5, 2, 3]);

            let matrix = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            reset_int_clones();
            let matrix = matrix.set(1, 1, 9);
            assert_eq!(int_clones(), 0);
            assert_eq!(values(&matrix.0.values), [1, 2, 3, 4, 9, 6]);

            let matrix = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            reset_int_clones();
            reset_outer_allocations();
            let matrix = matrix.transpose();
            assert_eq!(int_clones(), 0);
            assert_eq!(outer_allocations(), 0);
            assert_eq!(values(&matrix.0.values), [1, 4, 2, 5, 3, 6]);

            let matrix = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            reset_int_clones();
            let matrix = matrix
                .append_zero_cols(1)
                .insert_zero_cols(1, 1)
                .drop_cols(3..4);
            assert_eq!(int_clones(), 0);
            assert_eq!(values(&matrix.0.values), [1, 0, 2, 0, 4, 0, 5, 0]);
        });
    }

    #[test]
    fn shared_storage_mutation_clones_one_outer_and_preserves_siblings() {
        use crate::cow::{outer_allocations, reset_outer_allocations};

        crate::Context::with(|ctx| {
            let vector = ctx.int_vec([1, 2, 3, 4]);
            let retained_vector = vector.clone();
            let replacement = ctx.val(9);
            reset_outer_allocations();
            reset_int_clones();
            let vector = vector.set(2, replacement);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(int_clones(), 4);
            assert_eq!(values(&retained_vector.0.values), [1, 2, 3, 4]);
            assert_eq!(values(&vector.0.values), [1, 2, 9, 4]);

            let matrix = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            let retained_matrix = matrix.clone();
            reset_outer_allocations();
            reset_int_clones();
            let matrix = matrix
                .append_zero_cols(1)
                .insert_zero_cols(1, 1)
                .drop_cols(3..4);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(int_clones(), 6);
            assert_eq!(values(&retained_matrix.0.values), [1, 2, 3, 4, 5, 6]);
            assert_eq!(values(&matrix.0.values), [1, 0, 2, 0, 4, 0, 5, 0]);

            let matrix = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            let retained_matrix = matrix.clone();
            reset_outer_allocations();
            reset_int_clones();
            let matrix = matrix.transpose();
            assert_eq!(outer_allocations(), 1);
            assert_eq!(int_clones(), 6);
            assert_eq!(values(&retained_matrix.0.values), [1, 2, 3, 4, 5, 6]);
            assert_eq!(values(&matrix.0.values), [1, 4, 2, 5, 3, 6]);
        });
    }
    #[test]
    fn row_basis_and_extension_match_exact_integer_reduction() {
        crate::Context::with(|ctx| {
            let basis = ctx.int_mat(vec![vec![2, 0], vec![1, 0]]).row_basis();
            assert_eq!((basis.rows(), basis.columns()), (1, 2));
            assert_eq!(values(&basis.0.values), [1, 0]);

            let signed = ctx
                .int_mat(vec![vec![-2, 0], vec![-4, 0], vec![0, 0]])
                .row_basis();
            assert_eq!(values(&signed.0.values), [4, 0]);

            let extension = ctx
                .int_mat(vec![vec![0, 1]])
                .row_basis_extension(ctx.int_mat(vec![vec![1, 0]]));
            assert_eq!((extension.rows(), extension.columns()), (1, 2));
            assert_eq!(values(&extension.0.values), [0, 1]);

            let redundant = ctx
                .int_mat(vec![vec![2, 0], vec![3, 0]])
                .row_basis_extension(ctx.int_mat(vec![vec![1, 0]]));
            assert_eq!((redundant.rows(), redundant.columns()), (0, 2));

            let zero_rows = IntMat::zero(&ctx, 0, 3).row_basis();
            assert_eq!((zero_rows.rows(), zero_rows.columns()), (0, 3));
            let zero_columns = IntMat::zero(&ctx, 3, 0).row_basis();
            assert_eq!((zero_columns.rows(), zero_columns.columns()), (0, 0));

            let shared = ctx.int_mat(vec![vec![2, 0], vec![1, 0]]);
            let retained = shared.clone();
            let _ = shared.row_basis();
            assert_eq!(values(&retained.0.values), [2, 0, 1, 0]);

            let candidates = ctx.int_mat(vec![vec![0, 1]]);
            let basis = ctx.int_mat(vec![vec![1, 0]]);
            let retained_candidates = candidates.clone();
            let retained_basis = basis.clone();
            let _ = candidates.row_basis_extension(basis);
            assert_eq!(values(&retained_candidates.0.values), [0, 1]);
            assert_eq!(values(&retained_basis.0.values), [1, 0]);
        });
    }

    #[test]
    fn row_concatenation_preserves_independent_zero_width_row_counts() {
        use crate::cow::{outer_allocations, reset_outer_allocations};

        crate::Context::with(|ctx| {
            let reviewed = IntMat::zero(&ctx, 2, 0).concat_rows(IntMat::zero(&ctx, 3, 0));
            assert_eq!((reviewed.rows(), reviewed.columns()), (5, 0));
            assert_eq!(reviewed.0.values.len(), 0);

            for columns in [0_usize, 2] {
                for top_rows in 0_usize..=3 {
                    for bottom_rows in 0_usize..=3 {
                        let result = IntMat::zero(&ctx, top_rows, columns)
                            .concat_rows(IntMat::zero(&ctx, bottom_rows, columns));
                        assert_eq!(
                            (result.rows(), result.columns()),
                            (top_rows + bottom_rows, columns)
                        );
                    }
                }
            }

            let ordinary = ctx
                .int_mat(vec![vec![1, 2], vec![3, 4]])
                .concat_rows(ctx.int_mat(vec![vec![5, 6]]));
            assert_eq!((ordinary.rows(), ordinary.columns()), (3, 2));
            assert_eq!(values(&ordinary.0.values), [1, 2, 3, 4, 5, 6]);

            let unique = IntMat::zero(&ctx, 2, 0);
            let unique_core = Rc::as_ptr(&unique.0);
            let bottom = IntMat::zero(&ctx, 3, 0);
            reset_outer_allocations();
            let unique = unique.concat_rows(bottom);
            assert_eq!(Rc::as_ptr(&unique.0), unique_core);
            assert_eq!(outer_allocations(), 0);
            assert_eq!(unique.rows(), 5);

            let shared = IntMat::zero(&ctx, 2, 0);
            let shared_core = Rc::as_ptr(&shared.0);
            let retained = shared.clone();
            let bottom = IntMat::zero(&ctx, 3, 0);
            reset_outer_allocations();
            let shared = shared.concat_rows(bottom);
            assert_ne!(Rc::as_ptr(&shared.0), shared_core);
            assert_eq!(Rc::as_ptr(&retained.0), shared_core);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(shared.rows(), 5);
            assert_eq!(retained.rows(), 2);

            let top = IntMat::zero(&ctx, 2, 0);
            let bottom = IntMat::zero(&ctx, 3, 1);
            let retained_top = top.clone();
            let retained_bottom = bottom.clone();
            assert_panics(|| top.concat_rows(bottom));
            assert_eq!((retained_top.rows(), retained_top.columns()), (2, 0));
            assert_eq!((retained_bottom.rows(), retained_bottom.columns()), (3, 1));
        });
    }

    #[test]
    fn affine_matrix_transforms_use_distinct_c_layouts() {
        crate::Context::with(|ctx| {
            let left = ctx.int_mat(vec![vec![2, 0], vec![3, 4]]);
            let right = ctx.int_mat(vec![vec![3, 0, 0], vec![5, 6, 7]]);
            let direct = left.clone().affine_direct_sum(right.clone());
            assert_eq!(direct.rows(), 2);
            assert_eq!(direct.columns(), 4);
            assert_eq!(values(&direct.0.values), [6, 0, 0, 0, 19, 12, 12, 14]);
            let diagonal = left.block_diagonal(right);
            assert_eq!((diagonal.rows(), diagonal.columns()), (4, 5));

            let linear = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            let affine = linear.clone().linear_to_affine();
            assert_eq!((affine.rows(), affine.columns()), (3, 4));
            assert_eq!(
                values(&affine.0.values),
                [1, 0, 0, 0, 0, 1, 2, 3, 0, 4, 5, 6]
            );
            assert!(affine.affine_to_linear().is_equal(&linear));

            let no_rows = IntMat::zero(&ctx, 0, 3).linear_to_affine();
            assert_eq!((no_rows.rows(), no_rows.columns()), (1, 4));
            assert_eq!(values(&no_rows.0.values), [1, 0, 0, 0]);
            let no_columns = IntMat::zero(&ctx, 2, 0).linear_to_affine();
            assert_eq!((no_columns.rows(), no_columns.columns()), (3, 1));
            assert_eq!(values(&no_columns.0.values), [1, 0, 0]);

            let negative = ctx
                .int_mat(vec![vec![-2, 0], vec![3, -4]])
                .affine_direct_sum(ctx.int_mat(vec![vec![3, 0], vec![-5, 7]]));
            assert_eq!(values(&negative.0.values), [6, 0, 0, -19, 12, 14]);

            let scale = ctx.val(200).pow2();
            let twice_scale = scale.clone() + scale.clone();
            let left = IntMat::zero(&ctx, 2, 2)
                .set(0, 0, scale.clone())
                .set(1, 0, scale.clone())
                .set(1, 1, -scale.clone());
            let right = IntMat::zero(&ctx, 2, 2)
                .set(0, 0, twice_scale.clone())
                .set(1, 0, scale.clone())
                .set(1, 1, scale.clone() + scale.clone() + scale.clone());
            let arbitrary = left.affine_direct_sum(right);
            assert_eq!(arbitrary.get(0, 0), twice_scale.clone());
            assert_eq!(
                arbitrary.get(1, 0),
                scale.clone() + scale.clone() + scale.clone()
            );
            assert_eq!(arbitrary.get(1, 1), -twice_scale.clone());
            assert_eq!(
                arbitrary.get(1, 2),
                scale.clone() + scale.clone() + scale.clone()
            );
            let arbitrary_linear = IntMat::zero(&ctx, 1, 2)
                .set(0, 0, -scale.clone())
                .set(0, 1, twice_scale)
                .linear_to_affine();
            assert_eq!(arbitrary_linear.get(1, 1), -scale);

            let left = ctx.int_mat(vec![vec![2, 0], vec![3, 4]]);
            let right = ctx.int_mat(vec![vec![3, 0], vec![5, 6]]);
            let retained_left = left.clone();
            let retained_right = right.clone();
            let _ = left.affine_direct_sum(right);
            assert_eq!(values(&retained_left.0.values), [2, 0, 3, 4]);
            assert_eq!(values(&retained_right.0.values), [3, 0, 5, 6]);

            let linear = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            let retained_linear = linear.clone();
            let _ = linear.linear_to_affine();
            assert_eq!(values(&retained_linear.0.values), [1, 2, 3, 4, 5, 6]);

            let invalid = ctx.int_mat(vec![vec![2, 1], vec![3, 4]]);
            let retained_invalid = invalid.clone();
            assert_panics(|| {
                let _ = invalid.affine_direct_sum(ctx.int_mat(vec![vec![3, 0], vec![5, 6]]));
            });
            assert_eq!(values(&retained_invalid.0.values), [2, 1, 3, 4]);
            assert_panics(|| {
                let _ = IntMat::zero(&ctx, 0, 1).affine_direct_sum(IntMat::zero(&ctx, 0, 1));
            });
            assert_panics(|| {
                let _ = ctx
                    .int_mat(vec![vec![2, 0], vec![3, 4]])
                    .affine_direct_sum(ctx.int_mat(vec![vec![3, 0], vec![5, 6], vec![7, 8]]));
            });
        });
    }

    #[test]
    fn matrix_normalization_uses_row_or_global_gcd_without_sign_changes() {
        use crate::cow::{outer_allocations, reset_outer_allocations};

        crate::Context::with(|ctx| {
            let reviewed = ctx.int_mat(vec![vec![-2, -4], vec![3, 6]]);
            assert_eq!(
                values(&reviewed.clone().normalize_row(0).0.values),
                [-1, -2, 3, 6]
            );
            assert_eq!(
                values(&reviewed.clone().normalize_row(1).0.values),
                [-2, -4, 1, 2]
            );
            assert_eq!(
                values(&reviewed.clone().normalize().0.values),
                [-2, -4, 3, 6]
            );

            let global = ctx.int_mat(vec![vec![-4, -8, 0], vec![12, 0, 20]]);
            assert_eq!(values(&global.normalize().0.values), [-1, -2, 0, 3, 0, 5]);
            let zero_row = ctx.int_mat(vec![vec![0, 0], vec![6, -9]]);
            assert_eq!(
                values(&zero_row.clone().normalize_row(0).0.values),
                [0, 0, 6, -9]
            );
            assert_eq!(values(&zero_row.normalize_row(1).0.values), [0, 0, 2, -3]);
            assert_eq!(IntMat::zero(&ctx, 0, 3).normalize().rows(), 0);
            assert_eq!(IntMat::zero(&ctx, 2, 0).normalize().columns(), 0);

            let scale = ctx.val(200).pow2();
            let arbitrary = IntMat::zero(&ctx, 2, 2)
                .set(0, 0, -scale.clone())
                .set(0, 1, -(scale.clone() + scale.clone()))
                .set(1, 0, scale.clone() + scale.clone() + scale.clone())
                .set(1, 1, 0);
            assert_eq!(values(&arbitrary.normalize().0.values), [-1, -2, 3, 0]);

            let unique_row = ctx.int_mat(vec![vec![2, 4]]);
            let unique_row_core = Rc::as_ptr(&unique_row.0);
            reset_outer_allocations();
            let unique_row = unique_row.normalize_row(0);
            assert_eq!(Rc::as_ptr(&unique_row.0), unique_row_core);
            assert_eq!(outer_allocations(), 0);

            let shared_row = ctx.int_mat(vec![vec![2, 4]]);
            let shared_row_core = Rc::as_ptr(&shared_row.0);
            let retained_row = shared_row.clone();
            reset_outer_allocations();
            let shared_row = shared_row.normalize_row(0);
            assert_ne!(Rc::as_ptr(&shared_row.0), shared_row_core);
            assert_eq!(Rc::as_ptr(&retained_row.0), shared_row_core);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(values(&retained_row.0.values), [2, 4]);

            let shared_global = ctx.int_mat(vec![vec![2, 4], vec![6, 8]]);
            let shared_global_core = Rc::as_ptr(&shared_global.0);
            let retained_global = shared_global.clone();
            reset_outer_allocations();
            let shared_global = shared_global.normalize();
            assert_ne!(Rc::as_ptr(&shared_global.0), shared_global_core);
            assert_eq!(Rc::as_ptr(&retained_global.0), shared_global_core);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(values(&shared_global.0.values), [1, 2, 3, 4]);
            assert_eq!(values(&retained_global.0.values), [2, 4, 6, 8]);

            let primitive = reviewed.clone();
            let primitive_core = Rc::as_ptr(&primitive.0);
            let retained_primitive = primitive.clone();
            reset_outer_allocations();
            let primitive = primitive.normalize();
            assert_eq!(Rc::as_ptr(&primitive.0), primitive_core);
            assert_eq!(Rc::as_ptr(&retained_primitive.0), primitive_core);
            assert_eq!(outer_allocations(), 0);

            let all_zero = IntMat::zero(&ctx, 2, 2);
            let retained_zero = all_zero.clone();
            assert_panics(|| all_zero.normalize());
            assert_eq!(values(&retained_zero.0.values), [0, 0, 0, 0]);
        });
    }

    #[test]
    fn rational_vector_ceiling_uses_first_element_as_denominator() {
        use crate::cow::{outer_allocations, reset_outer_allocations};

        crate::Context::with(|ctx| {
            assert_eq!(values(&ctx.int_vec([2, 3, -3]).ceil().0.values), [1, 2, -1]);
            assert_eq!(
                values(&ctx.int_vec([3, 6, 0, -7]).ceil().0.values),
                [1, 2, 0, -2]
            );
            assert_eq!(
                values(&ctx.int_vec([-2, 3, -3, 4]).ceil().0.values),
                [1, -1, 2, -2]
            );
            assert_eq!(values(&ctx.int_vec([0]).ceil().0.values), [1]);
            assert_eq!(values(&ctx.int_vec([-7]).ceil().0.values), [1]);

            let denominator = ctx.val(200).pow2();
            let numerator = denominator.clone() + ctx.val(1);
            let huge = IntVec::zero(&ctx, 4)
                .set(0, denominator)
                .set(1, numerator.clone())
                .set(2, -numerator)
                .ceil();
            assert_eq!(values(&huge.0.values), [1, 2, -1, 0]);

            let unique = ctx.int_vec([2, 3, -3]);
            let unique_core = Rc::as_ptr(&unique.0);
            reset_outer_allocations();
            let unique = unique.ceil();
            assert_eq!(Rc::as_ptr(&unique.0), unique_core);
            assert_eq!(outer_allocations(), 0);

            let shared = ctx.int_vec([2, 3, -3]);
            let shared_core = Rc::as_ptr(&shared.0);
            let retained = shared.clone();
            reset_outer_allocations();
            let shared = shared.ceil();
            assert_ne!(Rc::as_ptr(&shared.0), shared_core);
            assert_eq!(Rc::as_ptr(&retained.0), shared_core);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(values(&shared.0.values), [1, 2, -1]);
            assert_eq!(values(&retained.0.values), [2, 3, -3]);

            assert_panics(|| IntVec::zero(&ctx, 0).ceil());
            let invalid = ctx.int_vec([0, 1]);
            let retained = invalid.clone();
            assert_panics(|| invalid.ceil());
            assert_eq!(values(&retained.0.values), [0, 1]);
        });
    }

    #[test]
    fn row_vector_matrix_product_matches_rectangular_contract() {
        crate::Context::with(|ctx| {
            let product = ctx
                .int_vec([1, 2])
                .mul_matrix(ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]));
            assert_eq!(values(&product.0.values), [9, 12, 15]);

            let negative = ctx
                .int_vec([-2, 3])
                .mul_matrix(ctx.int_mat(vec![vec![4, -5], vec![-6, 7]]));
            assert_eq!(values(&negative.0.values), [-26, 31]);

            let zero_rows = IntVec::zero(&ctx, 0).mul_matrix(IntMat::zero(&ctx, 0, 3));
            assert_eq!(values(&zero_rows.0.values), [0, 0, 0]);
            let zero_columns = ctx.int_vec([1, 2]).mul_matrix(IntMat::zero(&ctx, 2, 0));
            assert!(zero_columns.is_empty());

            let huge = ctx.val(200).pow2();
            let huge_product = IntVec::zero(&ctx, 1)
                .set(0, huge.clone())
                .mul_matrix(IntMat::zero(&ctx, 1, 1).set(0, 0, huge));
            assert_eq!(huge_product.get(0), ctx.val(400).pow2());

            let vector = ctx.int_vec([1, 2]);
            let matrix = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            let retained_vector = vector.clone();
            let retained_matrix = matrix.clone();
            let shared_product = vector.mul_matrix(matrix);
            assert_eq!(values(&shared_product.0.values), [9, 12, 15]);
            assert!(retained_vector.is_equal(&ctx.int_vec([1, 2])));
            assert!(retained_matrix.is_equal(&ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]])));

            let invalid_vector = ctx.int_vec([1, 2, 3]);
            let invalid_matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
            let retained_vector = invalid_vector.clone();
            let retained_matrix = invalid_matrix.clone();
            assert_panics(|| {
                let _ = invalid_vector.mul_matrix(invalid_matrix);
            });
            assert!(retained_vector.is_equal(&ctx.int_vec([1, 2, 3])));
            assert!(retained_matrix.is_equal(&ctx.int_mat(vec![vec![1, 2], vec![3, 4]])));
        });
    }

    #[test]
    fn int_vec_mat_basic_surface_and_identities() {
        use crate::Context;
        Context::with(|ctx| {
            let vector = ctx.int_vec([3, -6, 9]).normalize();
            assert_eq!(vector.get(0).to_i64(), Some(1));
            assert_eq!(vector.get(1).to_i64(), Some(-2));
            assert_eq!(vector.get(2).to_i64(), Some(3));
            let v2 = ctx.int_vec([1, 2]).concat(ctx.int_vec([3]));
            assert_eq!(v2.len(), 3);
            assert_eq!(
                (ctx.int_vec([1, 2]) + ctx.int_vec([3, 4])).get(1).to_i64(),
                Some(6)
            );
            assert_eq!((-ctx.int_vec([1, -2])).get(1).to_i64(), Some(2));

            let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
            let id = IntMat::identity(&ctx, 2);
            let product = matrix.clone().product(id);
            assert!(product.is_equal(&matrix));
            let transpose = matrix.clone().transpose();
            assert_eq!(transpose.get(0, 1).to_i64(), Some(3));
            let mv = matrix.clone().mul_vector(ctx.int_vec([1, 1]));
            assert_eq!(mv.get(0).to_i64(), Some(3));
            assert_eq!(mv.get(1).to_i64(), Some(7));
            let (hermite, transform, _q) = matrix.clone().left_hermite(false);
            let reconstructed = matrix.product(transform);
            assert!(reconstructed.is_equal(&hermite), "M*U should equal H");
        });
    }

    #[test]
    fn matrix_rank_inverse_basis_and_hermite_contracts() {
        use crate::{Context, MatrixError};
        Context::with(|ctx| {
            let id = IntMat::identity(&ctx, 3);
            assert_eq!(id.rank(), 3);
            let inv = id.clone().right_inverse().expect("id inverse");
            assert!(inv.is_equal(&id));
            let m = ctx.int_mat(vec![vec![2, 0], vec![0, 0]]);
            assert_eq!(m.rank(), 1);
            let empty_inverse = IntMat::zero(&ctx, 0, 3)
                .right_inverse()
                .expect("zero-row right inverse");
            assert!(empty_inverse.is_equal(&IntMat::identity(&ctx, 3)));
            let basis = ctx
                .int_mat(vec![vec![1, 2, 3], vec![2, 4, 6], vec![1, 0, 0]])
                .row_basis();
            assert_eq!(basis.rank(), basis.rows());
            assert!(basis.rows() <= 2);
            let singular = ctx.int_mat(vec![vec![1, 2], vec![2, 4]]);
            assert!(matches!(
                singular.clone().right_inverse(),
                Err(MatrixError::RankDeficient)
            ));
            assert!(matches!(
                singular.clone().solve_matrix(IntMat::identity(&ctx, 2)),
                Err(MatrixError::Singular)
            ));
            assert!(matches!(
                singular.solve_vector(ctx.int_vec([1, 2])),
                Err(MatrixError::Singular)
            ));
            let m = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
            let (h, u, _q) = m.clone().left_hermite(false);
            assert!(m.product(u).is_equal(&h));
            let m2 = ctx.int_mat(vec![vec![1, 2, 3], vec![2, 4, 6]]);
            let ker = m2.clone().right_kernel();
            assert_eq!(ker.rows(), 3);
            assert_eq!(ker.cols(), 2);
            let prod = m2.product(ker);
            for r in 0..prod.rows() {
                for c in 0..prod.cols() {
                    assert!(
                        prod.get(r, c).is_zero(),
                        "kernel column must lie in nullspace"
                    );
                }
            }
            // HNF Q identity: M = H*Q
            let m = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
            let (h, u, q) = m.clone().left_hermite(false);
            assert!(m.clone().product(u).is_equal(&h), "M*U=H");
            assert!(h.product(q).is_equal(&m), "H*Q=M");
            // rectangular right inverse: [I 0] scaled
            let wide = ctx.int_mat(vec![vec![1, 0, 2], vec![0, 1, 3]]);
            let rinv = wide.clone().right_inverse().expect("full row rank");
            assert_eq!(rinv.rows(), 3);
            assert_eq!(rinv.cols(), 3);
            let prod = wide.product(rinv);
            assert_eq!((prod.rows(), prod.columns()), (2, 3));
            // diagonal nonzero, off-diagonal zero
            assert!(!prod.get(0, 0).is_zero());

            assert!(!prod.get(1, 1).is_zero());
            assert!(prod.get(0, 1).is_zero());
            assert!(prod.get(1, 0).is_zero());
            assert_eq!(prod.get(0, 0), prod.get(1, 1));
            assert!(prod.get(0, 2).is_zero());
            assert!(prod.get(1, 2).is_zero());
        });
    }
    #[test]
    fn zero_extent_matrix_shape_arithmetic_rejects_overflow() {
        crate::Context::with(|ctx| {
            let max_rows = IntMat::zero(&ctx, usize::MAX, 0);
            assert_panics(|| max_rows.clone().append_zero_rows(1));
            assert_panics(|| max_rows.clone().insert_zero_rows(0, 1));
            assert_panics(|| max_rows.clone().block_diagonal(IntMat::zero(&ctx, 1, 0)));
            assert_panics(|| max_rows.clone().product(IntMat::zero(&ctx, 0, 2)));

            let max_columns = IntMat::zero(&ctx, 0, usize::MAX);
            assert_panics(|| max_columns.clone().append_zero_cols(1));
            assert_panics(|| max_columns.clone().insert_zero_cols(0, 1));
            assert_panics(|| max_columns.block_diagonal(IntMat::zero(&ctx, 0, 1)));

            assert_eq!(max_rows.rows(), usize::MAX);
            assert_eq!(max_rows.columns(), 0);
        });
    }
}
