use crate::{Context, IntoVal, MatrixError, Val};
use core::cmp::Ordering;
use core::fmt;
use rug::Integer;
use rug::ops::{DivRoundingAssign, NegAssign};
use std::ops::{Add, Neg, Range};
use std::rc::Rc;

#[derive(Eq, PartialEq)]
pub(crate) struct Int(pub(crate) Integer);

#[cfg(test)]
std::thread_local! {
    static INT_CLONES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl Clone for Int {
    fn clone(&self) -> Self {
        #[cfg(test)]
        INT_CLONES.with(|count| count.set(count.get() + 1));
        Self(self.0.clone())
    }
}

#[cfg(test)]
pub(crate) fn reset_int_clones() {
    INT_CLONES.with(|count| count.set(0));
}

#[cfg(test)]
pub(crate) fn int_clones() -> usize {
    INT_CLONES.with(std::cell::Cell::get)
}

impl Int {
    pub(crate) fn zero() -> Self {
        Self(Integer::new())
    }

    pub(crate) fn one() -> Self {
        Self(Integer::from(1))
    }

    pub(crate) fn from_i64(value: i64) -> Self {
        Self(Integer::from(value))
    }

    pub(crate) fn from_integer(value: Integer) -> Self {
        Self(value)
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.0 == 0
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

#[derive(Clone)]
struct IntVecInner<'id> {
    ctx: Context<'id>,
    values: Vec<Int>,
}

/// An opaque dense arbitrary-precision integer vector.
#[derive(Clone)]
pub struct IntVec<'id>(Rc<IntVecInner<'id>>);

impl<'id> Context<'id> {
    #[must_use]
    pub fn int_vec(&self, values: impl IntoIterator<Item = i64>) -> IntVec<'id> {
        self.checkpoint();
        IntVec(crate::cow::new(IntVecInner {
            ctx: self.clone(),
            values: values.into_iter().map(Int::from_i64).collect(),
        }))
    }
}

impl<'id> IntVec<'id> {
    /// Construct a zero-filled vector.
    #[must_use]
    pub fn zero(ctx: &Context<'id>, len: usize) -> Self {
        ctx.checkpoint();
        Self(crate::cow::new(IntVecInner {
            ctx: ctx.clone(),
            values: vec![Int::zero(); len],
        }))
    }

    pub(crate) fn from_ints(ctx: &Context<'id>, values: Vec<Int>) -> Self {
        Self(crate::cow::new(IntVecInner {
            ctx: ctx.clone(),
            values,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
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
    fn get(&self, position: usize) -> Val<'id> {
        let value = self
            .0
            .values
            .get(position)
            .expect("vector position out of bounds");
        Val::from_integer(self.ctx(), value.0.clone())
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the vector.
    fn set(mut self, position: usize, value: impl IntoVal<'id>) -> Self {
        assert!(position < self.len(), "vector position out of bounds");
        let integer = value.into_val(self.ctx()).into_storage_integer();
        crate::cow::make_mut(&mut self.0).values[position] = Int::from_integer(integer);
        self
    }

    #[must_use]
    pub fn element(&self, position: usize) -> Val<'id> {
        self.get(position)
    }

    #[must_use]
    #[track_caller]
    pub fn set_element(self, position: usize, value: impl IntoVal<'id>) -> Self {
        self.set(position, value)
    }

    #[must_use]
    pub fn is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0) || self.0.values == other.0.values
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.0.values.iter().all(Int::is_zero)
    }

    #[must_use]
    #[track_caller]
    pub fn cmp_element(&self, other: &Self, pos: usize) -> Ordering {
        assert!(
            pos < self.len() && pos < other.len(),
            "vector position out of bounds"
        );
        self.0.values[pos].0.cmp(&other.0.values[pos].0)
    }

    #[must_use]
    pub fn clear(mut self) -> Self {
        self.ctx().checkpoint();
        for value in &mut crate::cow::make_mut(&mut self.0).values {
            *value = Int::zero();
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn fill(mut self, value: impl IntoVal<'id>) -> Self {
        self.ctx().checkpoint();
        let value = value.into_val(self.ctx());
        assert!(value.is_integer(), "vector fill requires an integer");
        let integer = value.into_integer();
        for slot in &mut crate::cow::make_mut(&mut self.0).values {
            *slot = Int::from_integer(integer.clone());
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn scale(mut self, value: impl IntoVal<'id>) -> Self {
        let factor = value.into_val(self.ctx()).into_storage_integer();
        if factor == 1 {
            return self;
        }
        self.ctx().checkpoint();
        for element in &mut crate::cow::make_mut(&mut self.0).values {
            element.0 *= &factor;
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn scale_down(mut self, value: impl IntoVal<'id>) -> Self {
        let divisor = value.into_val(self.ctx()).into_storage_integer();
        assert_ne!(divisor, 0, "vector scale-down divisor must be nonzero");
        assert!(
            self.0
                .values
                .iter()
                .all(|element| element.0.is_divisible(&divisor)),
            "vector scale-down must divide every element exactly"
        );
        if divisor == 1 {
            return self;
        }
        self.ctx().checkpoint();
        for element in &mut crate::cow::make_mut(&mut self.0).values {
            element.0 /= &divisor;
        }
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
        self.ctx().checkpoint();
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
        if other.is_empty() {
            return self;
        }
        if self.is_empty() {
            return other;
        }
        self.ctx().checkpoint();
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
        self.ctx().checkpoint();
        let extra = len - self.len();
        crate::cow::make_mut(&mut self.0)
            .values
            .extend(std::iter::repeat_with(Int::zero).take(extra));
        self
    }

    #[must_use]
    pub fn linear_to_affine(mut self) -> Self {
        self.len()
            .checked_add(1)
            .expect("affine vector length overflow");
        self.ctx().checkpoint();
        crate::cow::make_mut(&mut self.0)
            .values
            .insert(0, Int::zero());
        self
    }

    #[must_use]
    pub fn sort(mut self) -> Self {
        self.ctx().checkpoint();
        crate::cow::make_mut(&mut self.0)
            .values
            .sort_unstable_by(|a, b| a.0.cmp(&b.0));
        self
    }

    #[must_use]
    pub fn normalize(mut self) -> Self {
        self.ctx().checkpoint();
        let values = &mut crate::cow::make_mut(&mut self.0).values;
        let mut g = Integer::from(0);
        for value in values.iter() {
            g.gcd_mut(&value.0);
            if g == 1 {
                break;
            }
        }
        if g > 1 {
            for value in values.iter_mut() {
                value.0 /= &g;
            }
        }
        self
    }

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
        self.ctx().checkpoint();
        let values = &mut crate::cow::make_mut(&mut self.0).values;
        let denominator = core::mem::replace(&mut values[0].0, Integer::from(1));
        for value in &mut values[1..] {
            value.0.div_ceil_assign(&denominator);
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn mul_matrix(self, matrix: IntMat<'id>) -> Self {
        assert_eq!(self.len(), matrix.rows(), "vector-matrix shape mismatch");
        self.ctx().checkpoint();
        let rows = matrix.rows();
        let columns = matrix.columns();
        let ctx = self.ctx().clone();
        let vector = self.into_values();
        let values = match Rc::try_unwrap(matrix.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let mut product = vec![Int::zero(); columns];
        for row in 0..rows {
            if vector[row].is_zero() {
                continue;
            }
            for column in 0..columns {
                let coefficient = &values[row * columns + column];
                if coefficient.is_zero() {
                    continue;
                }
                ctx.checkpoint();
                product[column].0 += Integer::from(&vector[row].0 * &coefficient.0);
            }
        }
        Self::from_ints(&ctx, product)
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
        self.ctx().checkpoint();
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

    pub(crate) fn into_values(self) -> Vec<Int> {
        Rc::try_unwrap(self.0).map_or_else(|shared| shared.values.clone(), |inner| inner.values)
    }
}

impl fmt::Debug for IntVec<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(&self.0.values).finish()
    }
}

impl<'id> Add for IntVec<'id> {
    type Output = Self;

    #[track_caller]
    fn add(mut self, other: Self) -> Self::Output {
        assert_eq!(self.len(), other.len(), "vector length mismatch");
        self.ctx().checkpoint();
        let right = other.into_values();
        let left = &mut crate::cow::make_mut(&mut self.0).values;
        for (dst, src) in left.iter_mut().zip(right) {
            dst.0 += src.0;
        }
        self
    }
}

impl<'id> Neg for IntVec<'id> {
    type Output = Self;

    fn neg(mut self) -> Self::Output {
        self.ctx().checkpoint();
        for value in &mut crate::cow::make_mut(&mut self.0).values {
            value.0.neg_assign();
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
struct IntMatInner<'id> {
    ctx: Context<'id>,
    rows: usize,
    columns: usize,
    values: Vec<Int>,
}

/// An opaque row-major arbitrary-precision integer matrix.
#[derive(Clone)]
pub struct IntMat<'id>(Rc<IntMatInner<'id>>);

impl<'id> Context<'id> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the rows have different widths.
    pub fn int_mat(&self, rows: Vec<Vec<i64>>) -> IntMat<'id> {
        let columns = rows.first().map_or(0, Vec::len);
        assert!(
            rows.iter().all(|row| row.len() == columns),
            "matrix rows have different widths"
        );
        self.checkpoint();
        let row_count = rows.len();
        IntMat(crate::cow::new(IntMatInner {
            ctx: self.clone(),
            rows: row_count,
            columns,
            values: rows.into_iter().flatten().map(Int::from_i64).collect(),
        }))
    }
}

impl<'id> IntMat<'id> {
    /// Construct a zero-filled matrix.
    ///
    /// # Panics
    ///
    /// Panics if `rows * columns` exceeds [`usize::MAX`].
    #[must_use]
    #[track_caller]
    pub fn zero(ctx: &Context<'id>, rows: usize, columns: usize) -> Self {
        let len = rows.checked_mul(columns).expect("matrix size overflow");
        ctx.checkpoint();
        Self(crate::cow::new(IntMatInner {
            ctx: ctx.clone(),
            rows,
            columns,
            values: vec![Int::zero(); len],
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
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
    fn get(&self, row: usize, column: usize) -> Val<'id> {
        let index = self.index(row, column);
        Val::from_integer(self.ctx(), self.0.values[index].0.clone())
    }

    #[must_use]
    #[track_caller]
    fn set(mut self, row: usize, column: usize, value: impl IntoVal<'id>) -> Self {
        let index = self.index(row, column);
        let integer = value.into_val(self.ctx()).into_storage_integer();
        crate::cow::make_mut(&mut self.0).values[index] = Int::from_integer(integer);
        self
    }

    #[must_use]
    pub fn element(&self, row: usize, column: usize) -> Val<'id> {
        self.get(row, column)
    }

    #[must_use]
    #[track_caller]
    pub fn set_element(self, row: usize, column: usize, value: impl IntoVal<'id>) -> Self {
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
    pub fn identity(ctx: &Context<'id>, size: usize) -> Self {
        let mut mat = IntMat::zero(&ctx, size, size);
        for i in 0..size {
            mat = mat.set(i, i, 1_i64);
        }
        mat
    }

    #[must_use]
    pub fn from_row(row: IntVec<'id>) -> Self {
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
        self.ctx().checkpoint();
        let inner = crate::cow::make_mut(&mut self.0);
        inner.rows = rows;
        inner
            .values
            .extend(std::iter::repeat_with(Int::zero).take(added));
        self
    }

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
        self.ctx().checkpoint();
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
        self.ctx().checkpoint();
        let inner = crate::cow::make_mut(&mut self.0);
        let idx = pos * cols;
        inner
            .values
            .splice(idx..idx, std::iter::repeat_with(Int::zero).take(added));
        inner.rows = rows;
        self
    }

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
        self.ctx().checkpoint();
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
        self.ctx().checkpoint();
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
        self.ctx().checkpoint();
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

    #[must_use]
    #[track_caller]
    pub fn concat_rows(mut self, bottom: Self) -> Self {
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
        self.ctx().checkpoint();
        let mut values = match Rc::try_unwrap(bottom.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let inner = crate::cow::make_mut(&mut self.0);
        inner.rows = total_rows;
        inner.values.append(&mut values);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn append_row(self, bottom: IntVec<'id>) -> Self {
        assert_eq!(self.columns(), bottom.len(), "row width mismatch");
        self.concat_rows(Self::from_row(bottom))
    }

    #[must_use]
    #[track_caller]
    pub fn swap_rows(mut self, a: usize, b: usize) -> Self {
        assert!(a < self.rows() && b < self.rows(), "row out of bounds");
        if a == b {
            return self;
        }
        self.ctx().checkpoint();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        for c in 0..cols {
            inner.values.swap(a * cols + c, b * cols + c);
        }
        self
    }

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
        self.ctx().checkpoint();
        for value in
            &mut crate::cow::make_mut(&mut self.0).values[row * columns..(row + 1) * columns]
        {
            value.0.neg_assign();
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn swap_cols(mut self, a: usize, b: usize) -> Self {
        assert!(
            a < self.columns() && b < self.columns(),
            "column out of bounds"
        );
        if a == b {
            return self;
        }
        self.ctx().checkpoint();
        let rows = self.rows();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        for r in 0..rows {
            inner.values.swap(r * cols + a, r * cols + b);
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn move_cols(mut self, dst: usize, src: impl std::ops::RangeBounds<usize>) -> Self {
        let (start, end) = resolve_range(src, self.columns());
        let count = end - start;
        let destination_end = dst
            .checked_add(count)
            .expect("matrix destination range overflow");
        assert!(
            destination_end <= self.columns(),
            "matrix destination range out of bounds"
        );
        if count == 0 || dst == start {
            return self;
        }
        self.ctx().checkpoint();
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
        self.ctx().checkpoint();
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

    #[must_use]
    pub fn normalize_row(mut self, row: usize) -> Self {
        assert!(row < self.rows(), "row out of bounds");
        self.ctx().checkpoint();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        let start = row * cols;
        let mut g = Integer::from(0);
        for c in 0..cols {
            g.gcd_mut(&inner.values[start + c].0);
            if g == 1 {
                break;
            }
        }
        if g > 1 {
            for c in 0..cols {
                inner.values[start + c].0 /= &g;
            }
        }
        self
    }

    #[must_use]
    pub fn normalize(mut self) -> Self {
        self.ctx().checkpoint();
        let mut gcd = Integer::from(0);
        for value in &self.0.values {
            gcd.gcd_mut(&value.0);
            if gcd == 1 {
                return self;
            }
        }
        assert!(
            gcd != 0 || self.0.values.is_empty(),
            "cannot normalize an all-zero nonempty matrix"
        );
        let values = &mut crate::cow::make_mut(&mut self.0).values;
        if gcd > 1 {
            for value in values {
                value.0 /= &gcd;
            }
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn product(self, other: Self) -> Self {
        assert_eq!(
            self.columns(),
            other.rows(),
            "matrix product shape mismatch"
        );
        self.ctx().checkpoint();
        let m = self.rows();
        let n = self.columns();
        let p = other.columns();
        let ctx = self.ctx().clone();
        let left = match Rc::try_unwrap(self.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let right = match Rc::try_unwrap(other.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let mut values = vec![Int::zero(); m.checked_mul(p).expect("matrix product size overflow")];
        for i in 0..m {
            for k in 0..n {
                if left[i * n + k].is_zero() {
                    continue;
                }
                for j in 0..p {
                    ctx.checkpoint();
                    let mut term = left[i * n + k].0.clone();
                    term *= &right[k * p + j].0;
                    values[i * p + j].0 += term;
                }
            }
        }
        Self(crate::cow::new(IntMatInner {
            ctx,
            rows: m,
            columns: p,
            values,
        }))
    }

    #[must_use]
    #[track_caller]
    pub fn mul_vector(self, vector: IntVec<'id>) -> IntVec<'id> {
        assert_eq!(self.columns(), vector.len(), "matrix-vector shape mismatch");
        self.ctx().checkpoint();
        let rows = self.rows();
        let cols = self.columns();
        let ctx = self.ctx().clone();
        let mat = match Rc::try_unwrap(self.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let vec = vector.into_values();
        let mut out = Vec::with_capacity(rows);
        for r in 0..rows {
            let mut acc = Integer::from(0);
            for c in 0..cols {
                if !mat[r * cols + c].is_zero() && !vec[c].is_zero() {
                    ctx.checkpoint();
                    acc += Integer::from(&mat[r * cols + c].0 * &vec[c].0);
                }
            }
            out.push(Int::from_integer(acc));
        }
        IntVec::from_ints(&ctx, out)
    }

    #[must_use]
    #[track_caller]
    pub fn block_diagonal(self, other: Self) -> Self {
        let r1 = self.rows();
        let c1 = self.columns();
        let r2 = other.rows();
        let c2 = other.columns();
        let rows = r1.checked_add(r2).expect("matrix row count overflow");
        let columns = c1.checked_add(c2).expect("matrix column count overflow");
        let mut out = IntMat::zero(self.ctx(), rows, columns);
        for r in 0..r1 {
            for c in 0..c1 {
                out = out.set(r, c, self.get(r, c));
            }
        }
        for r in 0..r2 {
            for c in 0..c2 {
                out = out.set(r1 + r, c1 + c, other.get(r, c));
            }
        }
        out
    }

    #[must_use]
    #[track_caller]
    pub fn affine_direct_sum(self, other: Self) -> Self {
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
        self.ctx().checkpoint();
        let ctx = self.ctx().clone();
        let denominator = lcm_int(self.0.values[0].0.clone(), other.0.values[0].0.clone());
        let left_scale = Integer::from(&denominator / &self.0.values[0].0);
        let right_scale = Integer::from(&denominator / &other.0.values[0].0);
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
        values[0] = Int::from_integer(denominator);
        for row in 1..rows {
            let mut constant = Integer::from(&left_scale * &left[row * left_columns].0);
            constant += Integer::from(&right_scale * &right[row * right_columns].0);
            values[row * columns] = Int::from_integer(constant);
            for column in 1..left_columns {
                values[row * columns + column].0 =
                    Integer::from(&left_scale * &left[row * left_columns + column].0);
            }
            for column in 1..right_columns {
                values[row * columns + left_columns + column - 1].0 =
                    Integer::from(&right_scale * &right[row * right_columns + column].0);
            }
        }
        Self(crate::cow::new(IntMatInner {
            ctx,
            rows,
            columns,
            values,
        }))
    }

    #[must_use]
    pub fn linear_to_affine(self) -> Self {
        let rows = self.rows();
        let columns = self.columns();
        let affine_rows = rows.checked_add(1).expect("affine row count overflow");
        let affine_columns = columns
            .checked_add(1)
            .expect("affine column count overflow");
        self.ctx().checkpoint();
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

    #[must_use]
    #[track_caller]
    pub fn affine_to_linear(self) -> Self {
        assert!(
            self.rows() >= 1 && self.columns() >= 1,
            "affine_to_linear requires a homogeneous row and column"
        );
        assert!(
            self.0.values[0].0 == 1
                && (1..self.columns()).all(|column| self.0.values[column].is_zero()),
            "affine_to_linear requires a normalized homogeneous row"
        );
        let rows = self.rows();
        let columns = self.columns();
        let linear_rows = rows - 1;
        let linear_columns = columns - 1;
        self.ctx().checkpoint();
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
        let (h, _, _) = hermite_left(self.clone(), false, false, false);
        hermite_first_zero_col(&h, 0, h.rows())
    }

    #[must_use]
    pub fn has_linearly_independent_rows(&self, other: &Self) -> bool {
        assert_eq!(self.columns(), other.columns(), "column mismatch");
        let stacked = self.clone().concat_rows(other.clone());
        stacked.rank() == self.rank() + other.rank()
    }

    /// Left Hermite normal form: returns `(H, U, Q)` with `M * U = H` and `M = H * Q`.
    ///
    /// Port of `isl_mat_left_hermite`.
    #[must_use]
    pub fn left_hermite(self, neg: bool) -> (Self, Self, Self) {
        hermite_left(self, neg, true, true)
    }

    #[must_use]
    #[track_caller]
    pub fn right_inverse(self) -> Result<Self, MatrixError> {
        hermite_right_inverse(self)
    }

    fn square_right_inverse(self) -> Result<Self, MatrixError> {
        assert_eq!(
            self.rows(),
            self.columns(),
            "matrix inverse product requires a square left matrix"
        );
        self.right_inverse().map_err(|error| match error {
            MatrixError::RankDeficient => MatrixError::Singular,
            other => other,
        })
    }

    #[must_use]
    #[track_caller]
    pub fn solve_vector(self, vector: IntVec<'id>) -> Result<IntVec<'id>, MatrixError> {
        assert_eq!(self.rows(), vector.len(), "row mismatch");
        let right = Self::from_row(vector).transpose();
        let solved = self.solve_matrix(right)?;
        let mut out = IntVec::zero(solved.ctx(), solved.rows());
        for r in 0..solved.rows() {
            out = out.set(r, solved.get(r, 0));
        }
        Ok(out)
    }

    #[must_use]
    #[track_caller]
    pub fn solve_matrix(self, right: Self) -> Result<Self, MatrixError> {
        assert_eq!(self.rows(), right.rows(), "row mismatch");
        let inv = self.square_right_inverse()?;
        Ok(inv.product(right))
    }

    #[must_use]
    #[track_caller]
    pub fn unimodular_complete(self, rows: usize) -> Result<Self, MatrixError> {
        let n = self.columns();
        assert_eq!(self.rows(), n, "unimodular_complete requires square matrix");
        assert!(rows <= n, "row count exceeds matrix size");
        if rows == 0 {
            return Ok(Self::identity(self.ctx(), n));
        }
        let ctx = self.ctx().clone();
        let mut prefix = IntMat::zero(&ctx, rows, n);
        for r in 0..rows {
            for c in 0..n {
                prefix = prefix.set(r, c, self.get(r, c));
            }
        }
        if prefix.rank() < rows {
            return Err(MatrixError::RankDeficient);
        }
        let (h, _u, q) = prefix.left_hermite(false);
        for r in 0..rows {
            let d = h.get(r, r);
            if !d.is_one() {
                if d.is_zero() {
                    return Err(MatrixError::RankDeficient);
                }
                return Err(MatrixError::NonPrimitive);
            }
        }
        let mut out = self;
        for r in rows..n {
            for c in 0..n {
                out = out.set(r, c, q.get(r, c));
            }
        }
        Ok(out)
    }

    #[must_use]
    pub fn row_basis(self) -> Self {
        reverse_gauss(self)
    }

    #[must_use]
    pub fn row_basis_extension(self, basis: Self) -> Self {
        assert_eq!(
            self.columns(),
            basis.columns(),
            "row basis extension column mismatch"
        );
        let basis_rows = basis.rows();
        let combined = basis.concat_rows(self);
        let (hermite, _unimodular, mut inverse) = combined.left_hermite(false);
        let basis_rank = hermite_first_zero_col(&hermite, 0, basis_rows);
        let combined_rank = hermite_first_zero_col(&hermite, basis_rank, hermite.rows());
        let inverse_rows = inverse.rows();
        inverse = inverse.drop_rows(combined_rank..inverse_rows);
        inverse.drop_rows(0..basis_rank)
    }

    #[must_use]
    pub fn right_kernel(self) -> Self {
        let n = self.columns();
        let ctx = self.ctx().clone();
        if n == 0 {
            return IntMat::zero(&ctx, 0, 0);
        }
        let (h, u, _) = hermite_left(self, false, true, false);
        let rank = hermite_first_zero_col(&h, 0, h.rows());
        let k = n.saturating_sub(rank);
        if k == 0 {
            return IntMat::zero(&ctx, n, 0);
        }
        let mut ker = IntMat::zero(&ctx, n, k);
        for r in 0..n {
            for c in 0..k {
                ker = ker.set(r, c, u.get(r, rank + c));
            }
        }
        ker
    }

    #[track_caller]
    fn index(&self, row: usize, column: usize) -> usize {
        assert!(row < self.0.rows, "matrix row out of bounds");
        assert!(column < self.0.columns, "matrix column out of bounds");
        row * self.0.columns + column
    }
}

fn eliminate_integer_row(
    inner: &mut IntMatInner<'_>,
    destination: usize,
    source: usize,
    position: usize,
) {
    let columns = inner.columns;
    let source_coefficient = inner.values[source * columns + position].0.clone();
    let destination_coefficient = inner.values[destination * columns + position].0.clone();
    let gcd = Integer::from(source_coefficient.gcd_ref(&destination_coefficient));
    let destination_scale = (source_coefficient.clone() / &gcd).abs();
    let mut source_scale = destination_coefficient / &gcd;
    if source_coefficient > 0 {
        source_scale.neg_assign();
    }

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
    for column in 0..columns {
        let mut value = Integer::from(&destination_scale * &destination_row[column].0);
        value += Integer::from(&source_scale * &source_row[column].0);
        destination_row[column] = Int::from_integer(value);
    }
    let mut row_gcd = Integer::from(0);
    for value in destination_row.iter() {
        row_gcd.gcd_mut(&value.0);
        if row_gcd == 1 {
            break;
        }
    }
    if row_gcd > 1 {
        for value in destination_row {
            value.0 /= &row_gcd;
        }
    }
}

fn reverse_gauss<'id>(mut matrix: IntMat<'id>) -> IntMat<'id> {
    let rows = matrix.rows();
    let columns = matrix.columns();
    if rows == 0 {
        return matrix;
    }
    matrix.ctx().checkpoint();
    let mut remaining_rows = rows;
    let mut remaining_columns = columns;
    while remaining_rows > 0 {
        matrix.ctx().checkpoint();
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
            if let Some(pivot) = (0..=row).rev().find(|&candidate| {
                matrix.ctx().checkpoint();
                !matrix.0.values[candidate * columns + column].is_zero()
            }) {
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
        if matrix.0.values[row * columns + pivot_column].0 < 0 {
            let inner = crate::cow::make_mut(&mut matrix.0);
            for column in 0..columns {
                inner.values[row * columns + column].0.neg_assign();
            }
        }
        for destination in 0..rows {
            if destination == row || matrix.0.values[destination * columns + pivot_column].is_zero()
            {
                continue;
            }
            matrix.ctx().checkpoint();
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

fn hermite_first_zero_col(h: &IntMat<'_>, first_col: usize, n_row: usize) -> usize {
    let mut row = 0usize;
    for col in first_col..h.columns() {
        while row < n_row && h.get(row, col).is_zero() {
            row += 1;
        }
        if row == n_row {
            return col;
        }
    }
    h.columns()
}

fn floor_div_int(n: Integer, d: Integer) -> Integer {
    let (q, _) = n.div_rem_floor(d);
    q
}

fn ceil_div_int(n: Integer, d: Integer) -> Integer {
    let (q, _) = n.div_rem_ceil(d);
    q
}

fn lcm_int(a: Integer, b: Integer) -> Integer {
    if a == 0 {
        return b.abs();
    }
    if b == 0 {
        return a.abs();
    }
    let aa = a.abs();
    let bb = b.abs();
    let g = Integer::from(aa.gcd_ref(&bb));
    (aa / g) * bb
}

fn mat_swap_cols_from<'id>(mut mat: IntMat<'id>, row0: usize, i: usize, j: usize) -> IntMat<'id> {
    if i == j {
        return mat;
    }
    for r in row0..mat.rows() {
        let a = mat.get(r, i);
        let b = mat.get(r, j);
        mat = mat.set(r, i, b);
        mat = mat.set(r, j, a);
    }
    mat
}

fn mat_swap_cols_all<'id>(mat: IntMat<'id>, i: usize, j: usize) -> IntMat<'id> {
    mat_swap_cols_from(mat, 0, i, j)
}

fn mat_neg_col_from<'id>(mut mat: IntMat<'id>, row0: usize, col: usize) -> IntMat<'id> {
    for r in row0..mat.rows() {
        let v = mat.get(r, col);
        mat = mat.set(r, col, -v);
    }
    mat
}

fn mat_neg_row<'id>(mut mat: IntMat<'id>, row: usize) -> IntMat<'id> {
    for c in 0..mat.columns() {
        let v = mat.get(row, c);
        mat = mat.set(row, c, -v);
    }
    mat
}

fn mat_col_submul<'id>(
    mut mat: IntMat<'id>,
    row0: usize,
    j: usize,
    i: usize,
    m: &Integer,
) -> IntMat<'id> {
    let mv = Val::from_integer(mat.ctx(), m.clone());
    for r in row0..mat.rows() {
        let vi = mat.get(r, i);
        let vj = mat.get(r, j);
        mat = mat.set(r, j, vj - &mv * vi);
    }
    mat
}

fn mat_row_addmul<'id>(mut mat: IntMat<'id>, i: usize, j: usize, m: &Integer) -> IntMat<'id> {
    let mv = Val::from_integer(mat.ctx(), m.clone());
    for c in 0..mat.columns() {
        let vi = mat.get(i, c);
        let vj = mat.get(j, c);
        mat = mat.set(i, c, vi + &mv * vj);
    }
    mat
}

fn mat_col_combine<'id>(
    mut mat: IntMat<'id>,
    dst: usize,
    a: &Integer,
    src_i: usize,
    b: &Integer,
    src_j: usize,
) -> IntMat<'id> {
    let av = Val::from_integer(mat.ctx(), a.clone());
    let bv = Val::from_integer(mat.ctx(), b.clone());
    for r in 0..mat.rows() {
        let vi = mat.get(r, src_i);
        let vj = mat.get(r, src_j);
        mat = mat.set(r, dst, &av * vi + &bv * vj);
    }
    mat
}

fn mat_col_scale<'id>(mut mat: IntMat<'id>, col: usize, s: &Integer) -> IntMat<'id> {
    let sv = Val::from_integer(mat.ctx(), s.clone());
    for r in 0..mat.rows() {
        let v = mat.get(r, col);
        mat = mat.set(r, col, &sv * v);
    }
    mat
}

fn hermite_left<'id>(
    mut m: IntMat<'id>,
    neg: bool,
    want_u: bool,
    want_q: bool,
) -> (IntMat<'id>, IntMat<'id>, IntMat<'id>) {
    let n_row = m.rows();
    let n_col = m.columns();
    let ctx = m.ctx().clone();
    let mut u = if want_u {
        IntMat::identity(&ctx, n_col)
    } else {
        IntMat::zero(&ctx, 0, 0)
    };
    let mut q = if want_q {
        IntMat::identity(&ctx, n_col)
    } else {
        IntMat::zero(&ctx, 0, 0)
    };
    if n_col == 0 {
        return (m, u, q);
    }
    let mut col = 0usize;
    for row in 0..n_row {
        ctx.checkpoint();
        if col >= n_col {
            break;
        }
        let mut first = None;
        let mut best: Option<Integer> = None;
        for j in col..n_col {
            ctx.checkpoint();
            let v = m.get(row, j);
            if v.is_zero() {
                continue;
            }
            let a = v.clone().abs().into_integer();
            if best.as_ref().map(|b| a < *b).unwrap_or(true) {
                best = Some(a);
                first = Some(j);
            }
        }
        let Some(first) = first else {
            continue;
        };
        if first != col {
            m = mat_swap_cols_from(m, row, first, col);
            if want_u {
                u = mat_swap_cols_all(u, first, col);
            }
            if want_q {
                q = q.swap_rows(first, col);
            }
        }
        if m.get(row, col).is_negative() {
            m = mat_neg_col_from(m, row, col);
            if want_u {
                u = mat_neg_col_from(u, 0, col);
            }
            if want_q {
                q = mat_neg_row(q, col);
            }
        }
        let mut scan = col + 1;
        while scan < n_col {
            let off = (scan..n_col).find(|&j| {
                ctx.checkpoint();
                !m.get(row, j).is_zero()
            });
            let Some(j) = off else { break };
            let piv = m.get(row, col).into_integer();
            let val = m.get(row, j).into_integer();
            let c = floor_div_int(val, piv);
            if c != 0 {
                m = mat_col_submul(m, row, j, col, &c);
                if want_u {
                    u = mat_col_submul(u, 0, j, col, &c);
                }
                if want_q {
                    q = mat_row_addmul(q, col, j, &c);
                }
            }
            if !m.get(row, j).is_zero() {
                m = mat_swap_cols_from(m, row, j, col);
                if want_u {
                    u = mat_swap_cols_all(u, j, col);
                }
                if want_q {
                    q = q.swap_rows(j, col);
                }
                scan = col + 1;
            } else {
                scan = j + 1;
            }
        }
        for i in 0..col {
            ctx.checkpoint();
            if m.get(row, i).is_zero() {
                continue;
            }
            let piv = m.get(row, col).into_integer();
            let val = m.get(row, i).into_integer();
            let c = if neg {
                ceil_div_int(val, piv)
            } else {
                floor_div_int(val, piv)
            };
            if c == 0 {
                continue;
            }
            m = mat_col_submul(m, row, i, col, &c);
            if want_u {
                u = mat_col_submul(u, 0, i, col, &c);
            }
            if want_q {
                q = mat_row_addmul(q, col, i, &c);
            }
        }
        col += 1;
    }
    (m, u, q)
}

fn hermite_right_inverse<'id>(mat: IntMat<'id>) -> Result<IntMat<'id>, MatrixError> {
    let m = mat.rows();
    let n = mat.columns();
    let ctx = mat.ctx().clone();
    if m == 0 {
        return Ok(IntMat::identity(&ctx, n));
    }
    if m > n {
        return Err(MatrixError::RankDeficient);
    }
    let mut mat = mat;
    let mut inv = IntMat::identity(&ctx, n);
    for row in 0..m {
        ctx.checkpoint();
        let mut pivot = None;
        let mut best: Option<Integer> = None;
        for j in row..n {
            ctx.checkpoint();
            let v = mat.get(row, j);
            if v.is_zero() {
                continue;
            }
            let a = v.clone().abs().into_integer();
            if best.as_ref().map(|b| a < *b).unwrap_or(true) {
                best = Some(a);
                pivot = Some(j);
            }
        }
        let Some(pivot) = pivot else {
            return Err(MatrixError::RankDeficient);
        };
        if pivot != row {
            mat = mat_swap_cols_from(mat, row, pivot, row);
            inv = mat_swap_cols_all(inv, pivot, row);
        }
        if mat.get(row, row).is_negative() {
            mat = mat_neg_col_from(mat, row, row);
            inv = mat_neg_col_from(inv, 0, row);
        }
        let mut first = row + 1;
        while first < n {
            let off = (first..n).find(|&j| {
                ctx.checkpoint();
                !mat.get(row, j).is_zero()
            });
            let Some(j) = off else { break };
            let piv = mat.get(row, row).into_integer();
            let val = mat.get(row, j).into_integer();
            let a = floor_div_int(val, piv);
            if a != 0 {
                mat = mat_col_submul(mat, row, j, row, &a);
                inv = mat_col_submul(inv, 0, j, row, &a);
            }
            if !mat.get(row, j).is_zero() {
                mat = mat_swap_cols_from(mat, row, row, j);
                inv = mat_swap_cols_all(inv, row, j);
                first = row + 1;
            } else {
                first = j + 1;
            }
        }
        for i in 0..row {
            ctx.checkpoint();
            if mat.get(row, i).is_zero() {
                continue;
            }
            let piv = mat.get(row, row).into_integer();
            let val = mat.get(row, i).into_integer();
            let g = Integer::from(piv.gcd_ref(&val));
            if g == 0 {
                continue;
            }
            let a = Integer::from(&piv / &g);
            let b = Integer::from(&val / &g);
            let a_neg = Integer::from(-&a);
            mat = mat_col_combine(mat, i, &a_neg, i, &b, row);
            inv = mat_col_combine(inv, i, &a_neg, i, &b, row);
        }
    }
    let mut lcmv = mat.get(0, 0).into_integer().abs();
    if lcmv == 0 {
        return Err(MatrixError::Singular);
    }
    for row in 1..m {
        ctx.checkpoint();
        let d = mat.get(row, row).into_integer().abs();
        if d == 0 {
            return Err(MatrixError::Singular);
        }
        lcmv = lcm_int(lcmv, d);
    }
    for row in 0..m {
        ctx.checkpoint();
        let d = mat.get(row, row).into_integer();
        let scale = Integer::from(&lcmv / &d);
        if scale != 1 {
            inv = mat_col_scale(inv, row, &scale);
        }
    }
    Ok(inv)
}

impl<'id> Neg for IntMat<'id> {
    type Output = Self;
    fn neg(mut self) -> Self::Output {
        self.ctx().checkpoint();
        for value in &mut crate::cow::make_mut(&mut self.0).values {
            value.0.neg_assign();
        }
        self
    }
}

impl fmt::Debug for IntMat<'_> {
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

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DenseRows {
    columns: usize,
    data: Vec<Int>,
}

impl DenseRows {
    pub(crate) fn empty(columns: usize) -> Self {
        Self {
            columns,
            data: Vec::new(),
        }
    }

    pub(crate) fn rows(&self) -> usize {
        if self.columns == 0 {
            0
        } else {
            self.data.len() / self.columns
        }
    }

    pub(crate) fn columns(&self) -> usize {
        self.columns
    }

    #[track_caller]
    pub(crate) fn row(&self, position: usize) -> &[Int] {
        assert!(position < self.rows(), "coefficient row out of bounds");
        let start = position * self.columns;
        &self.data[start..start + self.columns]
    }

    #[track_caller]
    pub(crate) fn row_mut(&mut self, position: usize) -> &mut [Int] {
        assert!(position < self.rows(), "coefficient row out of bounds");
        let start = position * self.columns;
        &mut self.data[start..start + self.columns]
    }

    #[track_caller]
    pub(crate) fn swap_rows_in_place(&mut self, left: usize, right: usize) {
        assert!(
            left < self.rows() && right < self.rows(),
            "coefficient row out of bounds"
        );
        if left == right {
            return;
        }
        for column in 0..self.columns {
            self.data
                .swap(left * self.columns + column, right * self.columns + column);
        }
    }
    pub(crate) fn sort_rows_by(
        &mut self,
        mut compare: impl FnMut(&[Int], &[Int]) -> core::cmp::Ordering,
    ) {
        let rows = self.rows();
        if rows < 2 {
            return;
        }
        let columns = self.columns;
        let mut order = (0..rows).collect::<Vec<_>>();
        order.sort_by(|left, right| {
            let left = *left * columns;
            let right = *right * columns;
            compare(
                &self.data[left..left + columns],
                &self.data[right..right + columns],
            )
        });

        let mut original_at = (0..rows).collect::<Vec<_>>();
        let mut position_of = (0..rows).collect::<Vec<_>>();
        for destination in 0..rows {
            let source = position_of[order[destination]];
            if source == destination {
                continue;
            }
            for column in 0..columns {
                self.data
                    .swap(destination * columns + column, source * columns + column);
            }
            original_at.swap(destination, source);
            position_of[original_at[destination]] = destination;
            position_of[original_at[source]] = source;
        }
    }

    #[track_caller]
    pub(crate) fn push(&mut self, row: Vec<Int>) {
        assert_eq!(row.len(), self.columns, "coefficient row width mismatch");
        self.data.extend(row);
    }

    pub(crate) fn insert_columns(&mut self, position: usize, count: usize) {
        assert!(position <= self.columns, "column position out of bounds");
        if count == 0 {
            return;
        }
        let old_columns = self.columns;
        let rows = self.rows();
        let columns = old_columns
            .checked_add(count)
            .expect("coefficient column count overflow");
        let capacity = columns
            .checked_mul(rows)
            .expect("coefficient matrix size overflow");
        let source = core::mem::take(&mut self.data);
        let mut source = source.into_iter();
        let mut replacement = Vec::with_capacity(capacity);
        for _ in 0..rows {
            replacement.extend(source.by_ref().take(position));
            replacement.extend(std::iter::repeat_with(Int::zero).take(count));
            replacement.extend(source.by_ref().take(old_columns - position));
        }
        debug_assert!(source.next().is_none());
        self.columns = columns;
        self.data = replacement;
    }

    pub(crate) fn drop_columns(&mut self, position: usize, count: usize) {
        let end = position.checked_add(count).expect("column range overflow");
        assert!(end <= self.columns, "column range out of bounds");
        if count == 0 {
            return;
        }
        let old_columns = self.columns;
        let rows = self.rows();
        let source = core::mem::take(&mut self.data);
        let mut source = source.into_iter();
        let mut replacement = Vec::with_capacity((old_columns - count) * rows);
        for _ in 0..rows {
            replacement.extend(source.by_ref().take(position));
            source.by_ref().take(count).for_each(drop);
            replacement.extend(source.by_ref().take(old_columns - end));
        }
        debug_assert!(source.next().is_none());
        self.columns -= count;
        self.data = replacement;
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
        for row in self.data.chunks_mut(self.columns) {
            if destination < source {
                row[destination..end].rotate_right(count);
            } else {
                row[source..destination].rotate_left(count);
            }
        }
    }

    pub(crate) fn insert_rows(&mut self, position: usize, count: usize) {
        let rows = self.rows();
        assert!(position <= rows, "row position out of bounds");
        if count == 0 {
            return;
        }
        let values = count
            .checked_mul(self.columns)
            .expect("coefficient matrix size overflow");
        self.data
            .splice(
                position * self.columns..position * self.columns,
                std::iter::repeat_with(Int::zero).take(values),
            )
            .for_each(drop);
    }

    pub(crate) fn drop_rows(&mut self, position: usize, count: usize) {
        let end = position.checked_add(count).expect("row range overflow");
        assert!(end <= self.rows(), "row range out of bounds");
        if count == 0 {
            return;
        }
        self.data
            .drain(position * self.columns..end * self.columns)
            .for_each(drop);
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
        let rows = self.rows();
        let old_columns = self.columns;
        let retained = old_columns - source_len;
        let new_columns = retained
            .checked_add(destination_len)
            .expect("coefficient column count overflow");
        let capacity = rows
            .checked_mul(new_columns)
            .expect("coefficient matrix size overflow");
        let source = core::mem::take(&mut self.data);
        let mut source = source.into_iter();
        let mut replacement = Vec::with_capacity(capacity);
        let mut reordered = Vec::with_capacity(destination_len);
        for _ in 0..rows {
            replacement.extend(source.by_ref().take(prefix));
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
            replacement.append(&mut reordered);
            replacement.extend(source.by_ref().take(old_columns - prefix - source_len));
        }
        debug_assert!(source.next().is_none());
        self.columns = new_columns;
        self.data = replacement;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn values(row: &[Int]) -> Vec<i64> {
        row.iter()
            .map(|value| value.0.to_i64().expect("small test integer"))
            .collect()
    }

    #[test]
    fn frozen_vector_matrix_surface_uses_canonical_operations() {
        crate::Context::with(|ctx| {
            let vector = IntVec::zero(&ctx, 3)
                .set_element(0, 3)
                .set_element(1, -6)
                .set_element(2, 9);
            assert!(vector.ctx().same(&ctx));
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
            assert!(matrix.ctx().same(&ctx));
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

            #[cfg(panic = "unwind")]
            {
                let size = 192_usize;
                let dense = (0..size)
                    .map(|row| {
                        (0..size)
                            .map(|column| if row == column { 2_i64 } else { 1_i64 })
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>();
                let matrix = ctx.int_mat(dense);
                let retained = matrix.clone();
                let token = ctx.cancel_token();
                let cancel = token.clone();
                let canceler = std::thread::spawn(move || {
                    std::thread::sleep(std::time::Duration::from_micros(100));
                    cancel.cancel();
                });
                let result = ctx.with_cancellation(&token, |_| matrix.row_basis());
                canceler.join().expect("cancellation thread");
                assert!(result.is_err());
                assert_eq!((retained.rows(), retained.columns()), (size, size));
                assert_eq!(retained.get(0, 0).to_i64(), Some(2));
                assert_eq!(retained.get(0, 1).to_i64(), Some(1));
            }
        });
    }

    #[test]
    fn row_concatenation_preserves_independent_zero_width_row_counts() {
        use crate::cow::{outer_allocations, reset_outer_allocations};
        use std::panic::{AssertUnwindSafe, catch_unwind};

        crate::Context::with(|ctx| {
            let reviewed = IntMat::zero(&ctx, 2, 0).concat_rows(IntMat::zero(&ctx, 3, 0));
            assert_eq!((reviewed.rows(), reviewed.columns()), (5, 0));
            assert!(reviewed.0.values.is_empty());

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
            assert!(catch_unwind(AssertUnwindSafe(|| top.concat_rows(bottom))).is_err());
            assert_eq!((retained_top.rows(), retained_top.columns()), (2, 0));
            assert_eq!((retained_bottom.rows(), retained_bottom.columns()), (3, 1));
        });
    }

    #[test]
    fn affine_matrix_transforms_use_distinct_c_layouts() {
        use std::panic::{AssertUnwindSafe, catch_unwind};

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
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = invalid.affine_direct_sum(ctx.int_mat(vec![vec![3, 0], vec![5, 6]]));
                }))
                .is_err()
            );
            assert_eq!(values(&retained_invalid.0.values), [2, 1, 3, 4]);
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = IntMat::zero(&ctx, 0, 1).affine_direct_sum(IntMat::zero(&ctx, 0, 1));
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = ctx
                        .int_mat(vec![vec![2, 0], vec![3, 4]])
                        .affine_direct_sum(ctx.int_mat(vec![vec![3, 0], vec![5, 6], vec![7, 8]]));
                }))
                .is_err()
            );
        });
    }

    #[test]
    fn matrix_normalization_uses_row_or_global_gcd_without_sign_changes() {
        use crate::cow::{outer_allocations, reset_outer_allocations};
        use std::panic::{AssertUnwindSafe, catch_unwind};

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
            assert!(catch_unwind(AssertUnwindSafe(|| all_zero.normalize())).is_err());
            assert_eq!(values(&retained_zero.0.values), [0, 0, 0, 0]);
        });
    }

    #[test]
    fn rational_vector_ceiling_uses_first_element_as_denominator() {
        use crate::cow::{outer_allocations, reset_outer_allocations};
        use std::panic::{AssertUnwindSafe, catch_unwind};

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

            assert!(catch_unwind(AssertUnwindSafe(|| IntVec::zero(&ctx, 0).ceil())).is_err());
            let invalid = ctx.int_vec([0, 1]);
            let retained = invalid.clone();
            assert!(catch_unwind(AssertUnwindSafe(|| invalid.ceil())).is_err());
            assert_eq!(values(&retained.0.values), [0, 1]);
        });
    }

    #[test]
    fn row_vector_matrix_product_matches_rectangular_contract() {
        use std::panic::{AssertUnwindSafe, catch_unwind};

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
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = invalid_vector.mul_matrix(invalid_matrix);
                }))
                .is_err()
            );
            assert!(retained_vector.is_equal(&ctx.int_vec([1, 2, 3])));
            assert!(retained_matrix.is_equal(&ctx.int_mat(vec![vec![1, 2], vec![3, 4]])));

            #[cfg(panic = "unwind")]
            {
                let token = ctx.cancel_token();
                token.cancel();
                let vector = ctx.int_vec([1, 2]);
                let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
                let retained_vector = vector.clone();
                let retained_matrix = matrix.clone();
                assert!(
                    ctx.with_cancellation(&token, |_| vector.mul_matrix(matrix))
                        .is_err()
                );
                assert!(retained_vector.is_equal(&ctx.int_vec([1, 2])));
                assert!(retained_matrix.is_equal(&ctx.int_mat(vec![vec![1, 2], vec![3, 4]])));
            }
        });
    }

    #[test]
    fn int_vec_mat_basic_surface_and_identities() {
        use crate::Context;
        Context::with(|ctx| {
            let v = ctx.int_vec([3, -6, 9]).normalize();
            assert_eq!(v.get(0).to_i64(), Some(1));
            assert_eq!(v.get(1).to_i64(), Some(-2));
            assert_eq!(v.get(2).to_i64(), Some(3));
            let v2 = ctx.int_vec([1, 2]).concat(ctx.int_vec([3]));
            assert_eq!(v2.len(), 3);
            assert_eq!(
                (ctx.int_vec([1, 2]) + ctx.int_vec([3, 4])).get(1).to_i64(),
                Some(6)
            );
            assert_eq!((-ctx.int_vec([1, -2])).get(1).to_i64(), Some(2));

            let m = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
            let id = IntMat::identity(&ctx, 2);
            let p = m.clone().product(id);
            assert!(p.is_equal(&m));
            let t = m.clone().transpose();
            assert_eq!(t.get(0, 1).to_i64(), Some(3));
            let mv = m.clone().mul_vector(ctx.int_vec([1, 1]));
            assert_eq!(mv.get(0).to_i64(), Some(3));
            assert_eq!(mv.get(1).to_i64(), Some(7));
            let (h, u, _q) = m.clone().left_hermite(false);
            let hu = m.product(u);
            assert!(hu.is_equal(&h), "M*U should equal H");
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
        use std::panic::{AssertUnwindSafe, catch_unwind};

        crate::Context::with(|ctx| {
            let max_rows = IntMat::zero(&ctx, usize::MAX, 0);
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    max_rows.clone().append_zero_rows(1)
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    max_rows.clone().insert_zero_rows(0, 1)
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    max_rows.clone().block_diagonal(IntMat::zero(&ctx, 1, 0))
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    max_rows.clone().product(IntMat::zero(&ctx, 0, 2))
                }))
                .is_err()
            );

            let max_columns = IntMat::zero(&ctx, 0, usize::MAX);
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    max_columns.clone().append_zero_cols(1)
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    max_columns.clone().insert_zero_cols(0, 1)
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    max_columns.block_diagonal(IntMat::zero(&ctx, 0, 1))
                }))
                .is_err()
            );

            assert_eq!(max_rows.rows(), usize::MAX);
            assert_eq!(max_rows.columns(), 0);
        });
    }
}
