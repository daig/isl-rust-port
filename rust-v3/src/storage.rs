use crate::{Context, IntoVal, MatrixError, Val};
use core::cmp::Ordering;
use core::fmt;
use rug::ops::NegAssign;
use rug::Integer;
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

    pub(crate) fn is_one(&self) -> bool {
        self.0 == 1
    }

    pub(crate) fn abs(self) -> Self {
        Self(self.0.abs())
    }

    pub(crate) fn gcd(&self, other: &Self) -> Self {
        Self(Integer::from(self.0.gcd_ref(&other.0)))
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
    pub fn int_vec_zero(&self, len: usize) -> IntVec<'id> {
        self.checkpoint();
        IntVec(crate::cow::new(IntVecInner {
            ctx: self.clone(),
            values: vec![Int::zero(); len],
        }))
    }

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
    pub fn get(&self, position: usize) -> Val<'id> {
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
    pub fn set(mut self, position: usize, value: impl IntoVal<'id>) -> Self {
        assert!(position < self.len(), "vector position out of bounds");
        let value = value.into_val(self.ctx());
        assert!(
            value.is_integer(),
            "vector elements must be finite integers"
        );
        let integer = value.into_integer();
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
    #[track_caller]
    pub fn cmp_element(&self, other: &Self, pos: usize) -> Ordering {
        assert!(pos < self.len() && pos < other.len(), "vector position out of bounds");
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
    pub fn move_elements(self, dst: usize, src: impl std::ops::RangeBounds<usize>) -> Self {
        let (start, end) = resolve_range(src, self.len());
        self.move_range(dst, start, end - start)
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
    pub fn ceil(self) -> Self {
        // C isl_vec_ceil is identity for integer vectors.
        self
    }

    #[must_use]
    #[track_caller]
    pub fn mul_matrix(self, matrix: IntMat<'id>) -> Self {
        matrix.mul_vector(self)
    }


    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the insertion range.
    pub fn insert(mut self, position: usize, count: usize) -> Self {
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
    pub fn remove(mut self, position: usize, count: usize) -> Self {
        let end = position.checked_add(count).expect("vector range overflow");
        assert!(end <= self.len(), "vector range out of bounds");
        crate::cow::make_mut(&mut self.0)
            .values
            .drain(position..end)
            .for_each(drop);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if a range overflows, lies outside the vector, or the destination lies inside the moved range.
    pub fn move_range(mut self, destination: usize, source: usize, count: usize) -> Self {
        let end = source.checked_add(count).expect("vector range overflow");
        assert!(end <= self.len(), "vector source range out of bounds");
        assert!(
            destination <= self.len(),
            "vector destination out of bounds"
        );
        assert!(
            destination <= source || destination >= end,
            "destination cannot lie inside the moved range"
        );
        if count == 0 {
            return self;
        }
        if destination == source {
            return self;
        }
        if destination == end {
            return self;
        }
        let values = &mut crate::cow::make_mut(&mut self.0).values;
        if destination < source {
            values[destination..end].rotate_right(count);
        } else {
            values[source..destination].rotate_left(count);
        }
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
    /// # Panics
    ///
    /// Panics if `rows * columns` exceeds [`usize::MAX`].
    pub fn int_mat_zero(&self, rows: usize, columns: usize) -> IntMat<'id> {
        let len = rows.checked_mul(columns).expect("matrix size overflow");
        self.checkpoint();
        IntMat(crate::cow::new(IntMatInner {
            ctx: self.clone(),
            rows,
            columns,
            values: vec![Int::zero(); len],
        }))
    }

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
    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        &self.0.ctx
    }

    #[must_use]
    pub fn rows(&self) -> usize {
        self.0.rows
    }

    #[must_use]
    pub fn columns(&self) -> usize {
        self.0.columns
    }

    #[must_use]
    #[track_caller]
    pub fn get(&self, row: usize, column: usize) -> Val<'id> {
        let index = self.index(row, column);
        Val::from_integer(self.ctx(), self.0.values[index].0.clone())
    }

    #[must_use]
    #[track_caller]
    pub fn set(mut self, row: usize, column: usize, value: impl IntoVal<'id>) -> Self {
        let index = self.index(row, column);
        let value = value.into_val(self.ctx());
        assert!(value.is_integer(), "matrix elements must be finite integers");
        let integer = value.into_integer();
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
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.rows == other.0.rows
                && self.0.columns == other.0.columns
                && self.0.values == other.0.values)
    }

    #[must_use]
    pub fn identity(ctx: &Context<'id>, size: usize) -> Self {
        let mut mat = ctx.int_mat_zero(size, size);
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
        self.ctx().checkpoint();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        inner.rows += n;
        inner
            .values
            .extend(std::iter::repeat_with(Int::zero).take(n * cols));
        self
    }

    #[must_use]
    #[track_caller]
    pub fn append_zero_cols(mut self, n: usize) -> Self {
        if n == 0 {
            return self;
        }
        self.ctx().checkpoint();
        let rows = self.rows();
        let old_cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        let mut next = Vec::with_capacity(rows * (old_cols + n));
        for r in 0..rows {
            let start = r * old_cols;
            next.extend_from_slice(&inner.values[start..start + old_cols]);
            next.extend(std::iter::repeat_with(Int::zero).take(n));
        }
        inner.columns += n;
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
        self.ctx().checkpoint();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        let idx = pos * cols;
        inner.values.splice(
            idx..idx,
            std::iter::repeat_with(Int::zero).take(n * cols),
        );
        inner.rows += n;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn insert_zero_cols(mut self, pos: usize, n: usize) -> Self {
        assert!(pos <= self.columns(), "column position out of bounds");
        if n == 0 {
            return self;
        }
        self.ctx().checkpoint();
        let rows = self.rows();
        let old_cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        let mut next = Vec::with_capacity(rows * (old_cols + n));
        for r in 0..rows {
            let start = r * old_cols;
            next.extend_from_slice(&inner.values[start..start + pos]);
            next.extend(std::iter::repeat_with(Int::zero).take(n));
            next.extend_from_slice(&inner.values[start + pos..start + old_cols]);
        }
        inner.columns += n;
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
        let mut next = Vec::with_capacity(rows * (old_cols - n));
        for r in 0..rows {
            let base = r * old_cols;
            next.extend_from_slice(&inner.values[base..base + start]);
            next.extend_from_slice(&inner.values[base + end..base + old_cols]);
        }
        inner.columns -= n;
        inner.values = next;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn concat_rows(mut self, bottom: Self) -> Self {
        assert_eq!(self.columns(), bottom.columns(), "column mismatch");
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
        let add_rows = values.len() / self.columns().max(1);
        let inner = crate::cow::make_mut(&mut self.0);
        inner.rows += add_rows;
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
        if a == b {
            return self;
        }
        assert!(a < self.rows() && b < self.rows(), "row out of bounds");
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
    pub fn swap_cols(mut self, a: usize, b: usize) -> Self {
        if a == b {
            return self;
        }
        assert!(a < self.columns() && b < self.columns(), "column out of bounds");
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
        if count == 0 || dst == start {
            return self;
        }
        assert!(dst <= self.columns(), "destination out of bounds");
        assert!(
            dst <= start || dst >= end,
            "destination cannot lie inside moved range"
        );
        self.ctx().checkpoint();
        // Move by rotating each row segment.
        let rows = self.rows();
        let cols = self.columns();
        let inner = crate::cow::make_mut(&mut self.0);
        for r in 0..rows {
            let base = r * cols;
            let row = &mut inner.values[base..base + cols];
            if dst < start {
                row[dst..end].rotate_right(count);
            } else {
                row[start..dst].rotate_left(count);
            }
        }
        self
    }

    #[must_use]
    pub fn transpose(self) -> Self {
        self.ctx().checkpoint();
        let rows = self.rows();
        let cols = self.columns();
        let ctx = self.ctx().clone();
        let old = match Rc::try_unwrap(self.0) {
            Ok(inner) => inner.values,
            Err(shared) => shared.values.clone(),
        };
        let mut values = vec![Int::zero(); rows * cols];
        for r in 0..rows {
            for c in 0..cols {
                values[c * rows + r] = old[r * cols + c].clone();
            }
        }
        Self(crate::cow::new(IntMatInner {
            ctx,
            rows: cols,
            columns: rows,
            values,
        }))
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
        // Make first nonzero positive.
        if let Some(c) = (0..cols).find(|&c| !inner.values[start + c].is_zero()) {
            if inner.values[start + c].0 < 0 {
                for c in 0..cols {
                    inner.values[start + c].0.neg_assign();
                }
            }
        }
        self
    }

    #[must_use]
    pub fn normalize(mut self) -> Self {
        let rows = self.rows();
        for r in 0..rows {
            self = self.normalize_row(r);
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn product(self, other: Self) -> Self {
        assert_eq!(self.columns(), other.rows(), "matrix product shape mismatch");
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
        let mut values = vec![Int::zero(); m * p];
        for i in 0..m {
            for k in 0..n {
                if left[i * n + k].is_zero() {
                    continue;
                }
                for j in 0..p {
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
        let mut out = self.ctx().int_mat_zero(r1 + r2, c1 + c2);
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
        // C aff_direct_sum for transformation matrices.
        self.block_diagonal(other)
    }

    #[must_use]
    pub fn linear_to_affine(self) -> Self {
        // Prepend a homogeneous row/col convention used by C lin_to_aff:
        // [1 0; 0 M] style - C adds a leading 1 and zero row/col.
        let n = self.rows();
        assert_eq!(n, self.columns(), "linear_to_affine expects square");
        let mut out = self.ctx().int_mat_zero(n + 1, n + 1);
        out = out.set(0, 0, 1_i64);
        for r in 0..n {
            for c in 0..n {
                out = out.set(r + 1, c + 1, self.get(r, c));
            }
        }
        out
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
        self.right_inverse()
    }

    #[must_use]
    #[track_caller]
    pub fn solve_vector(self, vector: IntVec<'id>) -> Result<IntVec<'id>, MatrixError> {
        assert_eq!(self.rows(), vector.len(), "row mismatch");
        let right = Self::from_row(vector).transpose();
        let solved = self.solve_matrix(right)?;
        let mut out = solved.ctx().int_vec_zero(solved.rows());
        for r in 0..solved.rows() {
            out = out.set(r, solved.get(r, 0));
        }
        Ok(out)
    }

    #[must_use]
    #[track_caller]
    pub fn solve_matrix(self, right: Self) -> Result<Self, MatrixError> {
        assert_eq!(self.rows(), right.rows(), "row mismatch");
        let inv = self.right_inverse()?;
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
        let mut prefix = ctx.int_mat_zero(rows, n);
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
        let rows = self.rows();
        let cols = self.columns();
        let mut basis = self.ctx().int_mat_zero(0, cols);
        let mut rank = 0usize;
        for r in 0..rows {
            let mut v = self.ctx().int_vec_zero(cols);
            for c in 0..cols {
                v = v.set(c, self.get(r, c));
            }
            let candidate = basis.clone().append_row(v);
            let new_rank = candidate.rank();
            if new_rank > rank {
                rank = new_rank;
                basis = candidate;
            }
        }
        basis
    }

    #[must_use]
    pub fn row_basis_extension(self, basis: Self) -> Self {
        basis.concat_rows(self).row_basis()
    }

    #[must_use]
    pub fn right_kernel(self) -> Self {
        let n = self.columns();
        let ctx = self.ctx().clone();
        if n == 0 {
            return ctx.int_mat_zero(0, 0);
        }
        let (h, u, _) = hermite_left(self, false, true, false);
        let rank = hermite_first_zero_col(&h, 0, h.rows());
        let k = n.saturating_sub(rank);
        if k == 0 {
            return ctx.int_mat_zero(n, 0);
        }
        let mut ker = ctx.int_mat_zero(n, k);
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
        ctx.int_mat_zero(0, 0)
    };
    let mut q = if want_q {
        IntMat::identity(&ctx, n_col)
    } else {
        ctx.int_mat_zero(0, 0)
    };
    if n_col == 0 {
        return (m, u, q);
    }
    let mut col = 0usize;
    for row in 0..n_row {
        if col >= n_col {
            break;
        }
        let mut first = None;
        let mut best: Option<Integer> = None;
        for j in col..n_col {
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
            let off = (scan..n_col).find(|&j| !m.get(row, j).is_zero());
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
        return Ok(ctx.int_mat_zero(n, 0));
    }
    if m > n {
        return Err(MatrixError::RankDeficient);
    }
    let mut mat = mat;
    let mut inv = IntMat::identity(&ctx, n);
    for row in 0..m {
        let mut pivot = None;
        let mut best: Option<Integer> = None;
        for j in row..n {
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
            let off = (first..n).find(|&j| !mat.get(row, j).is_zero());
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
        let d = mat.get(row, row).into_integer().abs();
        if d == 0 {
            return Err(MatrixError::Singular);
        }
        lcmv = lcm_int(lcmv, d);
    }
    for row in 0..m {
        let d = mat.get(row, row).into_integer();
        let scale = Integer::from(&lcmv / &d);
        if scale != 1 {
            inv = mat_col_scale(inv, row, &scale);
        }
    }
    if m == n {
        Ok(inv)
    } else {
        let mut out = ctx.int_mat_zero(n, m);
        for r in 0..n {
            for c in 0..m {
                out = out.set(r, c, inv.get(r, c));
            }
        }
        Ok(out)
    }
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
        let source = core::mem::take(&mut self.data);
        let mut source = source.into_iter();
        let mut replacement = Vec::with_capacity((old_columns + count) * rows);
        for _ in 0..rows {
            replacement.extend(source.by_ref().take(position));
            replacement.extend(std::iter::repeat_with(Int::zero).take(count));
            replacement.extend(source.by_ref().take(old_columns - position));
        }
        debug_assert!(source.next().is_none());
        self.columns += count;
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
        assert!(
            prefix + source_len <= self.columns,
            "coefficient reordering range out of bounds"
        );
        let rows = self.rows();
        let old_columns = self.columns;
        let new_columns = old_columns - source_len + destination_len;
        let source = core::mem::take(&mut self.data);
        let mut source = source.into_iter();
        let mut replacement = Vec::with_capacity(rows * new_columns);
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
            let vector = vector.insert(2, 2).move_range(8, 4, 2).remove(2, 2);
            assert_eq!(int_clones(), 0);
            assert_eq!(values(&vector.0.values), [0, 1, 4, 5, 2, 3]);

            let matrix = ctx.int_mat(vec![vec![1, 2, 3], vec![4, 5, 6]]);
            reset_int_clones();
            let matrix = matrix.set(1, 1, 9);
            assert_eq!(int_clones(), 0);
            assert_eq!(values(&matrix.0.values), [1, 2, 3, 4, 9, 6]);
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
            assert_eq!((ctx.int_vec([1, 2]) + ctx.int_vec([3, 4])).get(1).to_i64(), Some(6));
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
            let basis = ctx
                .int_mat(vec![vec![1, 2, 3], vec![2, 4, 6], vec![1, 0, 0]])
                .row_basis();
            assert_eq!(basis.rank(), basis.rows());
            assert!(basis.rows() <= 2);
            let singular = ctx.int_mat(vec![vec![1, 2], vec![2, 4]]);
            assert!(matches!(
                singular.right_inverse(),
                Err(MatrixError::Singular) | Err(MatrixError::RankDeficient)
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
            assert_eq!(rinv.cols(), 2);
            let prod = wide.product(rinv);
            // diagonal nonzero, off-diagonal zero
            assert!(!prod.get(0, 0).is_zero());
            assert!(!prod.get(1, 1).is_zero());
            assert!(prod.get(0, 1).is_zero());
            assert!(prod.get(1, 0).is_zero());
        });
    }
}
