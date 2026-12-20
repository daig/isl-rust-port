use super::{Tick, seq};
use crate::int::Int;
use crate::{IslResult, MatrixError};
use std::ops::Range;

/// Context-free dense matrix. Each row has `columns` active entries out of
/// `max_col` initialized slots, allowing borrowed submatrices and column slack.
#[derive(Clone)]
pub(crate) struct RawMat {
    rows: usize,
    columns: usize,
    max_col: usize,
    values: Vec<Int>,
}

impl RawMat {
    pub(crate) fn from_packed(rows: usize, columns: usize, values: Vec<Int>) -> Self {
        assert_eq!(
            values.len(),
            rows.checked_mul(columns).expect("matrix size overflow")
        );
        Self {
            rows,
            columns,
            max_col: columns,
            values,
        }
    }

    pub(crate) fn zero(rows: usize, columns: usize) -> Self {
        Self::with_stride(rows, columns, columns)
    }

    pub(crate) fn with_stride(rows: usize, columns: usize, max_col: usize) -> Self {
        assert!(columns <= max_col);
        let len = rows.checked_mul(max_col).expect("matrix size overflow");
        Self {
            rows,
            columns,
            max_col,
            values: std::iter::repeat_with(Int::zero).take(len).collect(),
        }
    }

    pub(crate) fn identity(size: usize) -> Self {
        let mut matrix = Self::zero(size, size);
        for i in 0..size {
            matrix.row_mut(i)[i] = Int::one();
        }
        matrix
    }

    pub(crate) fn into_packed(self) -> (usize, usize, Vec<Int>) {
        let values = if self.columns == self.max_col {
            self.values
        } else {
            let mut values = self.values.into_iter();
            let mut packed = Vec::with_capacity(self.rows * self.columns);
            for _ in 0..self.rows {
                packed.extend(values.by_ref().take(self.columns));
                values
                    .by_ref()
                    .take(self.max_col - self.columns)
                    .for_each(drop);
            }
            packed
        };
        (self.rows, self.columns, values)
    }

    pub(crate) fn rows(&self) -> usize {
        self.rows
    }

    pub(crate) fn columns(&self) -> usize {
        self.columns
    }

    pub(crate) fn resize(&mut self, rows: usize, columns: usize) {
        if columns == self.columns && columns == self.max_col {
            self.values.resize_with(
                rows.checked_mul(columns).expect("matrix size overflow"),
                Int::zero,
            );
            self.rows = rows;
            return;
        }
        let mut resized = Self::zero(rows, columns);
        let common = self.columns.min(columns);
        for i in 0..self.rows.min(rows) {
            resized.row_mut(i)[..common].swap_with_slice(&mut self.row_mut(i)[..common]);
        }
        *self = resized;
    }

    pub(crate) fn drop_rows(&mut self, first: usize, count: usize) {
        assert!(first <= self.rows && count <= self.rows - first);
        self.values
            .drain(first * self.max_col..(first + count) * self.max_col);
        self.rows -= count;
    }

    pub(crate) fn drop_cols(&mut self, first: usize, count: usize) {
        assert!(first <= self.columns && count <= self.columns - first);
        if count == 0 {
            return;
        }
        for row in 0..self.rows {
            let start = row * self.max_col;
            self.values[start..start + self.columns][first..].rotate_left(count);
        }
        self.columns -= count;
    }

    pub(crate) fn try_rank(&self, tick: &mut Tick<'_>) -> IslResult<usize> {
        let (hermite, _, _) = self
            .clone()
            .try_hermite_left(false, false, false, &mut *tick)?;
        let mut rank = 0;
        for row in 0..hermite.rows() {
            tick()?;
            if rank == hermite.columns() {
                break;
            }
            rank += usize::from(!hermite.row(row)[rank].is_zero());
        }
        Ok(rank)
    }

    pub(crate) fn swap_cols(&mut self, first: usize, second: usize) {
        self.swap_columns(0, first, second);
    }

    pub(crate) fn transpose(&self, mut tick: impl FnMut() -> IslResult<()>) -> IslResult<Self> {
        let mut result = Self::zero(self.columns, self.rows);
        for i in 0..self.rows {
            tick()?;
            for (j, value) in self.row(i).iter().enumerate() {
                result.row_mut(j)[i] = value.clone();
            }
        }
        Ok(result)
    }

    pub(crate) fn product(
        &self,
        right: &Self,
        mut tick: impl FnMut() -> IslResult<()>,
    ) -> IslResult<Self> {
        assert_eq!(self.columns, right.rows);
        let mut result = Self::zero(self.rows, right.columns);
        for i in 0..self.rows {
            tick()?;
            for (j, factor) in self.row(i).iter().enumerate() {
                seq::addmul(result.row_mut(i), factor, right.row(j));
            }
        }
        Ok(result)
    }

    pub(crate) fn linear_to_affine(
        &self,
        mut tick: impl FnMut() -> IslResult<()>,
    ) -> IslResult<Self> {
        let mut result = Self::zero(1 + self.rows, 1 + self.columns);
        result.row_mut(0)[0] = Int::one();
        for i in 0..self.rows {
            tick()?;
            result.row_mut(i + 1)[1..].clone_from_slice(self.row(i));
        }
        Ok(result)
    }

    pub(crate) fn normalize(&mut self, mut tick: impl FnMut() -> IslResult<()>) -> IslResult<()> {
        let mut gcd = Int::zero();
        for i in 0..self.rows {
            tick()?;
            gcd = seq::gcd_with(&gcd, self.row(i));
            if gcd == 1 {
                return Ok(());
            }
        }
        if !gcd.is_zero() {
            for i in 0..self.rows {
                tick()?;
                seq::scale_down(self.row_mut(i), &gcd);
            }
        }
        Ok(())
    }

    pub(crate) fn affine_direct_sum(
        &self,
        right: &Self,
        mut tick: impl FnMut() -> IslResult<()>,
    ) -> IslResult<Self> {
        assert_eq!(self.rows, right.rows);
        let mut result = Self::zero(self.rows, self.columns + right.columns - 1);
        let denominator = seq::lcm([&self.row(0)[0], &right.row(0)[0]]);
        let left_scale = denominator.div_exact(&self.row(0)[0]);
        let right_scale = denominator.div_exact(&right.row(0)[0]);
        result.row_mut(0)[0] = denominator;
        for i in 1..self.rows {
            tick()?;
            let dst = result.row_mut(i);
            dst[0] =
                Int::sum_products(&left_scale, &self.row(i)[0], &right_scale, &right.row(i)[0]);
            dst[1..self.columns].clone_from_slice(&self.row(i)[1..]);
            seq::scale(&mut dst[1..self.columns], &left_scale);
            dst[self.columns..].clone_from_slice(&right.row(i)[1..]);
            seq::scale(&mut dst[self.columns..], &right_scale);
        }
        Ok(result)
    }

    pub(crate) fn row(&self, row: usize) -> &[Int] {
        assert!(row < self.rows);
        let start = row * self.max_col;
        &self.values[start..start + self.columns]
    }

    pub(crate) fn row_mut(&mut self, row: usize) -> &mut [Int] {
        assert!(row < self.rows);
        let start = row * self.max_col;
        &mut self.values[start..start + self.columns]
    }

    /// Return two distinct mutable rows, in the requested order.
    pub(crate) fn row_pair_mut(&mut self, first: usize, second: usize) -> (&mut [Int], &mut [Int]) {
        assert!(first < self.rows && second < self.rows && first != second);
        let columns = self.columns;
        let (first, second) = self.row_slots_pair_mut(first, second);
        (&mut first[..columns], &mut second[..columns])
    }

    fn row_slots_pair_mut(&mut self, first: usize, second: usize) -> (&mut [Int], &mut [Int]) {
        let low = first.min(second);
        let high = first.max(second);
        let (before, after) = self.values.split_at_mut(high * self.max_col);
        let start = low * self.max_col;
        let pair = (
            &mut before[start..start + self.max_col],
            &mut after[..self.max_col],
        );
        if first < second {
            pair
        } else {
            (pair.1, pair.0)
        }
    }

    pub(crate) fn swap_rows(&mut self, first: usize, second: usize) {
        assert!(first < self.rows && second < self.rows);
        if first == second {
            return;
        }
        let (first, second) = self.row_slots_pair_mut(first, second);
        first.swap_with_slice(second);
    }

    pub(crate) fn submatrix(&self, rows: Range<usize>, columns: Range<usize>) -> RawMatView<'_> {
        assert!(rows.start <= rows.end && rows.end <= self.rows);
        assert!(columns.start <= columns.end && columns.end <= self.columns);
        RawMatView {
            matrix: self,
            rows,
            columns,
        }
    }

    /// Replace the coefficient window by its product with `transform`.
    /// The caller selects the active column count independently; enough row
    /// storage must exist for all resulting coefficients.
    #[allow(dead_code)] // Used by upcoming equality and tableau algorithms.
    pub(crate) fn sub_transform(&mut self, first_col: usize, transform: &Self) {
        let input_end = first_col
            .checked_add(transform.rows)
            .expect("column overflow");
        let output_end = first_col
            .checked_add(transform.columns)
            .expect("column overflow");
        assert!(input_end <= self.columns && output_end <= self.max_col);
        let mut product = Self::zero(1, transform.columns);
        for i in 0..self.rows {
            let input = &self.row(i)[first_col..input_end];
            let output = product.row_mut(0);
            seq::clr(output);
            for (j, coefficient) in input.iter().enumerate() {
                seq::addmul(output, coefficient, transform.row(j));
            }
            let start = i * self.max_col + first_col;
            seq::cpy(&mut self.values[start..start + transform.columns], output);
        }
        self.columns = self.columns.max(output_end);
    }

    pub(crate) fn block_diagonal(left: Self, right: Self, mut tick: impl FnMut()) -> Self {
        Self::try_block_diagonal(left, right, || {
            tick();
            Ok::<_, core::convert::Infallible>(())
        })
        .unwrap()
    }

    pub(crate) fn try_block_diagonal<E>(
        left: Self,
        right: Self,
        mut tick: impl FnMut() -> Result<(), E>,
    ) -> Result<Self, E> {
        let rows = left
            .rows
            .checked_add(right.rows)
            .expect("matrix row count overflow");
        let columns = left
            .columns
            .checked_add(right.columns)
            .expect("matrix column count overflow");
        let (left_rows, left_columns, left_values) = left.into_packed();
        let (right_rows, right_columns, right_values) = right.into_packed();
        let mut left_values = left_values.into_iter();
        let mut right_values = right_values.into_iter();
        let mut result = Self::zero(rows, columns);
        for row in 0..left_rows {
            tick()?;
            for dst in &mut result.row_mut(row)[..left_columns] {
                *dst = left_values.next().expect("left row width");
            }
        }
        for row in 0..right_rows {
            tick()?;
            for dst in
                &mut result.row_mut(left_rows + row)[left_columns..left_columns + right_columns]
            {
                *dst = right_values.next().expect("right row width");
            }
        }
        Ok(result)
    }

    fn swap_columns(&mut self, row0: usize, a: usize, b: usize) {
        for row in row0..self.rows {
            self.row_mut(row).swap(a, b);
        }
    }

    fn negate_column(&mut self, row0: usize, column: usize) {
        for row in row0..self.rows {
            self.row_mut(row)[column].neg_assign();
        }
    }

    pub(crate) fn column_submul(&mut self, row0: usize, dst: usize, src: usize, factor: &Int) {
        for row in row0..self.rows {
            let row = self.row_mut(row);
            let (dst, src) = pair_mut(row, dst, src);
            dst.submul(factor, src);
        }
    }

    fn column_combine(&mut self, dst: usize, a: &Int, src: usize, b: &Int) {
        for row in 0..self.rows {
            let (dst, src) = pair_mut(self.row_mut(row), dst, src);
            *dst = Int::sum_products(a, dst, b, src);
        }
    }

    fn column_scale(&mut self, column: usize, factor: &Int) {
        for row in 0..self.rows {
            self.row_mut(row)[column] *= factor;
        }
    }

    /// The number of leading nonzero columns of a column-echelon matrix
    /// limited to a row prefix, starting at `first_col`.
    pub(crate) fn hermite_first_zero_col(&self, first_col: usize, n_row: usize) -> usize {
        let mut row = 0;
        for col in first_col..self.columns {
            while row < n_row && self.row(row)[col].is_zero() {
                row += 1;
            }
            if row == n_row {
                return col;
            }
        }
        self.columns
    }

    /// M U = H and H Q = M. Avoid constructing transforms that are unneeded.
    pub(crate) fn hermite_left(
        self,
        neg: bool,
        want_u: bool,
        want_q: bool,
        mut tick: impl FnMut(),
    ) -> (Self, Self, Self) {
        self.try_hermite_left(neg, want_u, want_q, || {
            tick();
            Ok::<_, core::convert::Infallible>(())
        })
        .unwrap()
    }

    pub(crate) fn try_hermite_left<E>(
        mut self,
        neg: bool,
        want_u: bool,
        want_q: bool,
        mut tick: impl FnMut() -> Result<(), E>,
    ) -> Result<(Self, Self, Self), E> {
        tick()?;
        let mut u = if want_u {
            Self::identity(self.columns)
        } else {
            Self::zero(0, 0)
        };
        let mut q = if want_q {
            Self::identity(self.columns)
        } else {
            Self::zero(0, 0)
        };
        let mut col = 0;
        for row in 0..self.rows {
            if col == self.columns {
                break;
            }
            tick()?;
            let Some(offset) = seq::abs_min_non_zero(&self.row(row)[col..]) else {
                continue;
            };
            let first = col + offset;
            if first != col {
                self.swap_columns(row, first, col);
                u.swap_columns(0, first, col);
                if want_q {
                    q.swap_rows(first, col);
                }
            }
            if self.row(row)[col] < 0 {
                self.negate_column(row, col);
                u.negate_column(0, col);
                if want_q {
                    seq::neg(q.row_mut(col));
                }
            }

            let mut first = col + 1;
            while let Some(offset) = seq::first_non_zero(&self.row(row)[first..]) {
                tick()?;
                first += offset;
                let mut factor = self.row(row)[first].clone();
                seq::fdiv_q(std::slice::from_mut(&mut factor), &self.row(row)[col]);
                if !factor.is_zero() {
                    self.column_submul(row, first, col, &factor);
                    u.column_submul(0, first, col, &factor);
                    if want_q {
                        let (dst, src) = q.row_pair_mut(col, first);
                        seq::addmul(dst, &factor, src);
                    }
                }
                if self.row(row)[first].is_zero() {
                    first += 1;
                } else {
                    self.swap_columns(row, first, col);
                    u.swap_columns(0, first, col);
                    if want_q {
                        q.swap_rows(first, col);
                    }
                    // The earlier columns are already zero. Keep the scan at
                    // the current nonzero column, as C's `exchange` does.
                }
            }
            for i in 0..col {
                if self.row(row)[i].is_zero() {
                    continue;
                }
                tick()?;
                let mut factor = self.row(row)[i].clone();
                let factor_slice = std::slice::from_mut(&mut factor);
                if neg {
                    seq::cdiv_q(factor_slice, &self.row(row)[col]);
                } else {
                    seq::fdiv_q(factor_slice, &self.row(row)[col]);
                }
                if !factor.is_zero() {
                    self.column_submul(row, i, col, &factor);
                    u.column_submul(0, i, col, &factor);
                    if want_q {
                        let (dst, src) = q.row_pair_mut(col, i);
                        seq::addmul(dst, &factor, src);
                    }
                }
            }
            col += 1;
        }
        Ok((self, u, q))
    }

    /// Match the C right inverse, retaining the null-space columns for
    /// nonsquare full-row-rank matrices.
    pub(crate) fn hermite_right_inverse<E: From<MatrixError>>(
        mut self,
        mut tick: impl FnMut() -> Result<(), E>,
    ) -> Result<Self, E> {
        if self.rows > self.columns {
            return Err(MatrixError::RankDeficient.into());
        }
        let mut inverse = Self::identity(self.columns);
        for row in 0..self.rows {
            tick()?;
            let offset =
                seq::abs_min_non_zero(&self.row(row)[row..]).ok_or(MatrixError::RankDeficient)?;
            let pivot = row + offset;
            self.swap_columns(row, pivot, row);
            inverse.swap_columns(0, pivot, row);
            if self.row(row)[row] < 0 {
                self.negate_column(row, row);
                inverse.negate_column(0, row);
            }
            let mut first = row + 1;
            while let Some(offset) = seq::first_non_zero(&self.row(row)[first..]) {
                tick()?;
                first += offset;
                let mut factor = self.row(row)[first].clone();
                seq::fdiv_q(std::slice::from_mut(&mut factor), &self.row(row)[row]);
                if !factor.is_zero() {
                    self.column_submul(row, first, row, &factor);
                    inverse.column_submul(0, first, row, &factor);
                }
                if self.row(row)[first].is_zero() {
                    first += 1;
                } else {
                    self.swap_columns(row, row, first);
                    inverse.swap_columns(0, row, first);
                }
            }
            for i in 0..row {
                if self.row(row)[i].is_zero() {
                    continue;
                }
                tick()?;
                let pivot = &self.row(row)[row];
                let value = &self.row(row)[i];
                let gcd = pivot.gcd(value);
                let mut a = pivot.div_exact(&gcd);
                let b = value.div_exact(&gcd);
                a.neg_assign();
                self.column_combine(i, &a, row, &b);
                inverse.column_combine(i, &a, row, &b);
            }
        }

        let scale = self.diagonal_lcm(&mut tick)?;
        if scale.is_zero() {
            return Err(MatrixError::Singular.into());
        }
        for row in 0..self.rows {
            tick()?;
            let factor = scale.div_exact(&self.row(row)[row]);
            if factor != 1 {
                inverse.column_scale(row, &factor);
            }
        }
        Ok(inverse)
    }

    fn diagonal_lcm<E>(&self, mut tick: impl FnMut() -> Result<(), E>) -> Result<Int, E> {
        if self.rows == 0 {
            return Ok(Int::one());
        }
        let mut lcm = self.row(0)[0].abs();
        for row in 1..self.rows {
            tick()?;
            lcm = lcm.lcm(&self.row(row)[row]);
        }
        Ok(lcm)
    }

    /// Solve A X = d B via fraction-free row operations on A and B together.
    /// The positive scale d is the LCM of the final diagonal of A; it is
    /// independent of B. This is precisely `isl_mat_inverse_product`.
    pub(crate) fn inverse_product(
        self,
        right: Self,
        mut tick: impl FnMut(),
    ) -> Result<Self, MatrixError> {
        self.try_inverse_product(right, || {
            tick();
            Ok::<_, MatrixError>(())
        })
    }

    pub(crate) fn try_inverse_product<E: From<MatrixError>>(
        mut self,
        mut right: Self,
        mut tick: impl FnMut() -> Result<(), E>,
    ) -> Result<Self, E> {
        assert_eq!(
            self.rows, self.columns,
            "matrix inverse product requires a square left matrix"
        );
        assert_eq!(self.rows, right.rows, "row mismatch");
        tick()?;
        for row in 0..self.rows {
            tick()?;
            let pivot = (row..self.rows)
                .filter(|&i| !self.row(i)[row].is_zero())
                .min_by(|&a, &b| self.row(a)[row].cmp_abs(&self.row(b)[row]))
                .ok_or(MatrixError::Singular)?;
            self.swap_rows(pivot, row);
            right.swap_rows(pivot, row);
            if self.row(row)[row] < 0 {
                seq::neg(&mut self.row_mut(row)[row..]);
                seq::neg(right.row_mut(row));
            }
            let mut first = row + 1;
            while let Some(i) = (first..self.rows).find(|&i| !self.row(i)[row].is_zero()) {
                tick()?;
                first = i;
                let mut factor = self.row(first)[row].clone();
                seq::fdiv_q(std::slice::from_mut(&mut factor), &self.row(row)[row]);
                let (dst, src) = self.row_pair_mut(first, row);
                seq::submul(&mut dst[row..], &factor, &src[row..]);
                let (dst, src) = right.row_pair_mut(first, row);
                seq::submul(dst, &factor, src);
                if self.row(first)[row].is_zero() {
                    first += 1;
                } else {
                    self.swap_rows(first, row);
                    right.swap_rows(first, row);
                }
            }
            for i in 0..row {
                if self.row(i)[row].is_zero() {
                    continue;
                }
                tick()?;
                let pivot = &self.row(row)[row];
                let value = &self.row(i)[row];
                let gcd = pivot.gcd(value);
                let a = pivot.div_exact(&gcd);
                let mut b = value.div_exact(&gcd);
                b.neg_assign();
                let (dst, src) = self.row_pair_mut(i, row);
                seq::combine(&mut dst[i..], &a, &src[i..], &b);
                let (dst, src) = right.row_pair_mut(i, row);
                seq::combine(dst, &a, src, &b);
            }
        }
        let scale = self.diagonal_lcm(&mut tick)?;
        if scale.is_zero() {
            return Err(MatrixError::Singular.into());
        }
        for row in 0..self.rows {
            let factor = scale.div_exact(&self.row(row)[row]);
            if factor != 1 {
                seq::scale(right.row_mut(row), &factor);
            }
        }
        Ok(right)
    }

    pub(crate) fn unimodular_complete(
        self,
        rows: usize,
        mut tick: impl FnMut(),
    ) -> Result<Self, MatrixError> {
        self.try_unimodular_complete(rows, || {
            tick();
            Ok::<_, MatrixError>(())
        })
    }

    pub(crate) fn try_unimodular_complete<E: From<MatrixError>>(
        mut self,
        rows: usize,
        mut tick: impl FnMut() -> Result<(), E>,
    ) -> Result<Self, E> {
        assert_eq!(
            self.rows, self.columns,
            "unimodular_complete requires square matrix"
        );
        assert!(rows <= self.rows, "row count exceeds matrix size");
        tick()?;
        let prefix = self.submatrix(0..rows, 0..self.columns).to_owned();
        let (h, _, q) = prefix.try_hermite_left(false, false, true, &mut tick)?;
        if h.hermite_first_zero_col(0, rows) < rows {
            return Err(MatrixError::RankDeficient.into());
        }
        if (0..rows).any(|r| h.row(r)[r] != 1) {
            return Err(MatrixError::NonPrimitive.into());
        }
        for row in rows..self.rows {
            seq::cpy(self.row_mut(row), q.row(row));
        }
        Ok(self)
    }

    pub(crate) fn right_kernel(self, tick: impl FnMut()) -> Self {
        let (h, u, _) = self.hermite_left(false, true, false, tick);
        let rank = h.hermite_first_zero_col(0, h.rows);
        u.submatrix(0..u.rows, rank..u.columns).to_owned()
    }
}

/// Borrowed rectangular window, including noncontiguous rows.
pub(crate) struct RawMatView<'a> {
    matrix: &'a RawMat,
    rows: Range<usize>,
    columns: Range<usize>,
}

impl RawMatView<'_> {
    pub(crate) fn row(&self, row: usize) -> &[Int] {
        assert!(row < self.rows.len());
        &self.matrix.row(self.rows.start + row)[self.columns.clone()]
    }

    pub(crate) fn to_owned(&self) -> RawMat {
        let mut result = RawMat::zero(self.rows.len(), self.columns.len());
        for row in 0..self.rows.len() {
            seq::cpy(result.row_mut(row), self.row(row));
        }
        result
    }
}

fn pair_mut<T>(values: &mut [T], first: usize, second: usize) -> (&mut T, &mut T) {
    assert_ne!(first, second);
    let low = first.min(second);
    let high = first.max(second);
    let (before, after) = values.split_at_mut(high);
    let pair = (&mut before[low], &mut after[0]);
    if first < second {
        pair
    } else {
        (pair.1, pair.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ints(values: &[i64]) -> Vec<Int> {
        values.iter().copied().map(Int::from_i64).collect()
    }

    #[test]
    fn strided_rows_and_borrowed_coefficient_transform_match_c() {
        let mut matrix = RawMat::with_stride(2, 3, 5);
        seq::cpy(matrix.row_mut(0), &ints(&[10, 1, 2]));
        seq::cpy(matrix.row_mut(1), &ints(&[20, 3, 4]));
        {
            let (one, zero) = matrix.row_pair_mut(1, 0);
            assert_eq!(one, &ints(&[20, 3, 4]));
            assert_eq!(zero, &ints(&[10, 1, 2]));
            one[0] = Int::from_i64(21);
            zero[0] = Int::from_i64(11);
        }
        matrix.swap_rows(0, 1);
        assert_eq!(matrix.row(0), &ints(&[21, 3, 4]));
        assert_eq!(matrix.row(1), &ints(&[11, 1, 2]));
        matrix.swap_rows(0, 1);
        matrix.row_mut(0)[0] = Int::from_i64(10);
        matrix.row_mut(1)[0] = Int::from_i64(20);
        let window = matrix.submatrix(0..2, 1..3);
        assert_eq!(window.row(0), &ints(&[1, 2]));
        assert_eq!(window.row(1), &ints(&[3, 4]));

        let transform = RawMat::from_packed(2, 3, ints(&[2, -1, 4, 3, 0, 5]));
        matrix.sub_transform(1, &transform);
        let (rows, columns, result) = matrix.into_packed();
        assert_eq!((rows, columns), (2, 4));
        assert_eq!(result, ints(&[10, 8, -1, 14, 20, 18, -3, 32]));
    }

    #[test]
    fn zero_width_rows_are_independent_and_keep_shape() {
        let mut matrix = RawMat::with_stride(4, 0, 3);
        let (a, b) = matrix.row_pair_mut(3, 0);
        assert!(a.is_empty() && b.is_empty());
        matrix.swap_rows(0, 3);
        let (rows, columns, values) = matrix.submatrix(1..4, 0..0).to_owned().into_packed();
        assert_eq!((rows, columns), (3, 0));
        assert_eq!(values, Vec::<Int>::new());
    }
}
