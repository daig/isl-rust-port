use rug::Integer;
use rug::ops::DivRounding;
use std::cmp::Ordering;
use std::ops::{Index, IndexMut};

pub(crate) fn gcd_slice(values: &[Integer]) -> Integer {
    let Some(first) = values
        .iter()
        .filter(|value| **value != 0)
        .min_by(|left, right| (*left).clone().abs().cmp(&(*right).clone().abs()))
    else {
        return Integer::from(0);
    };
    let mut gcd = first.clone().abs();
    if gcd == 1 {
        return gcd;
    }
    for value in values {
        if value == &0 || std::ptr::eq(value, first) {
            continue;
        }
        gcd.gcd_mut(value);
        if gcd == 1 {
            break;
        }
    }
    gcd
}

#[cfg(test)]
pub(crate) fn lcm_slice(values: &[Integer]) -> Integer {
    let Some(first) = values.first() else {
        return Integer::from(1);
    };
    let mut lcm = first.clone();
    for value in &values[1..] {
        lcm.lcm_mut(value);
    }
    lcm
}

pub(crate) fn normalize_seq(values: &mut [Integer]) {
    let gcd = gcd_slice(values);
    if gcd == 0 || gcd == 1 {
        return;
    }
    for value in values {
        *value /= &gcd;
    }
}

/// Normalize an isl local-division row
/// `[denominator, constant, coefficients...]`.
///
/// The gcd excludes the constant because
/// `floor((constant + gcd * terms) / (gcd * denominator))` requires the
/// constant to be rounded down when the common factor is removed.
pub(crate) fn normalize_division_row(values: &mut [Integer]) {
    assert!(values.len() >= 2, "local division row is too short");
    let mut gcd = values[0].clone();
    for coefficient in &values[2..] {
        gcd.gcd_mut(coefficient);
    }
    if gcd <= 1 {
        return;
    }
    values[1] = values[1].clone().div_floor(gcd.clone());
    values[0] /= &gcd;
    for coefficient in &mut values[2..] {
        *coefficient /= &gcd;
    }
}

pub(crate) fn negate_seq(values: &mut [Integer]) {
    for value in values {
        *value = -value.clone();
    }
}

/// Eliminate `dst[position]` using `source`, exactly as `isl_seq_elim`.
///
/// Returns the positive factor by which `dst` was multiplied.
pub(crate) fn eliminate_seq(dst: &mut [Integer], source: &[Integer], position: usize) -> Integer {
    assert_eq!(dst.len(), source.len(), "sequence lengths do not match");
    assert!(position < dst.len(), "elimination position out of bounds");
    if dst[position] == 0 {
        return Integer::from(1);
    }
    assert_ne!(
        source[position], 0,
        "eliminating source coefficient is zero"
    );

    let gcd = source[position].clone().gcd(&dst[position]);
    let mut source_factor = dst[position].clone() / &gcd;
    if source[position] > 0 {
        source_factor = -source_factor;
    }
    let dst_factor = (source[position].clone() / gcd).abs();
    for index in 0..dst.len() {
        let mut value = dst[index].clone();
        value *= &dst_factor;
        let mut source_value = source[index].clone();
        source_value *= &source_factor;
        value += source_value;
        dst[index] = value;
    }
    debug_assert_eq!(dst[position], 0);
    dst_factor
}

pub(crate) fn inner_product(left: &[Integer], right: &[Integer]) -> Integer {
    assert_eq!(left.len(), right.len(), "sequence lengths do not match");
    let mut result = Integer::from(0);
    for (left, right) in left.iter().zip(right) {
        let mut term = left.clone();
        term *= right;
        result += term;
    }
    result
}

pub(crate) fn first_non_zero(values: &[Integer]) -> Option<usize> {
    values.iter().position(|value| value != &0)
}

pub(crate) fn last_non_zero(values: &[Integer]) -> Option<usize> {
    values.iter().rposition(|value| value != &0)
}

pub(crate) fn abs_min_non_zero(values: &[Integer]) -> Option<usize> {
    values
        .iter()
        .enumerate()
        .filter(|(_, value)| *value != &0)
        .min_by(|(_, left), (_, right)| (*left).clone().abs().cmp(&(*right).clone().abs()))
        .map(|(position, _)| position)
}

pub(crate) fn compare_seq(left: &[Integer], right: &[Integer]) -> Ordering {
    assert_eq!(left.len(), right.len(), "sequence lengths do not match");
    left.cmp(right)
}

/// Substitute the affine row `substitution` for the variable at `position`.
/// Rows use isl's affine layout: denominator, constant, then coefficients.
#[cfg(test)]
pub(crate) fn substitute_seq(
    expression: &mut [Integer],
    position: usize,
    substitution: &[Integer],
) {
    assert!(
        substitution.len() <= expression.len(),
        "substitution row is too long"
    );
    let coefficient_position = 1 + position;
    assert!(
        coefficient_position < expression.len(),
        "substitution position out of bounds"
    );
    assert_ne!(substitution[0], 0, "substitution denominator is zero");

    let coefficient = std::mem::replace(&mut expression[coefficient_position], Integer::from(0));
    for index in 1..substitution.len() {
        let mut value = expression[index].clone();
        value *= &substitution[0];
        let mut term = substitution[index].clone();
        term *= &coefficient;
        value += term;
        expression[index] = value;
    }
    for value in &mut expression[substitution.len()..] {
        *value *= &substitution[0];
    }
    expression[0] *= &substitution[0];
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct IntVec {
    values: Vec<Integer>,
}

impl IntVec {
    pub(crate) fn from_values(values: impl IntoIterator<Item = Integer>) -> Self {
        Self {
            values: values.into_iter().collect(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.values.len()
    }

    pub(crate) fn as_slice(&self) -> &[Integer] {
        &self.values
    }

    #[cfg(test)]
    pub(crate) fn expand(
        &mut self,
        position: usize,
        count: usize,
        expansion: &[usize],
        expanded: usize,
    ) {
        assert_eq!(
            count,
            expansion.len(),
            "expansion map length does not match"
        );
        assert!(expanded >= count, "expansion cannot contract a vector");
        assert!(
            position + count <= self.len(),
            "expansion range out of bounds"
        );
        assert!(
            expansion.windows(2).all(|pair| pair[0] < pair[1])
                && expansion.last().is_none_or(|last| *last < expanded),
            "expansion positions must be strictly increasing and in range"
        );
        let old = self.values[position..position + count].to_vec();
        self.values.splice(
            position..position + count,
            (0..expanded).map(|target| {
                expansion
                    .iter()
                    .position(|source| *source == target)
                    .map_or_else(|| Integer::from(0), |source| old[source].clone())
            }),
        );
    }
}

impl Index<usize> for IntVec {
    type Output = Integer;

    fn index(&self, index: usize) -> &Self::Output {
        &self.values[index]
    }
}

impl IndexMut<usize> for IntVec {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        &mut self.values[index]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct IntMatrix {
    rows: usize,
    columns: usize,
    values: Vec<Integer>,
}

impl IntMatrix {
    pub(crate) fn zero(rows: usize, columns: usize) -> Self {
        Self {
            rows,
            columns,
            values: vec![
                Integer::from(0);
                rows.checked_mul(columns).expect("matrix size overflow")
            ],
        }
    }

    pub(crate) fn diagonal(size: usize, value: Integer) -> Self {
        let mut matrix = Self::zero(size, size);
        for position in 0..size {
            matrix[(position, position)] = value.clone();
        }
        matrix
    }

    pub(crate) fn identity(size: usize) -> Self {
        Self::diagonal(size, Integer::from(1))
    }

    pub(crate) fn from_rows(rows: impl IntoIterator<Item = Vec<Integer>>) -> Self {
        let rows = rows.into_iter().collect::<Vec<_>>();
        let columns = rows.first().map_or(0, Vec::len);
        assert!(
            rows.iter().all(|row| row.len() == columns),
            "matrix rows have different lengths"
        );
        let row_count = rows.len();
        Self {
            rows: row_count,
            columns,
            values: rows.into_iter().flatten().collect(),
        }
    }

    pub(crate) fn rows(&self) -> usize {
        self.rows
    }

    pub(crate) fn columns(&self) -> usize {
        self.columns
    }

    pub(crate) fn row(&self, row: usize) -> &[Integer] {
        assert!(row < self.rows, "matrix row out of bounds");
        let start = row * self.columns;
        &self.values[start..start + self.columns]
    }

    pub(crate) fn row_mut(&mut self, row: usize) -> &mut [Integer] {
        assert!(row < self.rows, "matrix row out of bounds");
        let start = row * self.columns;
        &mut self.values[start..start + self.columns]
    }

    pub(crate) fn submatrix(
        &self,
        first_row: usize,
        rows: usize,
        first_column: usize,
        columns: usize,
    ) -> Self {
        assert!(
            first_row + rows <= self.rows,
            "matrix row range out of bounds"
        );
        assert!(
            first_column + columns <= self.columns,
            "matrix column range out of bounds"
        );
        let mut result = Self::zero(rows, columns);
        for row in 0..rows {
            for column in 0..columns {
                result[(row, column)] = self[(first_row + row, first_column + column)].clone();
            }
        }
        result
    }

    #[cfg(test)]
    pub(crate) fn product(&self, other: &Self) -> Self {
        assert_eq!(self.columns, other.rows, "matrix dimensions do not compose");
        let mut result = Self::zero(self.rows, other.columns);
        for row in 0..self.rows {
            for column in 0..other.columns {
                let mut value = Integer::from(0);
                for inner in 0..self.columns {
                    let mut term = self[(row, inner)].clone();
                    term *= &other[(inner, column)];
                    value += term;
                }
                result[(row, column)] = value;
            }
        }
        result
    }

    pub(crate) fn multiply_vec(&self, vector: &IntVec) -> IntVec {
        assert_eq!(
            self.columns,
            vector.len(),
            "matrix and vector dimensions do not compose"
        );
        IntVec::from_values(
            (0..self.rows).map(|row| inner_product(self.row(row), vector.as_slice())),
        )
    }

    pub(crate) fn swap_rows(&mut self, left: usize, right: usize) {
        assert!(
            left < self.rows && right < self.rows,
            "matrix row out of bounds"
        );
        if left == right {
            return;
        }
        for column in 0..self.columns {
            let left_offset = left * self.columns + column;
            let right_offset = right * self.columns + column;
            self.values.swap(left_offset, right_offset);
        }
    }

    pub(crate) fn swap_columns(&mut self, left: usize, right: usize) {
        assert!(
            left < self.columns && right < self.columns,
            "matrix column out of bounds"
        );
        if left == right {
            return;
        }
        for row in 0..self.rows {
            let left_offset = row * self.columns + left;
            let right_offset = row * self.columns + right;
            self.values.swap(left_offset, right_offset);
        }
    }
    pub(crate) fn reorder_columns(&mut self, order: &[usize]) {
        assert_eq!(
            order.len(),
            self.columns,
            "column permutation has wrong length"
        );
        let mut seen = vec![false; self.columns];
        for &column in order {
            assert!(column < self.columns, "column permutation is out of bounds");
            assert!(!seen[column], "column permutation contains duplicates");
            seen[column] = true;
        }
        let mut values = Vec::with_capacity(self.values.len());
        for row in 0..self.rows {
            for &column in order {
                values.push(self[(row, column)].clone());
            }
        }
        self.values = values;
    }

    fn swap_columns_from(&mut self, first_row: usize, left: usize, right: usize) {
        assert!(first_row <= self.rows, "matrix row out of bounds");
        assert!(
            left < self.columns && right < self.columns,
            "matrix column out of bounds"
        );
        for row in first_row..self.rows {
            let left_offset = row * self.columns + left;
            let right_offset = row * self.columns + right;
            self.values.swap(left_offset, right_offset);
        }
    }

    pub(crate) fn negate_row(&mut self, row: usize) {
        negate_seq(self.row_mut(row));
    }

    pub(crate) fn negate_column(&mut self, column: usize) {
        assert!(column < self.columns, "matrix column out of bounds");
        for row in 0..self.rows {
            self[(row, column)] = -self[(row, column)].clone();
        }
    }

    pub(crate) fn drop_rows(&mut self, first: usize, count: usize) {
        assert!(first + count <= self.rows, "matrix row range out of bounds");
        let start = first * self.columns;
        let end = (first + count) * self.columns;
        self.values.drain(start..end);
        self.rows -= count;
    }

    pub(crate) fn drop_columns(&mut self, first: usize, count: usize) {
        assert!(
            first + count <= self.columns,
            "matrix column range out of bounds"
        );
        if count == 0 {
            return;
        }
        let old_columns = self.columns;
        let mut values = Vec::with_capacity(self.rows * (self.columns - count));
        for row in 0..self.rows {
            let start = row * old_columns;
            values.extend_from_slice(&self.values[start..start + first]);
            values.extend_from_slice(&self.values[start + first + count..start + old_columns]);
        }
        self.columns -= count;
        self.values = values;
    }

    pub(crate) fn insert_zero_rows(&mut self, first: usize, count: usize) {
        assert!(first <= self.rows, "matrix row position out of bounds");
        self.values.splice(
            first * self.columns..first * self.columns,
            std::iter::repeat_n(Integer::from(0), count * self.columns),
        );
        self.rows += count;
    }

    pub(crate) fn insert_zero_columns(&mut self, first: usize, count: usize) {
        assert!(
            first <= self.columns,
            "matrix column position out of bounds"
        );
        if count == 0 {
            return;
        }
        let old_columns = self.columns;
        let mut values = Vec::with_capacity(self.rows * (self.columns + count));
        for row in 0..self.rows {
            let start = row * old_columns;
            values.extend_from_slice(&self.values[start..start + first]);
            values.extend(std::iter::repeat_n(Integer::from(0), count));
            values.extend_from_slice(&self.values[start + first..start + old_columns]);
        }
        self.columns += count;
        self.values = values;
    }

    pub(crate) fn concatenate_rows(&self, bottom: &Self) -> Self {
        assert_eq!(
            self.columns, bottom.columns,
            "matrix column counts do not match"
        );
        let mut result = self.clone();
        result.values.extend_from_slice(&bottom.values);
        result.rows += bottom.rows;
        result
    }

    fn exchange_hermite(
        &mut self,
        right_transform: &mut Option<Self>,
        inverse_transform: &mut Option<Self>,
        first_row: usize,
        left: usize,
        right: usize,
    ) {
        self.swap_columns_from(first_row, left, right);
        if let Some(transform) = right_transform {
            transform.swap_columns(left, right);
        }
        if let Some(transform) = inverse_transform {
            transform.swap_rows(left, right);
        }
    }

    fn subtract_hermite(
        &mut self,
        right_transform: &mut Option<Self>,
        inverse_transform: &mut Option<Self>,
        first_row: usize,
        pivot: usize,
        target: usize,
        quotient: &Integer,
    ) {
        for row in first_row..self.rows {
            let mut term = self[(row, pivot)].clone();
            term *= quotient;
            self[(row, target)] -= term;
        }
        if let Some(transform) = right_transform {
            for row in 0..transform.rows {
                let mut term = transform[(row, pivot)].clone();
                term *= quotient;
                transform[(row, target)] -= term;
            }
        }
        if let Some(transform) = inverse_transform {
            for column in 0..transform.columns {
                let mut term = transform[(target, column)].clone();
                term *= quotient;
                transform[(pivot, column)] += term;
            }
        }
    }

    fn oppose_hermite(
        &mut self,
        right_transform: &mut Option<Self>,
        inverse_transform: &mut Option<Self>,
        first_row: usize,
        column: usize,
    ) {
        for row in first_row..self.rows {
            self[(row, column)] = -self[(row, column)].clone();
        }
        if let Some(transform) = right_transform {
            transform.negate_column(column);
        }
        if let Some(transform) = inverse_transform {
            transform.negate_row(column);
        }
    }

    /// Compute the column-style Hermite form used by isl.
    ///
    /// The returned transforms satisfy `original * right == form` and
    /// `original == form * inverse` when requested.
    pub(crate) fn left_hermite(
        mut self,
        negative_remainders: bool,
        compute_right: bool,
        compute_inverse: bool,
    ) -> HermiteDecomposition {
        let mut right = compute_right.then(|| Self::identity(self.columns));
        let mut inverse = compute_inverse.then(|| Self::identity(self.columns));
        let mut column = 0usize;
        for row in 0..self.rows {
            if column == self.columns {
                break;
            }
            let Some(relative_first) = abs_min_non_zero(&self.row(row)[column..]) else {
                continue;
            };
            let first = column + relative_first;
            if first != column {
                self.exchange_hermite(&mut right, &mut inverse, row, first, column);
            }
            if self[(row, column)] < 0 {
                self.oppose_hermite(&mut right, &mut inverse, row, column);
            }
            let mut first = column + 1;
            while first < self.columns {
                let Some(offset) = first_non_zero(&self.row(row)[first..]) else {
                    break;
                };
                first += offset;
                let quotient = self[(row, first)]
                    .clone()
                    .div_floor(self[(row, column)].clone());
                self.subtract_hermite(&mut right, &mut inverse, row, column, first, &quotient);
                if self[(row, first)] != 0 {
                    self.exchange_hermite(&mut right, &mut inverse, row, first, column);
                } else {
                    first += 1;
                }
            }
            for previous in 0..column {
                if self[(row, previous)] == 0 {
                    continue;
                }
                let quotient = if negative_remainders {
                    self[(row, previous)]
                        .clone()
                        .div_ceil(self[(row, column)].clone())
                } else {
                    self[(row, previous)]
                        .clone()
                        .div_floor(self[(row, column)].clone())
                };
                if quotient != 0 {
                    self.subtract_hermite(
                        &mut right,
                        &mut inverse,
                        row,
                        column,
                        previous,
                        &quotient,
                    );
                }
            }
            column += 1;
        }
        HermiteDecomposition {
            form: self,
            right,
            inverse,
        }
    }

    fn first_zero_hermite_column(&self, first_column: usize, row_count: usize) -> usize {
        assert!(
            first_column <= self.columns,
            "matrix column position out of bounds"
        );
        assert!(row_count <= self.rows, "matrix row count out of bounds");
        let mut row = 0;
        for column in first_column..self.columns {
            while row < row_count && self[(row, column)] == 0 {
                row += 1;
            }
            if row == row_count {
                return column;
            }
        }
        self.columns
    }

    pub(crate) fn rank(&self) -> usize {
        let decomposition = self.clone().left_hermite(false, false, false);
        decomposition
            .form
            .first_zero_hermite_column(0, decomposition.form.rows)
    }

    pub(crate) fn right_kernel(self) -> Self {
        let decomposition = self.left_hermite(false, true, false);
        let rank = decomposition
            .form
            .first_zero_hermite_column(0, decomposition.form.rows);
        let transform = decomposition.right.expect("right transform was requested");
        transform.submatrix(0, transform.rows, rank, transform.columns - rank)
    }

    #[cfg(test)]
    pub(crate) fn reverse_gauss(mut self) -> Self {
        let mut last = self.columns.checked_sub(1);
        let mut row = self.rows;
        while row > 0 {
            row -= 1;
            let Some(mut column) = last else {
                break;
            };
            let pivot = loop {
                if let Some(candidate) = (0..=row)
                    .rev()
                    .find(|candidate| self[(*candidate, column)] != 0)
                {
                    break Some(candidate);
                }
                if column == 0 {
                    break None;
                }
                column -= 1;
            };
            let Some(pivot) = pivot else {
                break;
            };
            last = column.checked_sub(1);
            if pivot != row {
                self.swap_rows(pivot, row);
            }
            if self[(row, column)] < 0 {
                self.negate_row(row);
            }
            let source = self.row(row).to_vec();
            for target in 0..self.rows {
                if target == row || self[(target, column)] == 0 {
                    continue;
                }
                eliminate_seq(self.row_mut(target), &source, column);
                normalize_seq(self.row_mut(target));
            }
        }
        if self.columns == 0 {
            self.drop_rows(0, self.rows);
            return self;
        }
        let leading_zero_rows = self
            .values
            .chunks(self.columns.max(1))
            .take_while(|row| row.iter().all(|value| value == &0))
            .count();
        if leading_zero_rows != 0 {
            self.drop_rows(0, leading_zero_rows);
        }
        self
    }
}

impl Index<(usize, usize)> for IntMatrix {
    type Output = Integer;

    fn index(&self, (row, column): (usize, usize)) -> &Self::Output {
        assert!(row < self.rows, "matrix row out of bounds");
        assert!(column < self.columns, "matrix column out of bounds");
        &self.values[row * self.columns + column]
    }
}

impl IndexMut<(usize, usize)> for IntMatrix {
    fn index_mut(&mut self, (row, column): (usize, usize)) -> &mut Self::Output {
        assert!(row < self.rows, "matrix row out of bounds");
        assert!(column < self.columns, "matrix column out of bounds");
        &mut self.values[row * self.columns + column]
    }
}

pub(crate) struct HermiteDecomposition {
    pub(crate) form: IntMatrix,
    pub(crate) right: Option<IntMatrix>,
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) inverse: Option<IntMatrix>,
}

fn expand_div_row(
    destination: &mut IntMatrix,
    destination_row: usize,
    source: &IntMatrix,
    source_row: usize,
    expansion: &[usize],
) {
    let base_columns = source.columns() - source.rows();
    assert_eq!(
        expansion.len(),
        source.rows(),
        "division expansion length does not match"
    );
    for column in 0..base_columns {
        destination[(destination_row, column)] = source[(source_row, column)].clone();
    }
    for column in base_columns..destination.columns() {
        destination[(destination_row, column)] = Integer::from(0);
    }
    for dependency in 0..source_row {
        destination[(destination_row, base_columns + expansion[dependency])] =
            source[(source_row, base_columns + dependency)].clone();
    }
}

fn compare_div_rows(matrix: &IntMatrix, left: usize, right: usize) -> Ordering {
    let left_unknown = matrix[(left, 0)] == 0;
    let right_unknown = matrix[(right, 0)] == 0;
    if left_unknown && right_unknown {
        return left.cmp(&right);
    }
    let left_last = if left_unknown {
        matrix.columns() - matrix.rows() + left
    } else {
        last_non_zero(matrix.row(left)).unwrap_or(0)
    };
    let right_last = if right_unknown {
        matrix.columns() - matrix.rows() + right
    } else {
        last_non_zero(matrix.row(right)).unwrap_or(0)
    };
    left_last
        .cmp(&right_last)
        .then_with(|| compare_seq(matrix.row(left), matrix.row(right)))
}

/// Merge two sorted local-division matrices using isl's stable ordering.
///
/// The returned expansion maps identify the result row corresponding to each
/// input row.
pub(crate) fn merge_div_matrices(
    left: &IntMatrix,
    right: &IntMatrix,
) -> (IntMatrix, Vec<usize>, Vec<usize>) {
    let left_base = left.columns() - left.rows();
    let right_base = right.columns() - right.rows();
    assert_eq!(
        left_base, right_base,
        "local division base dimensions do not match"
    );

    let maximum = left
        .rows()
        .checked_add(right.rows())
        .expect("division count overflow");
    let mut merged = IntMatrix::zero(maximum + 1, left_base + maximum);
    let mut left_expansion = vec![0; left.rows()];
    let mut right_expansion = vec![0; right.rows()];
    let (mut left_row, mut right_row, mut result_row) = (0, 0, 0);

    while left_row < left.rows() && right_row < right.rows() {
        expand_div_row(&mut merged, result_row, left, left_row, &left_expansion);
        expand_div_row(
            &mut merged,
            result_row + 1,
            right,
            right_row,
            &right_expansion,
        );
        match compare_div_rows(&merged, result_row, result_row + 1) {
            Ordering::Equal => {
                left_expansion[left_row] = result_row;
                right_expansion[right_row] = result_row;
                left_row += 1;
                right_row += 1;
            }
            Ordering::Less => {
                left_expansion[left_row] = result_row;
                left_row += 1;
            }
            Ordering::Greater => {
                right_expansion[right_row] = result_row;
                right_row += 1;
                for column in 0..merged.columns() {
                    merged[(result_row, column)] = merged[(result_row + 1, column)].clone();
                }
            }
        }
        result_row += 1;
    }
    while left_row < left.rows() {
        expand_div_row(&mut merged, result_row, left, left_row, &left_expansion);
        left_expansion[left_row] = result_row;
        left_row += 1;
        result_row += 1;
    }
    while right_row < right.rows() {
        expand_div_row(&mut merged, result_row, right, right_row, &right_expansion);
        right_expansion[right_row] = result_row;
        right_row += 1;
        result_row += 1;
    }

    (
        merged.submatrix(0, result_row, 0, left_base + result_row),
        left_expansion,
        right_expansion,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ints(values: &[i32]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    fn matrix(rows: &[&[i32]]) -> IntMatrix {
        IntMatrix::from_rows(rows.iter().map(|row| ints(row)))
    }

    #[test]
    fn sequence_arithmetic_matches_isl_integer_conventions() {
        assert_eq!(gcd_slice(&ints(&[-18, 0, 30])), 6);
        assert_eq!(gcd_slice(&ints(&[0, 0])), 0);
        assert_eq!(lcm_slice(&ints(&[])), 1);
        assert_eq!(lcm_slice(&ints(&[4, 6, 15])), 60);

        let mut values = ints(&[-18, 0, 30]);
        normalize_seq(&mut values);
        assert_eq!(values, ints(&[-3, 0, 5]));

        let mut destination = ints(&[6, 10, 14]);
        let factor = eliminate_seq(&mut destination, &ints(&[4, 8, 2]), 0);
        assert_eq!(factor, 2);
        assert_eq!(destination, ints(&[0, -4, 22]));

        let mut destination = ints(&[6, 10, 14]);
        let factor = eliminate_seq(&mut destination, &ints(&[-4, 8, 2]), 0);
        assert_eq!(factor, 2);
        assert_eq!(destination, ints(&[0, 44, 34]));
    }

    #[test]
    fn affine_sequence_substitution_matches_isl_layout() {
        let mut expression = ints(&[2, 3, 4, 5]);
        substitute_seq(&mut expression, 1, &ints(&[3, 7, 2]));
        assert_eq!(expression, ints(&[6, 37, 8, 15]));
    }

    #[test]
    fn vector_expansion_preserves_selected_positions() {
        let mut vector = IntVec::from_values(ints(&[10, 20, 30, 40]));
        vector.expand(1, 2, &[0, 3], 4);
        assert_eq!(vector.as_slice(), ints(&[10, 20, 0, 0, 30, 40]));
    }

    #[test]
    fn matrix_structural_operations_preserve_shape_and_values() {
        let original = matrix(&[&[1, 2, 3], &[4, 5, 6]]);
        let mut changed = original.clone();
        changed.insert_zero_rows(1, 1);
        changed.insert_zero_columns(2, 2);
        assert_eq!(changed.rows(), 3);
        assert_eq!(changed.columns(), 5);
        assert_eq!(
            changed,
            matrix(&[&[1, 2, 0, 0, 3], &[0, 0, 0, 0, 0], &[4, 5, 0, 0, 6],])
        );
        changed.drop_rows(1, 1);
        changed.drop_columns(2, 2);
        assert_eq!(changed, original);
        assert_eq!(original.submatrix(0, 0, 1, 2), IntMatrix::zero(0, 2));
    }

    #[test]
    fn matrix_product_and_vector_product_are_exact() {
        let left = matrix(&[&[1, 2, 3], &[4, 5, 6]]);
        let right = matrix(&[&[7, 8], &[9, 10], &[11, 12]]);
        assert_eq!(left.product(&right), matrix(&[&[58, 64], &[139, 154]]));
        assert_eq!(
            left.multiply_vec(&IntVec::from_values(ints(&[2, 3, 4]))),
            IntVec::from_values(ints(&[20, 47]))
        );
    }

    #[test]
    fn left_hermite_preserves_both_transform_identities() {
        let original = matrix(&[&[2, 4, 4], &[6, 6, 12]]);
        let decomposition = original.clone().left_hermite(false, true, true);
        let right = decomposition.right.as_ref().unwrap();
        let inverse = decomposition.inverse.as_ref().unwrap();
        assert_eq!(original.product(right), decomposition.form);
        assert_eq!(decomposition.form.product(inverse), original);
        assert_eq!(decomposition.form.rank(), 2);

        for row in 0..decomposition.form.rows() {
            let Some(pivot) = first_non_zero(decomposition.form.row(row)) else {
                continue;
            };
            assert!(decomposition.form[(row, pivot)] > 0);
            for column in 0..pivot {
                assert!(decomposition.form[(row, column)] >= 0);
                assert!(
                    decomposition.form[(row, column)].clone().abs()
                        < decomposition.form[(row, pivot)].clone().abs()
                );
            }
        }
    }

    #[test]
    fn right_kernel_annihilates_matrix_and_has_expected_nullity() {
        let original = matrix(&[&[2, 4, 6], &[1, 2, 3]]);
        let kernel = original.clone().right_kernel();
        assert_eq!(kernel.rows(), 3);
        assert_eq!(kernel.columns(), 2);
        assert_eq!(original.product(&kernel), IntMatrix::zero(2, 2));
    }

    #[test]
    fn reverse_gauss_removes_zero_rows_and_normalizes_signs() {
        let reduced = matrix(&[&[2, 4, 6], &[1, 2, 3], &[0, -3, -6]]).reverse_gauss();
        assert_eq!(reduced.rows(), 2);
        assert_eq!(reduced.rank(), 2);
        for row in 0..reduced.rows() {
            if let Some(position) = last_non_zero(reduced.row(row)) {
                assert!(reduced[(row, position)] > 0);
            }
        }

        assert_eq!(IntMatrix::zero(3, 0).reverse_gauss(), IntMatrix::zero(0, 0));
    }
    #[test]
    fn local_division_merge_deduplicates_and_expands_rows() {
        let left = matrix(&[&[2, 0, 1, 0]]);
        let same = matrix(&[&[2, 0, 1, 0]]);
        let (merged, left_expansion, right_expansion) = merge_div_matrices(&left, &same);
        assert_eq!(merged, left);
        assert_eq!(left_expansion, vec![0]);
        assert_eq!(right_expansion, vec![0]);

        let different = matrix(&[&[2, 1, 1, 0]]);
        let (merged, left_expansion, right_expansion) = merge_div_matrices(&left, &different);
        assert_eq!(merged, matrix(&[&[2, 0, 1, 0, 0], &[2, 1, 1, 0, 0]]));
        assert_eq!(left_expansion, vec![0]);
        assert_eq!(right_expansion, vec![1]);
    }
}
