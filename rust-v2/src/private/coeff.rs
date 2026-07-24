//! Canonical contiguous exact-coefficient storage.

use std::ops::Range;

use super::int::Integer;

/// The sole dense exact-integer storage used by coefficient owners.
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct DenseMatrix {
    rows: usize,
    cols: usize,
    data: Vec<Integer>,
}

impl DenseMatrix {
    pub(crate) fn zero(rows: usize, cols: usize) -> Self {
        let len = rows
            .checked_mul(cols)
            .expect("matrix dimensions overflow addressable storage");
        Self {
            rows,
            cols,
            data: vec![Integer::zero(); len],
        }
    }

    pub(crate) fn from_data(rows: usize, cols: usize, data: Vec<Integer>) -> Self {
        assert_eq!(
            rows.checked_mul(cols),
            Some(data.len()),
            "matrix shape does not match initialized data"
        );
        Self { rows, cols, data }
    }

    pub(crate) fn rows(&self) -> usize {
        self.rows
    }

    pub(crate) fn cols(&self) -> usize {
        self.cols
    }

    pub(crate) fn data(&self) -> &[Integer] {
        &self.data
    }

    pub(crate) fn data_mut(&mut self) -> &mut [Integer] {
        &mut self.data
    }

    pub(crate) fn row(&self, row: usize) -> &[Integer] {
        let range = self.row_range(row);
        &self.data[range]
    }

    pub(crate) fn row_mut(&mut self, row: usize) -> &mut [Integer] {
        let range = self.row_range(row);
        &mut self.data[range]
    }

    pub(crate) fn element(&self, row: usize, col: usize) -> &Integer {
        let index = self.index(row, col);
        &self.data[index]
    }

    pub(crate) fn element_mut(&mut self, row: usize, col: usize) -> &mut Integer {
        let index = self.index(row, col);
        &mut self.data[index]
    }

    pub(crate) fn set_element(&mut self, row: usize, col: usize, value: &Integer) {
        self.element_mut(row, col).assign(value);
    }

    pub(crate) fn swap_rows(&mut self, a: usize, b: usize) {
        assert!(
            a < self.rows && b < self.rows,
            "matrix row is out of bounds"
        );
        if a == b {
            return;
        }
        for col in 0..self.cols {
            let a = self.index(a, col);
            let b = self.index(b, col);
            self.data.swap(a, b);
        }
    }

    pub(crate) fn swap_cols(&mut self, a: usize, b: usize) {
        assert!(
            a < self.cols && b < self.cols,
            "matrix column is out of bounds"
        );
        if a == b {
            return;
        }
        for row in 0..self.rows {
            let a = self.index(row, a);
            let b = self.index(row, b);
            self.data.swap(a, b);
        }
    }

    pub(crate) fn insert_zero_rows(&mut self, pos: usize, n: usize) {
        assert!(pos <= self.rows, "matrix row position is out of bounds");
        if n == 0 {
            return;
        }
        let added = n
            .checked_mul(self.cols)
            .expect("matrix dimensions overflow addressable storage");
        let index = pos * self.cols;
        self.data
            .splice(index..index, std::iter::repeat_n(Integer::zero(), added));
        self.rows = self.rows.checked_add(n).expect("matrix row count overflow");
        self.validate();
    }

    pub(crate) fn insert_zero_cols(&mut self, pos: usize, n: usize) {
        assert!(pos <= self.cols, "matrix column position is out of bounds");
        if n == 0 {
            return;
        }
        let new_cols = self
            .cols
            .checked_add(n)
            .expect("matrix column count overflow");
        let mut data = Vec::with_capacity(
            self.rows
                .checked_mul(new_cols)
                .expect("matrix dimensions overflow addressable storage"),
        );
        for row in 0..self.rows {
            data.extend_from_slice(&self.row(row)[..pos]);
            data.extend(std::iter::repeat_n(Integer::zero(), n));
            data.extend_from_slice(&self.row(row)[pos..]);
        }
        self.cols = new_cols;
        self.data = data;
        self.validate();
    }

    pub(crate) fn drop_rows(&mut self, range: Range<usize>) {
        assert!(
            range.start <= range.end && range.end <= self.rows,
            "matrix row range is out of bounds"
        );
        if range.is_empty() {
            return;
        }
        self.data
            .drain(range.start * self.cols..range.end * self.cols);
        self.rows -= range.len();
        self.validate();
    }

    pub(crate) fn drop_cols(&mut self, range: Range<usize>) {
        assert!(
            range.start <= range.end && range.end <= self.cols,
            "matrix column range is out of bounds"
        );
        if range.is_empty() {
            return;
        }
        let new_cols = self.cols - range.len();
        let mut data = Vec::with_capacity(self.rows * new_cols);
        for row in 0..self.rows {
            data.extend_from_slice(&self.row(row)[..range.start]);
            data.extend_from_slice(&self.row(row)[range.end..]);
        }
        self.cols = new_cols;
        self.data = data;
        self.validate();
    }

    pub(crate) fn push_row(&mut self, row: &[Integer]) {
        assert_eq!(row.len(), self.cols, "appended matrix row has wrong width");
        self.data.extend_from_slice(row);
        self.rows = self.rows.checked_add(1).expect("matrix row count overflow");
        self.validate();
    }

    pub(crate) fn retain_rows(&mut self, mut keep: impl FnMut(&[Integer]) -> bool) {
        let cols = self.cols;
        let mut data = Vec::with_capacity(self.data.len());
        for row in 0..self.rows {
            let values = self.row(row);
            if keep(values) {
                data.extend_from_slice(values);
            }
        }
        self.rows = if cols == 0 { 0 } else { data.len() / cols };
        self.data = data;
        self.validate();
    }

    pub(crate) fn sort_rows_by(
        &mut self,
        mut compare: impl FnMut(&[Integer], &[Integer]) -> std::cmp::Ordering,
    ) {
        let mut order = (0..self.rows).collect::<Vec<_>>();
        order.sort_by(|&left, &right| compare(self.row(left), self.row(right)));
        if order.iter().copied().eq(0..self.rows) {
            return;
        }
        let mut data = Vec::with_capacity(self.data.len());
        for row in order {
            data.extend_from_slice(self.row(row));
        }
        self.data = data;
        self.validate();
    }

    pub(crate) fn move_cols(&mut self, dst: usize, src: Range<usize>) {
        assert!(
            src.start <= src.end && src.end <= self.cols,
            "source column range is out of bounds"
        );
        assert!(
            dst.checked_add(src.len())
                .is_some_and(|end| end <= self.cols),
            "destination column range is out of bounds"
        );
        if src.is_empty() || dst == src.start {
            return;
        }
        let mut data = Vec::with_capacity(self.data.len());
        for row in 0..self.rows {
            let source = self.row(row);
            append_moved(&mut data, source, dst, src.clone());
        }
        self.data = data;
        self.validate();
    }

    pub(crate) fn transpose(&self) -> Self {
        let mut result = Self::zero(self.cols, self.rows);
        for row in 0..self.rows {
            for col in 0..self.cols {
                result.set_element(col, row, self.element(row, col));
            }
        }
        result
    }

    pub(crate) fn into_data(self) -> Vec<Integer> {
        self.data
    }

    fn index(&self, row: usize, col: usize) -> usize {
        assert!(row < self.rows, "matrix row is out of bounds");
        assert!(col < self.cols, "matrix column is out of bounds");
        row * self.cols + col
    }

    fn row_range(&self, row: usize) -> Range<usize> {
        assert!(row < self.rows, "matrix row is out of bounds");
        row * self.cols..(row + 1) * self.cols
    }

    fn validate(&self) {
        assert_eq!(
            self.rows.checked_mul(self.cols),
            Some(self.data.len()),
            "matrix shape does not match initialized data"
        );
    }
}

fn append_moved(
    destination: &mut Vec<Integer>,
    source: &[Integer],
    dst: usize,
    moved: Range<usize>,
) {
    if dst < moved.start {
        destination.extend_from_slice(&source[..dst]);
        destination.extend_from_slice(&source[moved.clone()]);
        destination.extend_from_slice(&source[dst..moved.start]);
        destination.extend_from_slice(&source[moved.end..]);
    } else {
        destination.extend_from_slice(&source[..moved.start]);
        destination.extend_from_slice(&source[moved.end..dst + moved.len()]);
        destination.extend_from_slice(&source[moved.clone()]);
        destination.extend_from_slice(&source[dst + moved.len()..]);
    }
}

/// Checked offsets for the canonical coefficient and local-division rows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CoefficientLayout {
    parameters: usize,
    input_or_set: usize,
    output: usize,
    divisions: usize,
}

impl CoefficientLayout {
    pub(crate) fn set(parameters: usize, set: usize, divisions: usize) -> Self {
        Self::new(parameters, set, 0, divisions)
    }

    pub(crate) fn map(parameters: usize, input: usize, output: usize, divisions: usize) -> Self {
        Self::new(parameters, input, output, divisions)
    }

    pub(crate) fn affine_domain(parameters: usize, input: usize, divisions: usize) -> Self {
        Self::new(parameters, input, 0, divisions)
    }

    pub(crate) fn parameters(&self) -> Range<usize> {
        1..1 + self.parameters
    }

    pub(crate) fn input_or_set(&self) -> Range<usize> {
        let start = self.parameters().end;
        start..start + self.input_or_set
    }

    pub(crate) fn output(&self) -> Range<usize> {
        let start = self.input_or_set().end;
        start..start + self.output
    }

    pub(crate) fn divisions(&self) -> Range<usize> {
        let start = self.output().end;
        start..start + self.divisions
    }

    pub(crate) fn constraint_cols(&self) -> usize {
        self.divisions().end
    }

    pub(crate) fn division_cols(&self) -> usize {
        self.constraint_cols()
            .checked_add(1)
            .expect("division row width overflow")
    }

    pub(crate) fn division_denominator(&self) -> usize {
        0
    }

    pub(crate) fn division_constant(&self) -> usize {
        1
    }

    pub(crate) fn division_parameters(&self) -> Range<usize> {
        shift(self.parameters(), 1)
    }

    pub(crate) fn division_input_or_set(&self) -> Range<usize> {
        shift(self.input_or_set(), 1)
    }

    pub(crate) fn division_output(&self) -> Range<usize> {
        shift(self.output(), 1)
    }

    pub(crate) fn division_divisions(&self) -> Range<usize> {
        shift(self.divisions(), 1)
    }

    pub(crate) fn parameter_count(&self) -> usize {
        self.parameters
    }

    pub(crate) fn input_or_set_count(&self) -> usize {
        self.input_or_set
    }

    pub(crate) fn output_count(&self) -> usize {
        self.output
    }

    pub(crate) fn division_count(&self) -> usize {
        self.divisions
    }

    fn new(parameters: usize, input_or_set: usize, output: usize, divisions: usize) -> Self {
        let result = Self {
            parameters,
            input_or_set,
            output,
            divisions,
        };
        let _ = result.division_cols();
        result
    }
}

fn shift(range: Range<usize>, amount: usize) -> Range<usize> {
    range.start + amount..range.end + amount
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_shape_edits_preserve_row_major_rectangular_storage() {
        let values = (1_i64..=6).map(Integer::from).collect();
        let mut matrix = DenseMatrix::from_data(2, 3, values);
        matrix.insert_zero_cols(1, 1);
        matrix.insert_zero_rows(1, 1);
        matrix.drop_cols(2..3);
        matrix.drop_rows(1..2);
        matrix.move_cols(0, 1..2);
        assert_eq!(
            matrix
                .data()
                .iter()
                .map(Integer::to_i64)
                .collect::<Vec<_>>(),
            [Some(0), Some(1), Some(3), Some(0), Some(4), Some(6)]
        );
        assert_eq!(matrix.transpose().rows(), 3);
        assert_eq!(matrix.transpose().cols(), 2);
    }

    #[test]
    fn coefficient_layout_fixes_constraint_and_division_offsets() {
        let layout = CoefficientLayout::map(2, 3, 4, 5);
        assert_eq!(layout.parameters(), 1..3);
        assert_eq!(layout.input_or_set(), 3..6);
        assert_eq!(layout.output(), 6..10);
        assert_eq!(layout.divisions(), 10..15);
        assert_eq!(layout.constraint_cols(), 15);
        assert_eq!(layout.division_denominator(), 0);
        assert_eq!(layout.division_constant(), 1);
        assert_eq!(layout.division_parameters(), 2..4);
        assert_eq!(layout.division_input_or_set(), 4..7);
        assert_eq!(layout.division_output(), 7..11);
        assert_eq!(layout.division_divisions(), 11..16);
        assert_eq!(layout.division_cols(), 16);
    }
}
