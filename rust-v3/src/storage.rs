use crate::{Context, Val};
use core::fmt;
use rug::Integer;
use std::ops::Range;
use std::rc::Rc;

#[derive(Clone, Eq, PartialEq)]
pub(crate) struct Int(pub(crate) Integer);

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
    pub fn set(mut self, position: usize, value: i64) -> Self {
        assert!(position < self.len(), "vector position out of bounds");
        crate::cow::make_mut(&mut self.0).values[position] = Int::from_i64(value);
        self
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
            .splice(position..position, std::iter::repeat_n(Int::zero(), count))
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
        let moved = values.drain(source..end).collect::<Vec<_>>();
        let destination = if destination > end {
            destination - count
        } else {
            destination
        };
        values
            .splice(destination..destination, moved)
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
    pub fn set(mut self, row: usize, column: usize, value: i64) -> Self {
        let index = self.index(row, column);
        crate::cow::make_mut(&mut self.0).values[index] = Int::from_i64(value);
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.0.rows == other.0.rows
            && self.0.columns == other.0.columns
            && self.0.values == other.0.values
    }

    #[track_caller]
    fn index(&self, row: usize, column: usize) -> usize {
        assert!(row < self.0.rows, "matrix row out of bounds");
        assert!(column < self.0.columns, "matrix column out of bounds");
        row * self.0.columns + column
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
        let mut replacement = Vec::with_capacity((old_columns + count) * rows);
        for row in self.data.chunks(old_columns) {
            replacement.extend_from_slice(&row[..position]);
            replacement.extend(std::iter::repeat_n(Int::zero(), count));
            replacement.extend_from_slice(&row[position..]);
        }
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
        let mut replacement = Vec::with_capacity((old_columns - count) * rows);
        for row in self.data.chunks(old_columns) {
            replacement.extend_from_slice(&row[..position]);
            replacement.extend_from_slice(&row[end..]);
        }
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
        if count == 0 {
            return;
        }
        if destination == source {
            return;
        }
        if destination == end {
            return;
        }
        let columns = self.columns;
        let mut replacement = Vec::with_capacity(self.data.len());
        for row in self.data.chunks(columns) {
            let mut row = row.to_vec();
            let moved = row.drain(source..end).collect::<Vec<_>>();
            let destination = if destination > end {
                destination - count
            } else {
                destination
            };
            row.splice(destination..destination, moved);
            replacement.extend(row);
        }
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
}
