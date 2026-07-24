//! Dynamic spaces with an ordered environment of integer divisions.

use std::cmp::Ordering;
use std::fmt::{self, Write};
use std::ops::{Bound, Range, RangeBounds};

use crate::private::coeff::{CoefficientLayout, DenseMatrix};
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::int::Integer;
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::{
    Context, Id, IntoIdArg, IntoName, LocalSpaceDim, MapSpace, Space, SpaceDim, SpaceTuple,
};

use super::{PrintedDimNames, write_constraint_space, write_local_space};

/// A dynamic parameter, set, or map space with ordered local-division definitions.
#[must_use]
pub struct LocalSpace {
    handle: CowHandle<LocalSpaceData>,
}

struct LocalSpaceData {
    space: Space,
    divisions: DenseMatrix,
}

impl CloneForWrite for LocalSpaceData {
    fn clone_for_write(&self) -> Self {
        Self {
            space: self.space.clone(),
            divisions: self.divisions.clone(),
        }
    }
}

impl LocalSpace {
    /// Returns the Context retained by the underlying dynamic space.
    pub fn ctx(&self) -> &Context {
        self.data().space.ctx()
    }

    /// Writes the C `isl_local_space_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns an owned clone of the underlying dynamic space.
    pub fn space(&self) -> Space {
        self.data().space.clone()
    }

    /// Returns whether the underlying space is parameter-only.
    pub fn is_params(&self) -> bool {
        self.data().space.is_params()
    }

    /// Returns whether the underlying space is set-shaped.
    pub fn is_set(&self) -> bool {
        self.data().space.is_set()
    }

    /// Returns the selected dimension count.
    pub fn dim(&self, dim: LocalSpaceDim) -> usize {
        if dim == LocalSpaceDim::Div {
            self.data().divisions.rows()
        } else {
            self.data().space.dim(self.space_dim(dim))
        }
    }

    /// Finds the first selected ordinary dimension named `name`.
    pub fn find_dim_by_name(&self, dim: LocalSpaceDim, name: &str) -> Option<usize> {
        if dim == LocalSpaceDim::Div {
            return None;
        }
        self.data()
            .space
            .find_dim_by_name(self.space_dim(dim), name)
    }

    /// Returns the selected ordinary dimension identifier, when present.
    pub fn dim_id(&self, dim: LocalSpaceDim, pos: usize) -> Option<Id> {
        self.data().space.dim_id(self.metadata_dim(dim), pos)
    }

    /// Returns the selected ordinary dimension name, when present.
    pub fn dim_name(&self, dim: LocalSpaceDim, pos: usize) -> Option<&str> {
        self.data().space.dim_name(self.metadata_dim(dim), pos)
    }

    /// Returns whether the selected ordinary dimension has an identifier.
    pub fn has_dim_id(&self, dim: LocalSpaceDim, pos: usize) -> bool {
        self.data().space.has_dim_id(self.metadata_dim(dim), pos)
    }

    /// Returns whether the selected ordinary dimension has a name.
    pub fn has_dim_name(&self, dim: LocalSpaceDim, pos: usize) -> bool {
        self.data().space.has_dim_name(self.metadata_dim(dim), pos)
    }

    /// Replaces one ordinary dimension identifier.
    pub fn set_dim_id<'a>(
        mut self,
        dim: LocalSpaceDim,
        pos: usize,
        id: impl IntoIdArg<'a>,
    ) -> LocalSpace {
        let dim = self.metadata_dim(dim);
        let space = self.data().space.clone().set_dim_id(dim, pos, id);
        self.handle.make_mut().space = space;
        self
    }

    /// Replaces one ordinary dimension name.
    pub fn set_dim_name<'a>(
        mut self,
        dim: LocalSpaceDim,
        pos: usize,
        name: impl IntoName<'a>,
    ) -> LocalSpace {
        let dim = self.metadata_dim(dim);
        let space = self.data().space.clone().set_dim_name(dim, pos, name);
        self.handle.make_mut().space = space;
        self
    }

    /// Replaces a runtime-selected tuple identifier.
    pub fn set_tuple_id<'a>(mut self, tuple: SpaceTuple, id: impl IntoIdArg<'a>) -> LocalSpace {
        let space = self.data().space.clone().set_tuple_id(tuple, id);
        self.handle.make_mut().space = space;
        self
    }

    /// Appends zero-initialized dimensions of the selected kind.
    pub fn add_dims(self, dim: LocalSpaceDim, n: usize) -> LocalSpace {
        let pos = self.dim(dim);
        self.insert_dims(dim, pos, n)
    }

    /// Inserts zero-initialized dimensions before `pos`.
    pub fn insert_dims(mut self, dim: LocalSpaceDim, pos: usize, n: usize) -> LocalSpace {
        let len = self.dim(dim);
        if n == 0 && !self.is_named_or_nested(dim) {
            return self;
        }
        assert!(
            pos <= len,
            "local-space dimension position is out of bounds"
        );

        let column = self.division_column(dim, pos);
        let space = if dim == LocalSpaceDim::Div {
            None
        } else {
            Some(
                self.data()
                    .space
                    .clone()
                    .insert_dims(self.space_dim(dim), pos, n),
            )
        };
        checkpoint_table_edit(self.ctx(), &self.data().divisions, n);

        let data = self.handle.make_mut();
        if dim == LocalSpaceDim::Div {
            data.divisions.insert_zero_rows(pos, n);
        }
        data.divisions.insert_zero_cols(column, n);
        if let Some(space) = space {
            data.space = space;
        }
        validate_data(data);
        self
    }

    /// Removes the selected contiguous dimension range.
    pub fn drop_dims(mut self, dim: LocalSpaceDim, range: impl RangeBounds<usize>) -> LocalSpace {
        let len = self.dim(dim);
        let range = range_bounds(range, len);
        if range.is_empty() && !self.is_named_or_nested(dim) {
            return self;
        }
        assert!(
            range.end <= len,
            "local-space dimension range is out of bounds"
        );

        let columns = self.division_column(dim, range.start)..self.division_column(dim, range.end);
        let space = if dim == LocalSpaceDim::Div {
            None
        } else {
            Some(
                self.data()
                    .space
                    .clone()
                    .drop_dims(self.space_dim(dim), range.clone()),
            )
        };
        checkpoint_table_edit(self.ctx(), &self.data().divisions, 0);

        let data = self.handle.make_mut();
        if dim == LocalSpaceDim::Div {
            data.divisions.drop_rows(range);
        }
        data.divisions.drop_cols(columns);
        if let Some(space) = space {
            data.space = space;
        }
        validate_data(data);
        self
    }

    /// Extracts a map-shaped local space's domain as a set-shaped local space.
    pub fn domain(self) -> LocalSpace {
        assert!(
            self.data().space.is_map(),
            "domain requires a map local space"
        );
        let n_out = self.dim(LocalSpaceDim::Out);
        let mut result = self.drop_dims(LocalSpaceDim::Out, 0..n_out);
        let space = result.data().space.clone().domain();
        result.handle.make_mut().space = space;
        result
    }

    /// Extracts a map-shaped local space's range as a set-shaped local space.
    pub fn range(self) -> LocalSpace {
        assert!(
            self.data().space.is_map(),
            "range requires a map local space"
        );
        let n_in = self.dim(LocalSpaceDim::In);
        let mut result = self.drop_dims(LocalSpaceDim::In, 0..n_in);
        let space = result.data().space.clone().range();
        result.handle.make_mut().space = space;
        result
    }

    /// Uses a set-shaped local space as the domain of a map with an empty range.
    pub fn from_domain(mut self) -> LocalSpace {
        let domain = self
            .data()
            .space
            .clone()
            .try_into_set()
            .unwrap_or_else(|_| panic!("from_domain requires a set local space"));
        let space = MapSpace::from_domain(domain).into_space();
        self.handle.make_mut().space = space;
        self
    }

    /// Converts a parameter-only local space into an anonymous empty set space.
    pub fn set_from_params(mut self) -> LocalSpace {
        let space = self.data().space.clone().set_from_params().into_space();
        self.handle.make_mut().space = space;
        self
    }

    /// Wraps a map-shaped local space as a set-shaped local space.
    pub fn wrap(mut self) -> LocalSpace {
        let space = self.data().space.clone().wrap();
        self.handle.make_mut().space = space;
        self
    }

    /// Removes nested structure and identity from a map domain.
    pub fn flatten_domain(mut self) -> LocalSpace {
        let space = self
            .data()
            .space
            .clone()
            .try_into_map()
            .unwrap_or_else(|_| panic!("flatten_domain requires a map local space"))
            .flatten_domain()
            .into_space();
        self.handle.make_mut().space = space;
        self
    }

    /// Removes nested structure and identity from a map range.
    pub fn flatten_range(mut self) -> LocalSpace {
        let space = self
            .data()
            .space
            .clone()
            .try_into_map()
            .unwrap_or_else(|_| panic!("flatten_range requires a map local space"))
            .flatten_range()
            .into_space();
        self.handle.make_mut().space = space;
        self
    }

    /// Merges the ordered local divisions from two identical dynamic spaces.
    pub fn intersect(mut self, other: LocalSpace) -> LocalSpace {
        assert!(
            self.ctx().same_context(other.ctx()),
            "local spaces belong to different Contexts"
        );
        assert!(
            self.data().space == other.data().space,
            "local-space ambient spaces do not match"
        );
        if other.data().divisions.rows() == 0 {
            return self;
        }
        if self.data().divisions.rows() == 0 {
            return other;
        }

        checkpoint_table_edit(self.ctx(), &self.data().divisions, 0);
        checkpoint_table_edit(self.ctx(), &other.data().divisions, 0);
        let merged = merge_divisions(&self.data().divisions, &other.data().divisions);
        if merged == self.data().divisions {
            return self;
        }
        self.handle.make_mut().divisions = merged;
        validate_data(self.handle.get());
        self
    }

    pub(crate) fn merge_with_expansions(
        self,
        other: LocalSpace,
    ) -> (LocalSpace, Vec<usize>, Vec<usize>) {
        assert!(
            self.ctx().same_context(other.ctx()) && self.data().space == other.data().space,
            "local-space ambient spaces do not match"
        );
        let (divisions, left, right) =
            merge_divisions_with_expansions(&self.data().divisions, &other.data().divisions);
        (
            LocalSpace::from_divisions(self.data().space.clone(), divisions),
            left,
            right,
        )
    }

    /// Merges local divisions for internal objects that already share the
    /// same division-variable scope.
    ///
    /// Unlike public `intersect`, structurally identical unknown rows here
    /// denote the same parser/component variables and must be reused.
    pub(crate) fn merge_scoped(self, other: LocalSpace) -> LocalSpace {
        if self.has_same_structure(&other) {
            self
        } else {
            self.intersect(other)
        }
    }

    /// Compares the complete space and all explicit ordered division definitions.
    pub fn is_equal(&self, other: &LocalSpace) -> bool {
        self.data().space == other.data().space
            && divisions_are_explicit(&self.data().divisions)
            && divisions_are_explicit(&other.data().divisions)
            && self.data().divisions == other.data().divisions
    }

    pub(crate) fn from_divisions(space: Space, divisions: DenseMatrix) -> LocalSpace {
        let data = LocalSpaceData { space, divisions };
        validate_data(&data);
        LocalSpace {
            handle: CowHandle::new(data),
        }
    }

    pub(crate) fn division_table(&self) -> &DenseMatrix {
        &self.data().divisions
    }

    pub(crate) fn layout(&self) -> CoefficientLayout {
        layout_for(&self.data().space, self.data().divisions.rows())
    }

    pub(crate) fn write_constraint<W: fmt::Write + ?Sized>(
        &self,
        sink: &mut FormatSink<'_, W>,
        write_constraint: impl FnOnce(&mut FormatSink<'_, W>) -> fmt::Result,
    ) -> fmt::Result {
        let unknowns = (0..self.data().divisions.rows())
            .filter(|&div| self.division_is_marked_unknown(div))
            .collect::<Vec<_>>();
        write_constraint_space(
            &self.data().space,
            self.data().divisions.rows(),
            &unknowns,
            sink,
            write_constraint,
        )
    }

    pub(crate) fn division_is_marked_unknown(&self, pos: usize) -> bool {
        assert!(
            pos < self.data().divisions.rows(),
            "local division position is out of bounds"
        );
        self.data().divisions.element(pos, 0).is_zero()
    }

    pub(crate) fn same_allocation(&self, other: &LocalSpace) -> bool {
        self.handle.ptr_eq(&other.handle)
    }

    pub(crate) fn has_same_structure(&self, other: &LocalSpace) -> bool {
        self.data().space == other.data().space && self.data().divisions == other.data().divisions
    }

    pub(crate) fn structural_cmp(&self, other: &LocalSpace) -> Ordering {
        self.data()
            .space
            .structural_cmp(&other.data().space)
            .then_with(|| {
                self.data()
                    .divisions
                    .rows()
                    .cmp(&other.data().divisions.rows())
            })
            .then_with(|| {
                for row in 0..self.data().divisions.rows() {
                    let left = self.data().divisions.row(row);
                    let right = other.data().divisions.row(row);
                    let left_unknown = left[0].is_zero();
                    let right_unknown = right[0].is_zero();
                    match (left_unknown, right_unknown) {
                        (true, true) => continue,
                        (true, false) => return Ordering::Greater,
                        (false, true) => return Ordering::Less,
                        (false, false) => {}
                    }
                    let left_last = left[1..].iter().rposition(|value| !value.is_zero());
                    let right_last = right[1..].iter().rposition(|value| !value.is_zero());
                    let ordering = left_last.cmp(&right_last).then_with(|| left.cmp(right));
                    if ordering != Ordering::Equal {
                        return ordering;
                    }
                }
                Ordering::Equal
            })
    }

    fn data(&self) -> &LocalSpaceData {
        self.handle.get()
    }

    fn space_dim(&self, dim: LocalSpaceDim) -> SpaceDim {
        match dim {
            LocalSpaceDim::Param => SpaceDim::Param,
            LocalSpaceDim::Set if self.data().space.is_set() => SpaceDim::Set,
            LocalSpaceDim::In if self.data().space.is_map() => SpaceDim::In,
            LocalSpaceDim::Out if self.data().space.is_map() => SpaceDim::Out,
            LocalSpaceDim::Div => panic!("local divisions are not ordinary space dimensions"),
            LocalSpaceDim::Set | LocalSpaceDim::In | LocalSpaceDim::Out => {
                panic!("dimension selector is not valid for this local-space shape")
            }
        }
    }

    fn metadata_dim(&self, dim: LocalSpaceDim) -> SpaceDim {
        assert!(
            dim != LocalSpaceDim::Div,
            "local divisions do not carry identifiers"
        );
        self.space_dim(dim)
    }

    fn division_column(&self, dim: LocalSpaceDim, pos: usize) -> usize {
        let layout = self.layout();
        let range = match dim {
            LocalSpaceDim::Param => layout.division_parameters(),
            LocalSpaceDim::Set | LocalSpaceDim::In => layout.division_input_or_set(),
            LocalSpaceDim::Out => layout.division_output(),
            LocalSpaceDim::Div => layout.division_divisions(),
        };
        range.start + pos
    }

    fn is_named_or_nested(&self, dim: LocalSpaceDim) -> bool {
        if matches!(dim, LocalSpaceDim::Param | LocalSpaceDim::Div) {
            return false;
        }
        self.data()
            .space
            .dim_is_named_or_nested(self.space_dim(dim))
    }
}

impl From<Space> for LocalSpace {
    fn from(space: Space) -> Self {
        let divisions = DenseMatrix::zero(0, space.total_dim() + 2);
        Self::from_divisions(space, divisions)
    }
}

impl Clone for LocalSpace {
    /// Increments one non-atomic reference count without cloning the division table.
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl DefaultFormat for LocalSpace {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        write_local_space(
            &self.data().space,
            self.data().divisions.rows(),
            sink,
            |sink, names| write_divisions(sink, &self.data().divisions, names),
        )
    }
}

impl fmt::Display for LocalSpace {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl fmt::Debug for LocalSpace {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("LocalSpace(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

fn layout_for(space: &Space, n_div: usize) -> CoefficientLayout {
    let n_param = space.dim(SpaceDim::Param);
    if space.is_params() {
        CoefficientLayout::set(n_param, 0, n_div)
    } else if space.is_set() {
        CoefficientLayout::set(n_param, space.dim(SpaceDim::Set), n_div)
    } else {
        assert!(
            space.is_map(),
            "local spaces require a parameter, set, or map space"
        );
        CoefficientLayout::map(
            n_param,
            space.dim(SpaceDim::In),
            space.dim(SpaceDim::Out),
            n_div,
        )
    }
}

fn validate_data(data: &LocalSpaceData) {
    let layout = layout_for(&data.space, data.divisions.rows());
    assert_eq!(
        data.divisions.cols(),
        layout.division_cols(),
        "local-division table width does not match its dynamic space"
    );
    for row in 0..data.divisions.rows() {
        assert!(
            data.divisions
                .element(row, layout.division_denominator())
                .sign()
                != Ordering::Less,
            "local-division denominator must be non-negative"
        );
    }
}

fn checkpoint_table_edit(context: &Context, table: &DenseMatrix, added: usize) {
    let operation = context.operation();
    for _ in table.data() {
        operation.checkpoint();
    }
    for _ in 0..added {
        operation.checkpoint();
    }
}

fn divisions_are_explicit(table: &DenseMatrix) -> bool {
    (0..table.rows()).all(|row| !table.element(row, 0).is_zero())
}

fn merge_divisions(left: &DenseMatrix, right: &DenseMatrix) -> DenseMatrix {
    merge_divisions_with_expansions(left, right).0
}

fn merge_divisions_with_expansions(
    left: &DenseMatrix,
    right: &DenseMatrix,
) -> (DenseMatrix, Vec<usize>, Vec<usize>) {
    let left_rows = left.rows();
    let right_rows = right.rows();
    let base = left
        .cols()
        .checked_sub(left_rows)
        .expect("invalid left local-division table");
    assert_eq!(
        right.cols().checked_sub(right_rows),
        Some(base),
        "local-division table layouts do not match"
    );
    let capacity_rows = left_rows
        .checked_add(right_rows)
        .and_then(|rows| rows.checked_add(1))
        .expect("merged local-division count overflow");
    let capacity_cols = base
        .checked_add(left_rows)
        .and_then(|cols| cols.checked_add(right_rows))
        .expect("merged local-division width overflow");
    let mut result = DenseMatrix::zero(capacity_rows, capacity_cols);
    let mut left_expansion = vec![0; left_rows];
    let mut right_expansion = vec![0; right_rows];
    let (mut i, mut j, mut k) = (0, 0, 0);

    while i < left_rows && j < right_rows {
        expand_division(&mut result, k, left, i, &left_expansion, base);
        expand_division(&mut result, k + 1, right, j, &right_expansion, base);
        match compare_divisions(&result, k, k + 1, base) {
            Ordering::Equal => {
                left_expansion[i] = k;
                right_expansion[j] = k;
                i += 1;
                j += 1;
            }
            Ordering::Less => {
                left_expansion[i] = k;
                i += 1;
            }
            Ordering::Greater => {
                right_expansion[j] = k;
                let source = result.row(k + 1).to_vec();
                result.row_mut(k).clone_from_slice(&source);
                j += 1;
            }
        }
        k += 1;
    }
    while i < left_rows {
        expand_division(&mut result, k, left, i, &left_expansion, base);
        left_expansion[i] = k;
        i += 1;
        k += 1;
    }
    while j < right_rows {
        expand_division(&mut result, k, right, j, &right_expansion, base);
        right_expansion[j] = k;
        j += 1;
        k += 1;
    }

    result.drop_rows(k..capacity_rows);
    result.drop_cols(base + k..capacity_cols);
    (result, left_expansion, right_expansion)
}

fn expand_division(
    destination: &mut DenseMatrix,
    destination_row: usize,
    source: &DenseMatrix,
    source_row: usize,
    expansion: &[usize],
    base: usize,
) {
    destination.row_mut(destination_row).fill(Integer::zero());
    for col in 0..base {
        destination.set_element(destination_row, col, source.element(source_row, col));
    }
    for source_div in 0..source_row {
        destination.set_element(
            destination_row,
            base + expansion[source_div],
            source.element(source_row, base + source_div),
        );
    }
}

fn compare_divisions(table: &DenseMatrix, left: usize, right: usize, base: usize) -> Ordering {
    let left_unknown = table.element(left, 0).is_zero();
    let right_unknown = table.element(right, 0).is_zero();
    if left_unknown && right_unknown {
        return left.cmp(&right);
    }
    let left_last = if left_unknown {
        base + left
    } else {
        last_nonzero(table.row(left))
    };
    let right_last = if right_unknown {
        base + right
    } else {
        last_nonzero(table.row(right))
    };
    left_last
        .cmp(&right_last)
        .then_with(|| table.row(left).cmp(table.row(right)))
}

fn last_nonzero(row: &[Integer]) -> usize {
    row.iter().rposition(|value| !value.is_zero()).unwrap_or(0)
}

fn write_divisions<W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    table: &DenseMatrix,
    names: &PrintedDimNames,
) -> fmt::Result {
    let mut active = vec![false; table.rows()];
    for row in 0..table.rows() {
        if row != 0 {
            sink.write_str(", ")?;
        }
        sink.write_str(&names.divisions[row])?;
        if table.element(row, 0).is_zero() {
            continue;
        }
        sink.write_str(" = ")?;
        write_division(sink, table, names, row, &mut active)?;
    }
    Ok(())
}

fn write_division<W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    table: &DenseMatrix,
    names: &PrintedDimNames,
    row: usize,
    active: &mut [bool],
) -> fmt::Result {
    if active[row] {
        return sink.write_str(&names.divisions[row]);
    }
    active[row] = true;
    sink.write_str("floor((")?;
    write_affine(sink, table, names, table.row(row), active)?;
    sink.write_str(")/")?;
    sink.write_display(table.element(row, 0))?;
    sink.write_str(")")?;
    active[row] = false;
    Ok(())
}

fn write_affine<W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    table: &DenseMatrix,
    names: &PrintedDimNames,
    row: &[Integer],
    active: &mut [bool],
) -> fmt::Result {
    let ordinary = names.params.len() + names.input.len() + names.output.len();
    let mut first = true;
    for (position, coefficient) in row[1..].iter().enumerate() {
        if coefficient.is_zero() {
            continue;
        }
        let negative = coefficient.sign() == Ordering::Less;
        if first {
            if negative {
                sink.write_str("-")?;
            }
        } else if negative {
            sink.write_str(" - ")?;
        } else {
            sink.write_str(" + ")?;
        }

        let mut magnitude = coefficient.clone();
        if negative {
            magnitude.neg_assign();
        }
        if position == 0 {
            sink.write_display(&magnitude)?;
            first = false;
            continue;
        }

        let variable = position - 1;
        let is_defined_div =
            variable >= ordinary && !table.element(variable - ordinary, 0).is_zero();
        if !magnitude.is_one() {
            sink.write_display(&magnitude)?;
            if is_defined_div {
                sink.write_str("*")?;
            }
        }
        if variable < names.params.len() {
            sink.write_str(&names.params[variable])?;
        } else if variable < names.params.len() + names.input.len() {
            sink.write_str(&names.input[variable - names.params.len()])?;
        } else if variable < ordinary {
            sink.write_str(&names.output[variable - names.params.len() - names.input.len()])?;
        } else {
            let div = variable - ordinary;
            if is_defined_div {
                write_division(sink, table, names, div, active)?;
            } else {
                sink.write_str(&names.divisions[div])?;
            }
        }
        first = false;
    }
    if first {
        sink.write_str("0")?;
    }
    Ok(())
}

fn range_bounds(range: impl RangeBounds<usize>, len: usize) -> Range<usize> {
    let start = match range.start_bound() {
        Bound::Unbounded => 0,
        Bound::Included(&value) => value,
        Bound::Excluded(_) => panic!("excluded range starts are not supported"),
    };
    let end = match range.end_bound() {
        Bound::Unbounded => len,
        Bound::Excluded(&value) => value,
        Bound::Included(&value) => value
            .checked_add(1)
            .expect("inclusive range end overflows usize"),
    };
    assert!(start <= end, "range start exceeds range end");
    start..end
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use allocation_counter::measure;
    use static_assertions::{assert_impl_all, assert_not_impl_any};

    use super::*;
    use crate::Parse;

    assert_not_impl_any!(LocalSpace: Send, Sync, PartialEq);
    assert_impl_all!(LocalSpaceDim: Send, Sync, Copy);

    fn integers(values: &[i64]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    #[test]
    fn construction_metadata_and_dynamic_selectors_match_space_shape() {
        let context = Context::new();
        let local = LocalSpace::from(Space::parse(&context, "[n] -> { A[i] -> B[j] }").unwrap());
        assert_eq!(local.dim(LocalSpaceDim::Param), 1);
        assert_eq!(local.dim(LocalSpaceDim::In), 1);
        assert_eq!(local.dim(LocalSpaceDim::Out), 1);
        assert_eq!(local.dim(LocalSpaceDim::Div), 0);
        assert_eq!(local.find_dim_by_name(LocalSpaceDim::In, "i"), Some(0));
        assert_eq!(local.dim_name(LocalSpaceDim::Out, 0), Some("j"));
        assert!(local.has_dim_id(LocalSpaceDim::Param, 0));
        assert_eq!(local.to_string(), "[n] -> { A[i] -> B[j] }");
        assert_eq!(format!("{local:?}"), "LocalSpace([n] -> { A[i] -> B[j] })");

        assert!(catch_unwind(AssertUnwindSafe(|| local.dim(LocalSpaceDim::Set))).is_err());
        assert!(
            catch_unwind(AssertUnwindSafe(|| { local.dim_id(LocalSpaceDim::Div, 0) })).is_err()
        );
        assert_eq!(local.find_dim_by_name(LocalSpaceDim::Div, "e0"), None);
    }

    #[test]
    fn dimension_surgery_updates_space_and_every_division_row_column() {
        let context = Context::new();
        let space = Space::parse(&context, "[p] -> { A[i] -> B[j] }").unwrap();
        let divisions = DenseMatrix::from_data(1, 6, integers(&[2, 5, 7, 11, 13, 0]));
        let local = LocalSpace::from_divisions(space, divisions);
        assert_eq!(local.layout().division_parameters(), 2..3);
        assert_eq!(local.layout().division_input_or_set(), 3..4);
        assert_eq!(local.layout().division_output(), 4..5);
        assert_eq!(local.layout().division_divisions(), 5..6);

        let inserted = local.clone().insert_dims(LocalSpaceDim::In, 0, 2);
        assert_eq!(inserted.dim(LocalSpaceDim::In), 3);
        assert_eq!(
            inserted.division_table().row(0),
            integers(&[2, 5, 7, 0, 0, 11, 13, 0])
        );
        let restored = inserted.drop_dims(LocalSpaceDim::In, 0..2);
        assert!(restored.division_table() == local.division_table());

        let with_unknown = local.clone().insert_dims(LocalSpaceDim::Div, 0, 1);
        assert_eq!(with_unknown.dim(LocalSpaceDim::Div), 2);
        assert!(with_unknown.division_is_marked_unknown(0));
        assert_eq!(
            with_unknown.division_table().row(1),
            integers(&[2, 5, 7, 11, 13, 0, 0])
        );
        assert!(
            with_unknown
                .drop_dims(LocalSpaceDim::Div, 0..1)
                .division_table()
                == local.division_table()
        );
    }

    #[test]
    fn domain_range_from_domain_wrap_and_flatten_preserve_coefficient_order() {
        let context = Context::new();
        let space = Space::parse(&context, "[p] -> { A[i] -> B[j] }").unwrap();
        let local = LocalSpace::from_divisions(
            space,
            DenseMatrix::from_data(1, 6, integers(&[2, 5, 7, 11, 13, 0])),
        );
        let domain = local.clone().domain();
        assert_eq!(domain.space().to_string(), "[p] -> { A[i] }");
        assert_eq!(domain.division_table().row(0), integers(&[2, 5, 7, 11, 0]));
        let range = local.clone().range();
        assert_eq!(range.space().to_string(), "[p] -> { B[j] }");
        assert_eq!(range.division_table().row(0), integers(&[2, 5, 7, 13, 0]));
        assert_eq!(
            domain.clone().from_domain().space().to_string(),
            "[p] -> { A[i] -> [] }"
        );
        assert_eq!(
            local.clone().wrap().space().to_string(),
            "[p] -> { [A[i] -> B[j]] }"
        );

        let nested = LocalSpace::from(
            Space::parse(&context, "{ [A[i] -> B[j]] -> [C[k] -> D[l]] }").unwrap(),
        );
        assert_eq!(
            nested.clone().flatten_domain().to_string(),
            "{ [i, j] -> [C[k] -> D[l]] }"
        );
        assert_eq!(
            nested.flatten_range().to_string(),
            "{ [A[i] -> B[j]] -> [k, l] }"
        );
    }

    #[test]
    fn equality_requires_explicit_definitions_and_intersection_merges_exactly() {
        let context = Context::new();
        let space = Space::parse(&context, "{ A[i] }").unwrap();
        let unknown = LocalSpace::from(space.clone()).add_dims(LocalSpaceDim::Div, 1);
        assert!(!unknown.is_equal(&unknown));
        let duplicated_unknown = unknown.clone().intersect(unknown);
        assert_eq!(duplicated_unknown.dim(LocalSpaceDim::Div), 2);

        let first = LocalSpace::from_divisions(
            space.clone(),
            DenseMatrix::from_data(1, 4, integers(&[2, 0, 1, 0])),
        );
        let same = LocalSpace::from_divisions(
            space.clone(),
            DenseMatrix::from_data(1, 4, integers(&[2, 0, 1, 0])),
        );
        assert!(first.is_equal(&same));
        let deduplicated = first.clone().intersect(same);
        assert_eq!(deduplicated.dim(LocalSpaceDim::Div), 1);

        let second = LocalSpace::from_divisions(
            space,
            DenseMatrix::from_data(1, 4, integers(&[2, 1, 1, 0])),
        );
        let merged = first.intersect(second);
        assert_eq!(merged.dim(LocalSpaceDim::Div), 2);
        assert_eq!(merged.division_table().row(0), integers(&[2, 0, 1, 0, 0]));
        assert_eq!(merged.division_table().row(1), integers(&[2, 1, 1, 0, 0]));
    }

    #[test]
    fn canonical_format_prints_unknown_and_recursive_known_divisions() {
        let context = Context::new();
        let space = Space::parse(&context, "{ A[i] }").unwrap();
        let table = DenseMatrix::from_data(
            3,
            6,
            integers(&[2, 0, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
        );
        let local = LocalSpace::from_divisions(space, table);
        assert_eq!(
            local.to_string(),
            "{ A[i] : exists (e0 = floor((i)/2), e1 = floor((1 + floor((i)/2))/3), e2) }"
        );
    }

    #[test]
    fn clone_reuse_and_cancelled_edits_never_publish_partial_tables() {
        let context = Context::new();
        let local = LocalSpace::from(Space::parse(&context, "{ A[i, j] }").unwrap())
            .add_dims(LocalSpaceDim::Div, 2);
        let clone_allocations = measure(|| {
            let clone = black_box(local.clone());
            black_box(clone.dim(LocalSpaceDim::Div));
        });
        assert_eq!(clone_allocations.count_total, 0);
        assert!(local.same_allocation(&local.clone()));

        let id = Id::new(&context, "x");
        let edited = local.clone().set_dim_id(LocalSpaceDim::Set, 0, &id);
        assert!(!local.same_allocation(&edited));
        assert_eq!(local.dim_name(LocalSpaceDim::Set, 0), Some("i"));
        assert_eq!(edited.dim_name(LocalSpaceDim::Set, 0), Some("x"));

        let result = context
            .with_checkpoint_budget(1, |_| local.clone().insert_dims(LocalSpaceDim::Set, 1, 3));
        assert!(result.is_err());
        assert_eq!(local.space().to_string(), "{ A[i, j] }");
        assert_eq!(local.dim(LocalSpaceDim::Div), 2);
    }

    #[test]
    fn failure_contracts_leave_shared_sources_unchanged() {
        let context = Context::new();
        let local = LocalSpace::from(Space::parse(&context, "{ A[i] }").unwrap());
        let other_context = Context::new();
        let foreign = LocalSpace::from(Space::parse(&other_context, "{ A[i] }").unwrap());
        assert!(catch_unwind(AssertUnwindSafe(|| { local.clone().intersect(foreign) })).is_err());
        assert_eq!(local.to_string(), "{ A[i] }");
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                local.clone().drop_dims(LocalSpaceDim::Set, 2..3)
            }))
            .is_err()
        );
        assert_eq!(local.to_string(), "{ A[i] }");
    }
}
