//! Final dense storage shared by basic and union relation handles.

use std::cell::{Cell, OnceCell, RefCell};
use std::cmp::Ordering;
use std::ops::Range;

use crate::low_level::{IntMat, IntVec, MapMatrixOrder, SetMatrixOrder};
use crate::private::coeff::{CoefficientLayout, DenseMatrix};
use crate::private::int::Integer;
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::space::reorder::ReorderingPlan;
use crate::{Context, Space};

const FINALIZED: u16 = 1 << 0;
const NO_IMPLICIT: u16 = 1 << 1;
const NO_REDUNDANT: u16 = 1 << 2;
const RATIONAL: u16 = 1 << 3;
const SORTED: u16 = 1 << 4;
const NORMALIZED_DIVS: u16 = 1 << 5;
const ALL_EQUALITIES: u16 = 1 << 6;
const REDUCED_COEFFICIENTS: u16 = 1 << 7;

const NORMALIZED: u8 = 1 << 0;
const DISJOINT: u8 = 1 << 1;

/// A structurally cached basic-relation sample state.
#[derive(Clone)]
pub(crate) enum SampleCache {
    /// No feasibility information is cached.
    Unknown,
    /// The basic relation is known empty.
    Empty,
    /// A homogeneous rational witness.
    Witness(IntVec),
}

/// The final descriptor-erased basic relation payload.
pub(crate) struct BasicRelationData {
    layout: CoefficientLayout,
    equalities: DenseMatrix,
    inequalities: DenseMatrix,
    divisions: DenseMatrix,
    facts: Cell<u16>,
    sample: RefCell<SampleCache>,
}

/// The final descriptor-erased union-of-basic relation payload.
pub(crate) struct RelationData {
    pieces: Vec<CowHandle<BasicRelationData>>,
    facts: Cell<u8>,
    simple_hull: [OnceCell<CowHandle<BasicRelationData>>; 2],
}

/// One canonical coefficient block.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RelationDim {
    Parameter,
    InputOrSet,
    Output,
    Division,
}

pub(crate) struct RelationRows<'a> {
    equalities: &'a DenseMatrix,
    inequalities: &'a DenseMatrix,
    position: usize,
}

impl<'a> Iterator for RelationRows<'a> {
    type Item = (bool, &'a [Integer]);

    fn next(&mut self) -> Option<Self::Item> {
        let equalities = self.equalities.rows();
        let total = equalities + self.inequalities.rows();
        if self.position >= total {
            return None;
        }
        let position = self.position;
        self.position += 1;
        if position < equalities {
            Some((true, self.equalities.row(position)))
        } else {
            Some((false, self.inequalities.row(position - equalities)))
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.len();
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for RelationRows<'_> {
    fn len(&self) -> usize {
        self.equalities.rows() + self.inequalities.rows() - self.position
    }
}

impl CloneForWrite for BasicRelationData {
    fn clone_for_write(&self) -> Self {
        Self {
            layout: self.layout,
            equalities: self.equalities.clone(),
            inequalities: self.inequalities.clone(),
            divisions: self.divisions.clone(),
            facts: Cell::new(self.facts.get()),
            sample: RefCell::new(self.sample.borrow().clone()),
        }
    }
}

impl CloneForWrite for RelationData {
    fn clone_for_write(&self) -> Self {
        Self {
            pieces: self.pieces.clone(),
            facts: Cell::new(self.facts.get()),
            simple_hull: [OnceCell::new(), OnceCell::new()],
        }
    }
}

impl BasicRelationData {
    pub(crate) fn universe(layout: CoefficientLayout) -> Self {
        let divisions = DenseMatrix::zero(layout.division_count(), layout.division_cols());
        let result = Self {
            layout,
            equalities: DenseMatrix::zero(0, layout.constraint_cols()),
            inequalities: DenseMatrix::zero(0, layout.constraint_cols()),
            divisions,
            facts: Cell::new(
                FINALIZED
                    | NO_IMPLICIT
                    | NO_REDUNDANT
                    | SORTED
                    | NORMALIZED_DIVS
                    | ALL_EQUALITIES
                    | REDUCED_COEFFICIENTS,
            ),
            sample: RefCell::new(SampleCache::Unknown),
        };
        result.validate();
        result
    }

    pub(crate) fn empty(layout: CoefficientLayout) -> Self {
        let mut result = Self::universe(layout);
        let mut impossible = vec![Integer::zero(); result.layout.constraint_cols()];
        impossible[0].assign_i64(1);
        result.equalities.push_row(&impossible);
        *result.sample.borrow_mut() = SampleCache::Empty;
        result
    }

    pub(crate) fn from_tables(
        layout: CoefficientLayout,
        divisions: DenseMatrix,
        equalities: DenseMatrix,
        inequalities: DenseMatrix,
    ) -> Self {
        let result = Self {
            layout,
            equalities,
            inequalities,
            divisions,
            facts: Cell::new(FINALIZED),
            sample: RefCell::new(SampleCache::Unknown),
        };
        result.validate();
        result
    }

    pub(crate) fn from_set_matrices(
        context: &Context,
        layout: CoefficientLayout,
        equalities: IntMat,
        inequalities: IntMat,
        order: SetMatrixOrder,
    ) -> Self {
        assert!(
            context.same_context(equalities.ctx()) && context.same_context(inequalities.ctx()),
            "constraint matrices belong to a different Context"
        );
        let sizes = [
            1,
            layout.parameter_count(),
            layout.input_or_set_count(),
            layout.division_count(),
        ];
        let equalities = import_matrix(equalities.matrix(), sizes, order.canonical_positions());
        let inequalities = import_matrix(inequalities.matrix(), sizes, order.canonical_positions());
        Self::from_tables(
            layout,
            DenseMatrix::zero(layout.division_count(), layout.division_cols()),
            equalities,
            inequalities,
        )
    }

    pub(crate) fn from_map_matrices(
        context: &Context,
        layout: CoefficientLayout,
        equalities: IntMat,
        inequalities: IntMat,
        order: MapMatrixOrder,
    ) -> Self {
        assert!(
            context.same_context(equalities.ctx()) && context.same_context(inequalities.ctx()),
            "constraint matrices belong to a different Context"
        );
        let sizes = [
            1,
            layout.parameter_count(),
            layout.input_or_set_count(),
            layout.output_count(),
            layout.division_count(),
        ];
        let equalities = import_matrix(equalities.matrix(), sizes, order.canonical_positions());
        let inequalities = import_matrix(inequalities.matrix(), sizes, order.canonical_positions());
        Self::from_tables(
            layout,
            DenseMatrix::zero(layout.division_count(), layout.division_cols()),
            equalities,
            inequalities,
        )
    }

    pub(crate) fn export_set_matrix(
        &self,
        context: &Context,
        equality: bool,
        order: SetMatrixOrder,
    ) -> IntMat {
        let sizes = [
            1,
            self.layout.parameter_count(),
            self.layout.input_or_set_count(),
            self.layout.division_count(),
        ];
        IntMat::from_matrix(
            context,
            export_matrix(self.table(equality), sizes, order.canonical_positions()),
        )
    }

    pub(crate) fn export_map_matrix(
        &self,
        context: &Context,
        equality: bool,
        order: MapMatrixOrder,
    ) -> IntMat {
        let sizes = [
            1,
            self.layout.parameter_count(),
            self.layout.input_or_set_count(),
            self.layout.output_count(),
            self.layout.division_count(),
        ];
        IntMat::from_matrix(
            context,
            export_matrix(self.table(equality), sizes, order.canonical_positions()),
        )
    }

    pub(crate) fn layout(&self) -> CoefficientLayout {
        self.layout
    }

    pub(crate) fn equalities(&self) -> &DenseMatrix {
        &self.equalities
    }

    pub(crate) fn inequalities(&self) -> &DenseMatrix {
        &self.inequalities
    }

    pub(crate) fn divisions(&self) -> &DenseMatrix {
        &self.divisions
    }

    pub(crate) fn is_rational(&self) -> bool {
        self.facts.get() & RATIONAL != 0
    }

    pub(crate) fn set_rational(&self, rational: bool) {
        self.facts.set(if rational {
            self.facts.get() | RATIONAL
        } else {
            self.facts.get() & !RATIONAL
        });
    }

    pub(crate) fn plain_is_empty(&self) -> bool {
        matches!(*self.sample.borrow(), SampleCache::Empty)
            || self
                .equalities
                .data()
                .chunks(self.equalities.cols())
                .any(impossible_equality)
            || self
                .inequalities
                .data()
                .chunks(self.inequalities.cols())
                .any(impossible_inequality)
    }

    pub(crate) fn plain_is_universe(&self) -> bool {
        !self.plain_is_empty()
            && self.equalities.rows() == 0
            && self.inequalities.rows() == 0
            && self.layout.division_count() == 0
    }

    pub(crate) fn plain_is_equal(&self, other: &Self) -> bool {
        self.layout == other.layout
            && self.equalities == other.equalities
            && self.inequalities == other.inequalities
            && self.divisions == other.divisions
            && self.is_rational() == other.is_rational()
    }

    pub(crate) fn structural_cmp(&self, other: &Self) -> Ordering {
        self.layout
            .parameter_count()
            .cmp(&other.layout.parameter_count())
            .then_with(|| {
                self.layout
                    .input_or_set_count()
                    .cmp(&other.layout.input_or_set_count())
            })
            .then_with(|| self.layout.output_count().cmp(&other.layout.output_count()))
            .then_with(|| {
                self.layout
                    .division_count()
                    .cmp(&other.layout.division_count())
            })
            .then_with(|| self.divisions.data().cmp(other.divisions.data()))
            .then_with(|| self.equalities.data().cmp(other.equalities.data()))
            .then_with(|| self.inequalities.data().cmp(other.inequalities.data()))
    }

    pub(crate) fn add_equality(&mut self, row: &[Integer]) {
        self.add_row(true, row);
    }

    pub(crate) fn add_inequality(&mut self, row: &[Integer]) {
        self.add_row(false, row);
    }

    pub(crate) fn rows(&self) -> RelationRows<'_> {
        RelationRows {
            equalities: &self.equalities,
            inequalities: &self.inequalities,
            position: 0,
        }
    }

    pub(crate) fn insert_dims(&mut self, dim: RelationDim, pos: usize, n: usize) {
        let range = self.range(dim);
        assert!(
            pos <= range.len(),
            "relation dimension position is out of bounds"
        );
        if n == 0 {
            return;
        }
        let column = range.start + pos;
        self.equalities.insert_zero_cols(column, n);
        self.inequalities.insert_zero_cols(column, n);
        self.divisions.insert_zero_cols(column + 1, n);
        if dim == RelationDim::Division {
            self.divisions.insert_zero_rows(pos, n);
        }
        self.layout = adjusted_layout(self.layout, dim, n as isize);
        self.invalidate_coefficients();
        self.validate();
    }

    pub(crate) fn drop_dims(&mut self, dim: RelationDim, range: Range<usize>) {
        let available = self.range(dim);
        assert!(
            range.start <= range.end && range.end <= available.len(),
            "relation dimension range is out of bounds"
        );
        if range.is_empty() {
            return;
        }
        let columns = available.start + range.start..available.start + range.end;
        self.equalities.drop_cols(columns.clone());
        self.inequalities.drop_cols(columns.clone());
        self.divisions.drop_cols(columns.start + 1..columns.end + 1);
        if dim == RelationDim::Division {
            self.divisions.drop_rows(range.clone());
        }
        self.layout = adjusted_layout(self.layout, dim, -(range.len() as isize));
        self.invalidate_coefficients();
        self.validate();
    }

    pub(crate) fn move_dims(
        &mut self,
        dst: RelationDim,
        dst_pos: usize,
        src: RelationDim,
        src_pos: usize,
        n: usize,
    ) {
        assert!(src != RelationDim::Division && dst != RelationDim::Division);
        let src_range = self.range(src);
        let dst_range = self.range(dst);
        assert!(src_pos + n <= src_range.len() && dst_pos <= dst_range.len());
        if n == 0 || (src == dst && src_pos == dst_pos) {
            return;
        }
        let src_columns = src_range.start + src_pos..src_range.start + src_pos + n;
        let dst_column = dst_range.start + dst_pos;
        self.equalities.move_cols(dst_column, src_columns.clone());
        self.inequalities.move_cols(dst_column, src_columns.clone());
        self.divisions
            .move_cols(dst_column + 1, src_columns.start + 1..src_columns.end + 1);
        if src != dst {
            self.layout = adjusted_layout(self.layout, src, -(n as isize));
            self.layout = adjusted_layout(self.layout, dst, n as isize);
        }
        self.invalidate_coefficients();
        self.validate();
    }

    pub(crate) fn reorder_params(&mut self, plan: &ReorderingPlan) {
        let old_params = self.layout.parameter_count();
        let new_params = plan.target().dim(crate::SpaceDim::Param);
        let non_params = self.layout.constraint_cols() - 1 - old_params;
        let mut equality = DenseMatrix::zero(self.equalities.rows(), 1 + new_params + non_params);
        let mut inequality =
            DenseMatrix::zero(self.inequalities.rows(), 1 + new_params + non_params);
        let mut divisions = DenseMatrix::zero(self.divisions.rows(), 2 + new_params + non_params);
        reorder_parameter_table(&self.equalities, &mut equality, plan, false);
        reorder_parameter_table(&self.inequalities, &mut inequality, plan, false);
        reorder_parameter_table(&self.divisions, &mut divisions, plan, true);
        self.equalities = equality;
        self.inequalities = inequality;
        self.divisions = divisions;
        self.layout = if self.layout.output_count() == 0 {
            CoefficientLayout::set(
                new_params,
                self.layout.input_or_set_count(),
                self.layout.division_count(),
            )
        } else {
            CoefficientLayout::map(
                new_params,
                self.layout.input_or_set_count(),
                self.layout.output_count(),
                self.layout.division_count(),
            )
        };
        self.invalidate_coefficients();
        self.validate();
    }

    pub(crate) fn drop_constraints(
        &mut self,
        dim: RelationDim,
        range: Range<usize>,
        involving: bool,
    ) {
        let available = self.range(dim);
        assert!(
            range.start <= range.end && range.end <= available.len(),
            "constraint-filter range is out of bounds"
        );
        let columns = available.start + range.start..available.start + range.end;
        let keep = |row: &[Integer]| {
            let involves = row[columns.clone()].iter().any(|value| !value.is_zero());
            involves != involving
        };
        self.equalities.retain_rows(keep);
        self.inequalities.retain_rows(keep);
        self.invalidate_constraints(false);
    }

    pub(crate) fn involves_dims(&self, dim: RelationDim, range: Range<usize>) -> bool {
        let available = self.range(dim);
        assert!(
            range.start <= range.end && range.end <= available.len(),
            "relation dimension range is out of bounds"
        );
        let columns = available.start + range.start..available.start + range.end;
        self.equalities
            .data()
            .chunks(self.equalities.cols())
            .chain(self.inequalities.data().chunks(self.inequalities.cols()))
            .chain(
                self.divisions
                    .data()
                    .chunks(self.divisions.cols())
                    .map(|row| &row[1..]),
            )
            .any(|row| row[columns.clone()].iter().any(|value| !value.is_zero()))
    }

    pub(crate) fn negate_coordinates(&mut self, dim: RelationDim, range: Range<usize>) {
        let available = self.range(dim);
        assert!(range.end <= available.len());
        let columns = available.start + range.start..available.start + range.end;
        for table in [&mut self.equalities, &mut self.inequalities] {
            for row in 0..table.rows() {
                for col in columns.clone() {
                    table.element_mut(row, col).neg_assign();
                }
            }
        }
        for row in 0..self.divisions.rows() {
            for col in columns.clone() {
                self.divisions.element_mut(row, col + 1).neg_assign();
            }
        }
        self.invalidate_coefficients();
    }

    pub(crate) fn local_space(&self, space: Space) -> crate::LocalSpace {
        crate::LocalSpace::from_divisions(space, self.divisions.clone())
    }

    pub(crate) fn reclassify(&mut self, layout: CoefficientLayout) {
        assert_eq!(
            layout.constraint_cols(),
            self.layout.constraint_cols(),
            "reclassified relation layout changes coefficient width"
        );
        assert_eq!(
            layout.division_cols(),
            self.layout.division_cols(),
            "reclassified relation layout changes division width"
        );
        assert_eq!(
            layout.division_count(),
            self.layout.division_count(),
            "reclassified relation layout changes local-division count"
        );
        self.layout = layout;
        self.validate();
    }

    pub(crate) fn permute_ordinary(
        &mut self,
        source_at_target: &[usize],
        layout: CoefficientLayout,
    ) {
        let ordinary = self.layout.parameter_count()
            + self.layout.input_or_set_count()
            + self.layout.output_count();
        assert_eq!(source_at_target.len(), ordinary);
        assert_eq!(
            layout.parameter_count() + layout.input_or_set_count() + layout.output_count(),
            ordinary
        );
        let mut seen = vec![false; ordinary];
        for &source in source_at_target {
            assert!(
                source < ordinary && !seen[source],
                "invalid coefficient permutation"
            );
            seen[source] = true;
        }
        self.equalities = permute_table(
            &self.equalities,
            1,
            source_at_target,
            self.layout.division_count(),
        );
        self.inequalities = permute_table(
            &self.inequalities,
            1,
            source_at_target,
            self.layout.division_count(),
        );
        self.divisions = permute_table(
            &self.divisions,
            2,
            source_at_target,
            self.layout.division_count(),
        );
        self.layout = layout;
        self.invalidate_coefficients();
        self.validate();
    }

    pub(crate) fn project_ordinary_to_divs(
        &mut self,
        kept_then_projected: &[usize],
        projected: usize,
        layout: CoefficientLayout,
    ) {
        let ordinary = self.layout.parameter_count()
            + self.layout.input_or_set_count()
            + self.layout.output_count();
        assert_eq!(kept_then_projected.len(), ordinary);
        assert_eq!(
            layout.parameter_count()
                + layout.input_or_set_count()
                + layout.output_count()
                + projected,
            ordinary
        );
        assert_eq!(
            layout.division_count(),
            self.layout.division_count() + projected
        );
        let old_layout = CoefficientLayout::map(
            layout.parameter_count(),
            layout.input_or_set_count() + layout.output_count() + projected,
            0,
            self.layout.division_count(),
        );
        self.permute_ordinary(kept_then_projected, old_layout);
        self.divisions.insert_zero_rows(0, projected);
        self.layout = layout;
        self.invalidate_coefficients();
        self.validate();
    }

    pub(crate) fn floor_div_outputs(&mut self, divisor: &Integer) {
        assert!(
            divisor.sign() == Ordering::Greater,
            "floor divisor must be positive"
        );
        let params = self.layout.parameter_count();
        let input = self.layout.input_or_set_count();
        let output = self.layout.output_count();
        let old_divisions = self.layout.division_count();
        let order = (0..params + input + output).collect::<Vec<_>>();
        self.project_ordinary_to_divs(
            &order,
            output,
            CoefficientLayout::map(params, input, 0, old_divisions + output),
        );
        self.insert_dims(RelationDim::Output, 0, output);
        for pos in 0..output {
            let mut lower = vec![Integer::zero(); self.layout.constraint_cols()];
            lower[self.layout.output().start + pos].set_neg(divisor);
            lower[self.layout.divisions().start + pos].assign_i64(1);
            self.add_inequality(&lower);

            let mut upper = vec![Integer::zero(); self.layout.constraint_cols()];
            upper[0].assign(divisor);
            upper[0].add_i64_assign(-1);
            upper[self.layout.output().start + pos].assign(divisor);
            upper[self.layout.divisions().start + pos].assign_i64(-1);
            self.add_inequality(&upper);
        }
    }

    fn table(&self, equality: bool) -> &DenseMatrix {
        if equality {
            &self.equalities
        } else {
            &self.inequalities
        }
    }

    fn add_row(&mut self, equality: bool, row: &[Integer]) {
        assert_eq!(
            row.len(),
            self.layout.constraint_cols(),
            "constraint row width does not match relation layout"
        );
        if equality {
            self.equalities.push_row(row);
        } else {
            self.inequalities.push_row(row);
        }
        self.invalidate_constraints(true);
    }

    fn range(&self, dim: RelationDim) -> Range<usize> {
        match dim {
            RelationDim::Parameter => self.layout.parameters(),
            RelationDim::InputOrSet => self.layout.input_or_set(),
            RelationDim::Output => self.layout.output(),
            RelationDim::Division => self.layout.divisions(),
        }
    }

    fn invalidate_constraints(&self, added: bool) {
        let mut facts = self.facts.get();
        facts &= !(NO_IMPLICIT | NO_REDUNDANT | SORTED | ALL_EQUALITIES | REDUCED_COEFFICIENTS);
        self.facts.set(facts | FINALIZED);
        if added {
            *self.sample.borrow_mut() = SampleCache::Unknown;
        } else if matches!(*self.sample.borrow(), SampleCache::Empty) {
            *self.sample.borrow_mut() = SampleCache::Unknown;
        }
    }

    fn invalidate_coefficients(&self) {
        self.facts.set(
            (self.facts.get()
                & !(NO_IMPLICIT
                    | NO_REDUNDANT
                    | SORTED
                    | NORMALIZED_DIVS
                    | ALL_EQUALITIES
                    | REDUCED_COEFFICIENTS))
                | FINALIZED,
        );
        *self.sample.borrow_mut() = SampleCache::Unknown;
    }

    fn validate(&self) {
        assert_eq!(self.equalities.cols(), self.layout.constraint_cols());
        assert_eq!(self.inequalities.cols(), self.layout.constraint_cols());
        assert_eq!(self.divisions.rows(), self.layout.division_count());
        assert_eq!(self.divisions.cols(), self.layout.division_cols());
        assert!(self.facts.get() & FINALIZED != 0);
        for row in 0..self.divisions.rows() {
            assert!(
                self.divisions.element(row, 0).sign() != Ordering::Less,
                "local-division denominator must be non-negative"
            );
        }
    }
}

impl RelationData {
    pub(crate) fn empty() -> Self {
        Self {
            pieces: Vec::new(),
            facts: Cell::new(NORMALIZED | DISJOINT),
            simple_hull: [OnceCell::new(), OnceCell::new()],
        }
    }

    pub(crate) fn from_basic(piece: BasicRelationData) -> Self {
        Self {
            pieces: vec![CowHandle::new(piece)],
            facts: Cell::new(NORMALIZED | DISJOINT),
            simple_hull: [OnceCell::new(), OnceCell::new()],
        }
    }

    pub(crate) fn from_pieces(pieces: Vec<CowHandle<BasicRelationData>>, disjoint: bool) -> Self {
        Self {
            pieces,
            facts: Cell::new(if disjoint { DISJOINT } else { 0 }),
            simple_hull: [OnceCell::new(), OnceCell::new()],
        }
    }

    pub(crate) fn pieces(&self) -> &[CowHandle<BasicRelationData>] {
        &self.pieces
    }

    pub(crate) fn pieces_mut(&mut self) -> &mut Vec<CowHandle<BasicRelationData>> {
        self.clear_caches();
        self.facts.set(0);
        &mut self.pieces
    }

    pub(crate) fn union(mut self, other: Self, disjoint: bool) -> Self {
        self.clear_caches();
        self.pieces.extend(other.pieces);
        self.facts.set(if disjoint { DISJOINT } else { 0 });
        self
    }

    pub(crate) fn is_disjoint(&self) -> bool {
        self.facts.get() & DISJOINT != 0
    }

    pub(crate) fn plain_is_empty(&self) -> bool {
        self.pieces.is_empty() || self.pieces.iter().all(|piece| piece.get().plain_is_empty())
    }

    pub(crate) fn plain_is_universe(&self) -> bool {
        self.pieces.len() == 1 && self.pieces[0].get().plain_is_universe()
    }

    pub(crate) fn plain_is_equal(&self, other: &Self) -> bool {
        self.pieces.len() == other.pieces.len()
            && self
                .pieces
                .iter()
                .zip(&other.pieces)
                .all(|(left, right)| left.get().plain_is_equal(right.get()))
    }

    pub(crate) fn structural_cmp(&self, other: &Self) -> Ordering {
        self.pieces.len().cmp(&other.pieces.len()).then_with(|| {
            self.pieces
                .iter()
                .zip(&other.pieces)
                .find_map(|(left, right)| {
                    let ordering = left.get().structural_cmp(right.get());
                    (ordering != Ordering::Equal).then_some(ordering)
                })
                .unwrap_or(Ordering::Equal)
        })
    }

    pub(crate) fn map_pieces(&mut self, mut edit: impl FnMut(&mut BasicRelationData)) {
        self.clear_caches();
        for piece in &mut self.pieces {
            edit(piece.make_mut());
        }
        self.facts.set(0);
    }

    fn clear_caches(&mut self) {
        self.simple_hull = [OnceCell::new(), OnceCell::new()];
    }
}

fn adjusted_layout(layout: CoefficientLayout, dim: RelationDim, delta: isize) -> CoefficientLayout {
    let adjust = |value: usize, selected: bool| {
        if selected {
            value
                .checked_add_signed(delta)
                .expect("relation dimension count overflow")
        } else {
            value
        }
    };
    let params = adjust(layout.parameter_count(), dim == RelationDim::Parameter);
    let input = adjust(layout.input_or_set_count(), dim == RelationDim::InputOrSet);
    let output = adjust(layout.output_count(), dim == RelationDim::Output);
    let divisions = adjust(layout.division_count(), dim == RelationDim::Division);
    if output == 0 {
        CoefficientLayout::set(params, input, divisions)
    } else {
        CoefficientLayout::map(params, input, output, divisions)
    }
}

fn impossible_equality(row: &[Integer]) -> bool {
    !row[0].is_zero() && row[1..].iter().all(Integer::is_zero)
}

fn impossible_inequality(row: &[Integer]) -> bool {
    row[0].sign() == Ordering::Less && row[1..].iter().all(Integer::is_zero)
}

fn import_matrix<const N: usize>(
    source: &DenseMatrix,
    canonical_sizes: [usize; N],
    canonical_positions: [usize; N],
) -> DenseMatrix {
    let expected: usize = canonical_sizes.iter().sum();
    assert_eq!(
        source.cols(),
        expected,
        "constraint matrix width does not match relation space"
    );
    let external_starts = external_starts(canonical_sizes, canonical_positions);
    let mut result = DenseMatrix::zero(source.rows(), expected);
    let mut destination = 0;
    for canonical in 0..N {
        let source_start = external_starts[canonical];
        for offset in 0..canonical_sizes[canonical] {
            for row in 0..source.rows() {
                result.set_element(
                    row,
                    destination + offset,
                    source.element(row, source_start + offset),
                );
            }
        }
        destination += canonical_sizes[canonical];
    }
    result
}

fn export_matrix<const N: usize>(
    source: &DenseMatrix,
    canonical_sizes: [usize; N],
    canonical_positions: [usize; N],
) -> DenseMatrix {
    let expected: usize = canonical_sizes.iter().sum();
    assert_eq!(source.cols(), expected);
    let external_starts = external_starts(canonical_sizes, canonical_positions);
    let mut result = DenseMatrix::zero(source.rows(), expected);
    let mut source_start = 0;
    for canonical in 0..N {
        let destination = external_starts[canonical];
        for offset in 0..canonical_sizes[canonical] {
            for row in 0..source.rows() {
                result.set_element(
                    row,
                    destination + offset,
                    source.element(row, source_start + offset),
                );
            }
        }
        source_start += canonical_sizes[canonical];
    }
    result
}

fn external_starts<const N: usize>(
    canonical_sizes: [usize; N],
    canonical_positions: [usize; N],
) -> [usize; N] {
    let mut by_position = [0; N];
    for canonical in 0..N {
        by_position[canonical_positions[canonical]] = canonical;
    }
    let mut starts = [0; N];
    let mut offset = 0;
    for canonical in by_position {
        starts[canonical] = offset;
        offset += canonical_sizes[canonical];
    }
    starts
}

fn reorder_parameter_table(
    source: &DenseMatrix,
    destination: &mut DenseMatrix,
    plan: &ReorderingPlan,
    division: bool,
) {
    let prefix = if division { 2 } else { 1 };
    assert!(source.cols() >= prefix + plan.source_len());
    assert!(destination.cols() >= prefix + plan.destination_len());
    for row in 0..source.rows() {
        for col in 0..prefix {
            destination.set_element(row, col, source.element(row, col));
        }
        for source_position in 0..plan.source_len() {
            let source_col = prefix + source_position;
            let destination_col = prefix + plan.destination(source_position);
            destination.set_element(row, destination_col, source.element(row, source_col));
        }
        let extra_source = prefix + plan.source_len();
        let extra_destination = prefix + plan.destination_len();
        for offset in 0..source.cols() - extra_source {
            destination.set_element(
                row,
                extra_destination + offset,
                source.element(row, extra_source + offset),
            );
        }
    }
}

fn permute_table(
    source: &DenseMatrix,
    prefix: usize,
    source_at_target: &[usize],
    divisions: usize,
) -> DenseMatrix {
    assert_eq!(source.cols(), prefix + source_at_target.len() + divisions);
    let mut result = DenseMatrix::zero(source.rows(), source.cols());
    for row in 0..source.rows() {
        for col in 0..prefix {
            result.set_element(row, col, source.element(row, col));
        }
        for (target, &source_position) in source_at_target.iter().enumerate() {
            result.set_element(
                row,
                prefix + target,
                source.element(row, prefix + source_position),
            );
        }
        for div in 0..divisions {
            result.set_element(
                row,
                prefix + source_at_target.len() + div,
                source.element(row, prefix + source_at_target.len() + div),
            );
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn integers(values: &[i64]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    #[test]
    fn basic_fact_and_sample_transitions_follow_the_frozen_table() {
        let context = Context::new();
        let layout = CoefficientLayout::set(0, 1, 0);
        let mut data = BasicRelationData::universe(layout);
        assert_eq!(
            data.facts.get(),
            FINALIZED
                | NO_IMPLICIT
                | NO_REDUNDANT
                | SORTED
                | NORMALIZED_DIVS
                | ALL_EQUALITIES
                | REDUCED_COEFFICIENTS
        );

        let witness = IntVec::zero(&context, 2);
        *data.sample.borrow_mut() = SampleCache::Witness(witness.clone());
        let detached = data.clone_for_write();
        let SampleCache::Witness(detached_witness) = &*detached.sample.borrow() else {
            panic!("clone-for-write must preserve a valid sample")
        };
        assert!(witness.same_allocation(detached_witness));

        data.add_inequality(&integers(&[0, 1]));
        assert!(matches!(*data.sample.borrow(), SampleCache::Unknown));
        assert_eq!(data.facts.get() & FINALIZED, FINALIZED);
        assert_eq!(
            data.facts.get()
                & (NO_IMPLICIT | NO_REDUNDANT | SORTED | ALL_EQUALITIES | REDUCED_COEFFICIENTS),
            0
        );

        *data.sample.borrow_mut() = SampleCache::Witness(witness);
        data.drop_constraints(RelationDim::InputOrSet, 0..1, true);
        assert!(matches!(*data.sample.borrow(), SampleCache::Witness(_)));

        data.insert_dims(RelationDim::InputOrSet, 1, 1);
        assert!(matches!(*data.sample.borrow(), SampleCache::Unknown));
        assert_eq!(data.equalities.cols(), data.layout.constraint_cols());
        assert_eq!(data.inequalities.cols(), data.layout.constraint_cols());
        assert_eq!(data.divisions.cols(), data.layout.division_cols());
    }

    #[test]
    fn relation_cow_drops_hulls_and_every_piece_edit_invalidates_facts() {
        let layout = CoefficientLayout::set(0, 1, 0);
        let hull = CowHandle::new(BasicRelationData::universe(layout));
        let mut relation = RelationData::from_basic(BasicRelationData::universe(layout));
        assert!(relation.simple_hull[0].set(hull.clone()).is_ok());
        assert!(relation.simple_hull[1].set(hull).is_ok());
        assert_eq!(relation.facts.get(), NORMALIZED | DISJOINT);

        let detached = relation.clone_for_write();
        assert_eq!(detached.facts.get(), relation.facts.get());
        assert!(
            detached
                .simple_hull
                .iter()
                .all(|cache| cache.get().is_none())
        );

        relation.map_pieces(|piece| {
            piece.add_equality(&integers(&[0, 1]));
        });
        assert_eq!(relation.facts.get(), 0);
        assert!(
            relation
                .simple_hull
                .iter()
                .all(|cache| cache.get().is_none())
        );
        assert_eq!(relation.pieces[0].get().equalities.rows(), 1);
    }
}
