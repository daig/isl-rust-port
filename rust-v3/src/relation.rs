use crate::aff::Aff;
use crate::int::Int;
use crate::local_space::layout_for_space;
use crate::math::seq;
use crate::space::normalize_range;
use crate::storage::{CoeffCategory, DenseRows, IntVec, RowLayout, realign_values};
use crate::{
    Constraint, ConstraintKind, Context, IntoVal, LocalSpace, MapDim, MapSpace, MultiVal, SetDim,
    SetSpace, Space, SpaceDim, SpaceTuple, Val,
};
use core::cell::{Cell, OnceCell, RefCell};
use core::fmt;
use core::ops::RangeBounds;
use std::rc::Rc;

/// One-bit facts and semantic flags, with the layout of `isl_basic_map::flags`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct BasicMapFlags(u16);

impl BasicMapFlags {
    pub(crate) const FINAL: u16 = 1 << 0;
    pub(crate) const EMPTY: u16 = 1 << 1;
    pub(crate) const NO_IMPLICIT: u16 = 1 << 2;
    pub(crate) const NO_REDUNDANT: u16 = 1 << 3;
    pub(crate) const RATIONAL: u16 = 1 << 4;
    pub(crate) const SORTED: u16 = 1 << 5;
    pub(crate) const NORMALIZED_DIVS: u16 = 1 << 6;
    pub(crate) const ALL_EQUALITIES: u16 = 1 << 7;
    pub(crate) const REDUCED_COEFFICIENTS: u16 = 1 << 8;

    const COORDINATE_FACTS: u16 = Self::SORTED | Self::NORMALIZED_DIVS | Self::REDUCED_COEFFICIENTS;
    const CONSTRAINT_FACTS: u16 = Self::NO_IMPLICIT | Self::NO_REDUNDANT | Self::ALL_EQUALITIES;

    pub(crate) fn contains(self, mask: u16) -> bool {
        self.0 & mask == mask
    }
}

#[derive(Clone, Copy, Debug)]
enum RelationChange {
    ConstraintInserted,
    NumericDomainWidened,
    NumericDomainNarrowed,
    DimensionsInserted,
    CoordinateLayoutChanged,
    DimensionsDropped,
}

/// Context-free basic relation storage. All coefficient rows use the same
/// parameter/input/output/local layout, with an additional denominator for divisions.
#[derive(Clone, Debug)]
pub(crate) struct BasicRelationData {
    n_param: usize,
    n_in: usize,
    n_out: usize,
    pub(crate) eq: DenseRows,
    pub(crate) ineq: DenseRows,
    pub(crate) div: DenseRows,
    pub(crate) flags: Cell<BasicMapFlags>,
    pub(crate) sample: RefCell<Option<Vec<Int>>>,
}

impl BasicRelationData {
    fn new(layout: RowLayout, div: DenseRows) -> Self {
        let columns = layout.constraint_width();
        Self {
            n_param: layout.parameters,
            n_in: layout.inputs,
            n_out: layout.outputs,
            eq: DenseRows::empty(columns),
            ineq: DenseRows::empty(columns),
            flags: Cell::new(BasicMapFlags(if div.rows() == 0 {
                BasicMapFlags::FINAL | BasicMapFlags::NORMALIZED_DIVS
            } else {
                BasicMapFlags::FINAL
            })),
            div,
            sample: RefCell::new(None),
        }
    }

    pub(crate) fn layout(&self) -> RowLayout {
        RowLayout::for_map(self.n_param, self.n_in, self.n_out, self.div.rows())
    }

    pub(crate) fn set_flags(&self, mask: u16) {
        self.flags.set(BasicMapFlags(self.flags.get().0 | mask));
    }

    pub(crate) fn clear_flags(&self, mask: u16) {
        self.flags.set(BasicMapFlags(self.flags.get().0 & !mask));
    }

    fn update_layout(&mut self, layout: RowLayout) {
        self.n_param = layout.parameters;
        self.n_in = layout.inputs;
        self.n_out = layout.outputs;
    }

    /// Promote an inequality with C's ordering: prepend to the equalities and
    /// replace the removed inequality by the last inequality.
    #[allow(dead_code)] // Entry point for equality detection.
    pub(crate) fn inequality_to_equality(&mut self, position: usize) {
        let row = self.ineq.swap_remove_row(position);
        self.eq.prepend_row(row);
        self.clear_flags(
            BasicMapFlags::FINAL
                | BasicMapFlags::NO_REDUNDANT
                | BasicMapFlags::SORTED
                | BasicMapFlags::NORMALIZED_DIVS
                | BasicMapFlags::ALL_EQUALITIES,
        );
        *self.sample.get_mut() = None;
    }

    /// Reserve zeroed coefficient slack and division rows in a geometrically growing
    /// batch. Activating the reserved slots takes constant time; expanding the dense
    /// storage additionally costs the initialization of the new coefficients.
    #[allow(dead_code)] // Entry point for division introduction.
    pub(crate) fn alloc_div(&mut self) -> usize {
        let position = self.div.rows();
        let spare = self
            .eq
            .spare_columns()
            .min(self.ineq.spare_columns())
            .min(self.div.spare_columns())
            .min(self.div.spare_row_count());
        if spare == 0 {
            let count = position.max(1);
            self.eq.reserve_columns(
                self.eq
                    .columns()
                    .checked_add(count)
                    .expect("division layout overflow"),
            );
            self.ineq.reserve_columns(
                self.ineq
                    .columns()
                    .checked_add(count)
                    .expect("division layout overflow"),
            );
            self.div.reserve_columns(
                self.div
                    .columns()
                    .checked_add(count)
                    .expect("division layout overflow"),
            );
            self.div.reserve_zero_rows(count);
        }
        self.eq.insert_columns(self.eq.columns(), 1);
        self.ineq.insert_columns(self.ineq.columns(), 1);
        self.div.insert_columns(self.div.columns(), 1);
        self.div.push_zero_row();
        self.clear_flags(BasicMapFlags::FINAL | BasicMapFlags::NORMALIZED_DIVS);
        *self.sample.get_mut() = None;
        position
    }

    fn insert_columns(&mut self, column: usize, count: usize) {
        self.eq.insert_columns(column, count);
        self.ineq.insert_columns(column, count);
        self.div.insert_columns(column + 1, count);
    }

    fn drop_columns(&mut self, column: usize, count: usize) {
        self.eq.drop_columns(column, count);
        self.ineq.drop_columns(column, count);
        self.div.drop_columns(column + 1, count);
    }

    fn move_columns(&mut self, destination: usize, source: usize, count: usize) {
        self.eq.move_columns(destination, source, count);
        self.ineq.move_columns(destination, source, count);
        self.div.move_columns(destination + 1, source + 1, count);
    }
}

#[derive(Debug)]
pub(crate) struct RelationCore {
    space: Space,
    data: BasicRelationData,
    // A derived view preserves the existing borrowed local_space() API. It is
    // discarded before layout or coefficient mutation and never copied on COW.
    local_space: OnceCell<LocalSpace>,
}

impl Clone for RelationCore {
    fn clone(&self) -> Self {
        let result = Self {
            space: self.space.clone(),
            data: self.data.clone(),
            local_space: OnceCell::new(),
        };
        result.data.clear_flags(BasicMapFlags::FINAL);
        result
    }
}

impl RelationCore {
    fn universe(local_space: LocalSpace) -> Self {
        let layout = local_space.layout();
        let (space, div) = local_space.into_parts();
        Self {
            space,
            data: BasicRelationData::new(layout, div),
            local_space: OnceCell::new(),
        }
    }

    fn empty(local_space: LocalSpace) -> Self {
        let (space, _) = local_space.into_parts();
        let layout = layout_for_space(&space, 0);
        let mut result = Self {
            space,
            data: BasicRelationData::new(layout, DenseRows::empty(layout.constraint_width() + 1)),
            local_space: OnceCell::new(),
        };
        result.data.eq.push_zero_row();
        result.data.eq.row_mut(0)[0] = Int::one();
        result.data.set_flags(BasicMapFlags::EMPTY);
        result
    }

    fn make_mut(core: &mut Rc<Self>) -> &mut Self {
        let core = crate::cow::make_mut(core);
        core.data.clear_flags(BasicMapFlags::FINAL);
        core
    }

    pub(crate) fn space(&self) -> &Space {
        &self.space
    }

    #[allow(dead_code)] // Entry point for context-free relation algorithms.
    pub(crate) fn data(&self) -> &BasicRelationData {
        &self.data
    }

    #[allow(dead_code)] // Entry point for context-free relation algorithms.
    pub(crate) fn data_mut(&mut self) -> &mut BasicRelationData {
        self.local_space.take();
        self.data.clear_flags(BasicMapFlags::FINAL);
        &mut self.data
    }

    fn local_space(&self) -> &LocalSpace {
        self.local_space
            .get_or_init(|| LocalSpace::from_parts(self.space.clone(), self.data.div.clone()))
    }

    fn plain_is_equal(&self, other: &Self) -> bool {
        if self.space != other.space || self.is_rational() != other.is_rational() {
            return false;
        }
        if self.is_explicit_empty() || other.is_explicit_empty() {
            return self.is_explicit_empty() && other.is_explicit_empty();
        }
        self.data.div == other.data.div
            && self.data.eq == other.data.eq
            && self.data.ineq == other.data.ineq
    }

    // Piecewise normalization treats the order of constraint rows and exact
    // duplicates as immaterial. More general redundancy elimination is a
    // separate relation algorithm.
    fn plain_piece_domain_is_equal(&self, other: &Self) -> bool {
        fn rows_equal(left: &DenseRows, right: &DenseRows) -> bool {
            let contains = |rows: &DenseRows, row: &[Int]| {
                (0..rows.rows()).any(|position| rows.row(position) == row)
            };
            (0..left.rows()).all(|position| contains(right, left.row(position)))
                && (0..right.rows()).all(|position| contains(left, right.row(position)))
        }
        self.space == other.space
            && self.is_rational() == other.is_rational()
            && self.data.div == other.data.div
            && rows_equal(&self.data.eq, &other.data.eq)
            && rows_equal(&self.data.ineq, &other.data.ineq)
    }

    fn is_plainly_disjoint(&self, other: &Self) -> bool {
        if self.is_explicit_empty() || other.is_explicit_empty() {
            return true;
        }
        if self.space != other.space || self.data.div != other.data.div {
            return false;
        }
        (0..self.data.eq.rows()).any(|left_row| {
            let left = self.data.eq.row(left_row);
            (0..other.data.eq.rows()).any(|right_row| {
                let right = other.data.eq.row(right_row);
                left[1..] == right[1..] && left[0] != right[0]
            })
        })
    }

    fn is_rational(&self) -> bool {
        self.data.flags.get().contains(BasicMapFlags::RATIONAL)
    }

    fn is_explicit_empty(&self) -> bool {
        self.data.flags.get().contains(BasicMapFlags::EMPTY)
    }

    fn has_canonical_empty_constraint(&self) -> bool {
        self.data.eq.rows() == 1
            && self.data.ineq.rows() == 0
            && self.data.div.rows() == 0
            && self.data.eq.row(0)[0] == 1
            && self.data.eq.row(0)[1..].iter().all(Int::is_zero)
    }

    fn set_rational(&mut self, rational: bool) {
        if self.is_rational() == rational {
            return;
        }
        if rational {
            self.data.set_flags(BasicMapFlags::RATIONAL);
            self.invalidate(RelationChange::NumericDomainWidened);
        } else {
            self.data.clear_flags(BasicMapFlags::RATIONAL);
            self.invalidate(RelationChange::NumericDomainNarrowed);
        }
    }

    fn invalidate(&self, change: RelationChange) {
        use BasicMapFlags as F;
        let mask = match change {
            RelationChange::ConstraintInserted | RelationChange::DimensionsDropped => {
                F::CONSTRAINT_FACTS | F::COORDINATE_FACTS
            }
            RelationChange::NumericDomainWidened | RelationChange::NumericDomainNarrowed => {
                F::CONSTRAINT_FACTS | F::REDUCED_COEFFICIENTS
            }
            RelationChange::DimensionsInserted => 0,
            RelationChange::CoordinateLayoutChanged => F::COORDINATE_FACTS,
        };
        self.data.clear_flags(F::FINAL | mask);

        // Dropping coefficients can invalidate an emptiness proof. Widening
        // the numeric domain can also restore feasibility. An explicit
        // contradiction in canonical form remains empty in either case.
        if matches!(
            change,
            RelationChange::DimensionsDropped | RelationChange::NumericDomainWidened
        ) && !self.has_canonical_empty_constraint()
        {
            self.data.clear_flags(F::EMPTY);
        }
        // Samples use the positional coefficient layout. As in C's allocating
        // dimension-map path, discard them on coordinate changes. A metadata-only
        // operation can leave the layout and the saved sample intact.
        let mut sample = self.data.sample.borrow_mut();
        if !matches!(change, RelationChange::NumericDomainWidened)
            || sample.as_ref().is_some_and(Vec::is_empty)
        {
            *sample = None;
        }
    }

    fn add_constraint(core: &mut Rc<Self>, constraint: Constraint) {
        assert_eq!(
            core.space(),
            constraint.local_space().space(),
            "constraint has a different space"
        );
        if core.is_explicit_empty() {
            return;
        }
        let (local_space, kind, coefficients) = constraint.into_parts();
        assert!(
            core.data.div == *local_space.divisions(),
            "constraint has a different local space"
        );
        let core = Self::make_mut(core);
        match kind {
            ConstraintKind::Equality => core.data.eq.push(coefficients),
            ConstraintKind::Inequality => core.data.ineq.push(coefficients),
        }
        core.invalidate(RelationChange::ConstraintInserted);
    }

    fn constraints(&self) -> Vec<Constraint> {
        let mut result = Vec::with_capacity(self.data.eq.rows() + self.data.ineq.rows());
        for row in 0..self.data.eq.rows() {
            result.push(Constraint::equality(
                self.local_space().clone(),
                IntVec::from_ints(self.space.ctx(), self.data.eq.row(row).to_vec()),
            ));
        }
        for row in 0..self.data.ineq.rows() {
            result.push(Constraint::inequality(
                self.local_space().clone(),
                IntVec::from_ints(self.space.ctx(), self.data.ineq.row(row).to_vec()),
            ));
        }
        result
    }

    fn sync_layout(&mut self) {
        self.data
            .update_layout(layout_for_space(&self.space, self.data.div.rows()));
    }

    fn insert_dims(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        self.local_space.take();
        if count == 0 {
            self.space.insert_dims_mut(dimension, position, count);
            return;
        }
        let column = relation_column(self.data.layout(), dimension, position);
        self.space.insert_dims_mut(dimension, position, count);
        self.data.insert_columns(column, count);
        self.sync_layout();
        self.invalidate(RelationChange::DimensionsInserted);
    }

    fn drop_dims(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        self.local_space.take();
        if count == 0 {
            self.space.drop_dims_mut(dimension, position, count);
            return;
        }
        let column = relation_column(self.data.layout(), dimension, position);
        self.space.drop_dims_mut(dimension, position, count);
        self.data.drop_columns(column, count);
        self.sync_layout();
        self.invalidate(RelationChange::DimensionsDropped);
    }

    fn drop_local_divs(&mut self, position: usize, count: usize) {
        if count == 0 {
            return;
        }
        let end = position
            .checked_add(count)
            .expect("local division range overflow");
        assert!(
            end <= self.data.div.rows(),
            "local division range out of bounds"
        );
        let column = self.data.layout().range(CoeffCategory::Local, 1).start + position;
        self.local_space.take();
        self.data.drop_columns(column, count);
        self.data.div.drop_rows(position, count);
        self.invalidate(RelationChange::DimensionsDropped);
    }

    fn move_dims(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        if relation_move_is_identity(
            &self.space,
            destination,
            destination_position,
            source,
            source_position,
            count,
        ) {
            return;
        }
        self.local_space.take();
        if count == 0 {
            self.space.move_dims_mut(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
            return;
        }
        let source_column = relation_column(self.data.layout(), source, source_position);
        let destination_column =
            relation_column(self.data.layout(), destination, destination_position);
        self.space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        self.data
            .move_columns(destination_column, source_column, count);
        self.sync_layout();
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }

    fn align_params_to_mut(&mut self, model: &Space) {
        self.space.ctx().assert_same(model.ctx());
        self.local_space.take();
        let source_params = self.space.n_param();
        let reordering = self.space.align_params_to_mut(model);
        self.data.eq.realign_columns(
            1,
            source_params,
            reordering.destination_len,
            &reordering.positions,
        );
        self.data.ineq.realign_columns(
            1,
            source_params,
            reordering.destination_len,
            &reordering.positions,
        );
        self.data.div.realign_columns(
            2,
            source_params,
            reordering.destination_len,
            &reordering.positions,
        );
        self.sync_layout();
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }
}

fn relation_move_is_identity(
    space: &Space,
    destination: SpaceDim,
    destination_position: usize,
    source: SpaceDim,
    source_position: usize,
    count: usize,
) -> bool {
    if count == 0 {
        return false;
    }
    let source_end = source_position
        .checked_add(count)
        .expect("source dimension range overflow");
    let source_size = space
        .dim(source)
        .expect("source dimension category is invalid for this relation");
    assert!(
        source_end <= source_size,
        "source dimension range out of bounds"
    );
    destination == source && destination_position == source_position
}

fn set_dimension(dimension: SetDim) -> SpaceDim {
    match dimension {
        SetDim::Param => SpaceDim::Param,
        SetDim::Set => SpaceDim::Set,
    }
}

fn map_dimension(dimension: MapDim) -> SpaceDim {
    match dimension {
        MapDim::Param => SpaceDim::Param,
        MapDim::In => SpaceDim::In,
        MapDim::Out => SpaceDim::Out,
    }
}

fn relation_column(layout: RowLayout, dimension: SpaceDim, position: usize) -> usize {
    let category = match dimension {
        SpaceDim::Param => CoeffCategory::Param,
        SpaceDim::In => CoeffCategory::In,
        SpaceDim::Set | SpaceDim::Out => CoeffCategory::Out,
    };
    let range = layout.range(category, 1);
    assert!(position <= range.len(), "dimension position out of bounds");
    range.start + position
}

/// A conjunction of affine constraints over a set space.
#[derive(Clone)]
pub struct BasicSet {
    core: Rc<RelationCore>,
}

impl BasicSet {
    #[must_use]
    pub fn universe(space: SetSpace) -> Self {
        Self::from_local_space(LocalSpace::from(space.into_space()))
    }

    #[must_use]
    pub fn empty(space: SetSpace) -> Self {
        let local_space = LocalSpace::from(space.into_space());
        Self {
            core: crate::cow::new(RelationCore::empty(local_space)),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `local_space` is not set-shaped.
    pub fn from_local_space(local_space: LocalSpace) -> Self {
        assert!(local_space.is_set(), "basic set requires a set local space");
        Self {
            core: crate::cow::new(RelationCore::universe(local_space)),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn from_constraints(local_space: LocalSpace, constraints: Vec<Constraint>) -> Self {
        for constraint in &constraints {
            local_space.ctx().assert_same(constraint.ctx());
        }
        let mut result = Self::from_local_space(local_space);
        for constraint in constraints {
            result = result.add_constraint(constraint);
        }
        result
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space().ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        self.core.space()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace {
        self.core.local_space()
    }
    /// Returns the affine argument of a local integer division.
    ///
    /// This is the set-shaped `isl_basic_set_get_div` operation. Unlike
    /// [`LocalSpace::div`], C requires every local division on a basic set to
    /// have an explicit representation before extracting any one of them.
    ///
    /// # Panics
    ///
    /// Panics if any local division is unknown or `position` is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn local_div(&self, position: usize) -> Aff {
        assert!(
            self.local_space().divs_known(),
            "some local division expressions are unknown"
        );
        self.local_space().div(position)
    }

    #[must_use]
    pub fn n_equality(&self) -> usize {
        self.core.data.eq.rows()
    }

    #[must_use]
    pub fn n_inequality(&self) -> usize {
        self.core.data.ineq.rows()
    }

    #[must_use]
    pub fn constraints(&self) -> Vec<Constraint> {
        self.core.constraints()
    }

    #[must_use]
    pub fn is_rational(&self) -> bool {
        self.core.is_rational()
    }

    #[must_use]
    pub fn is_explicit_empty(&self) -> bool {
        self.core.is_explicit_empty()
    }

    #[must_use]
    pub fn is_universe(&self) -> bool {
        !self.is_explicit_empty() && self.n_equality() == 0 && self.n_inequality() == 0
    }

    #[must_use]
    pub fn add_constraint(mut self, constraint: Constraint) -> Self {
        self.ctx().assert_same(constraint.ctx());
        RelationCore::add_constraint(&mut self.core, constraint);
        self
    }

    #[must_use]
    pub fn set_rational(mut self, rational: bool) -> Self {
        if self.is_rational() != rational {
            RelationCore::make_mut(&mut self.core).set_rational(rational);
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not set-shaped or the resulting dimension count overflows.
    pub fn add_set_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::Set)
            .expect("basic set must have a set tuple");
        self.insert_set_dims(position, count)
    }

    #[must_use]
    pub fn insert_params(mut self, position: usize, count: usize) -> Self {
        RelationCore::make_mut(&mut self.core).insert_dims(SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    pub fn insert_set_dims(mut self, position: usize, count: usize) -> Self {
        RelationCore::make_mut(&mut self.core).insert_dims(SpaceDim::Set, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        let mut result = self;
        RelationCore::make_mut(&mut result.core).drop_dims(SpaceDim::Param, position, count);
        result
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not set-shaped or `range` is out of bounds.
    pub fn remove_set_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Set)
            .expect("basic set must have a set tuple");
        let (position, count) = normalize_range(size, range);
        let mut result = self;
        RelationCore::make_mut(&mut result.core).drop_dims(SpaceDim::Set, position, count);
        result
    }

    #[must_use]
    #[track_caller]
    pub fn remove_local_divs(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.core.data.div.rows(), range);
        let mut result = self;
        RelationCore::make_mut(&mut result.core).drop_local_divs(position, count);
        result
    }

    #[must_use]
    #[track_caller]
    pub fn move_dims(
        mut self,
        destination: (SetDim, usize),
        source: (SetDim, usize),
        count: usize,
    ) -> Self {
        if relation_move_is_identity(
            self.space(),
            set_dimension(destination.0),
            destination.1,
            set_dimension(source.0),
            source.1,
            count,
        ) {
            return self;
        }
        RelationCore::make_mut(&mut self.core).move_dims(
            set_dimension(destination.0),
            destination.1,
            set_dimension(source.0),
            source.1,
            count,
        );
        self
    }

    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    pub(crate) fn from_core(core: Rc<RelationCore>) -> Self {
        assert!(core.space.is_set(), "basic set requires set-shaped core");
        Self { core }
    }

    #[allow(dead_code)] // Entry point for shared basic map algorithms.
    pub(crate) fn into_core(self) -> Rc<RelationCore> {
        self.core
    }

    /// Internal C `bset_to_bmap` reinterpretation, preserving the set-shaped space.
    #[allow(dead_code)] // Entry point for shared basic map algorithms.
    pub(crate) fn into_basic_map(self) -> BasicMap {
        BasicMap::from_core(self.into_core())
    }
}

impl fmt::Debug for BasicSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BasicSet")
            .field("local_space", self.core.local_space())
            .field("equalities", &self.core.data.eq)
            .field("inequalities", &self.core.data.ineq)
            .field("flags", &self.core.data.flags)
            .finish()
    }
}

/// A conjunction of affine constraints over a map space.
#[derive(Clone)]
pub struct BasicMap {
    core: Rc<RelationCore>,
}

impl BasicMap {
    #[must_use]
    pub fn universe(space: MapSpace) -> Self {
        Self::from_local_space(LocalSpace::from(space.into_space()))
    }

    #[must_use]
    pub fn empty(space: MapSpace) -> Self {
        let local_space = LocalSpace::from(space.into_space());
        Self {
            core: crate::cow::new(RelationCore::empty(local_space)),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `local_space` is not map-shaped.
    pub fn from_local_space(local_space: LocalSpace) -> Self {
        assert!(
            local_space.space().is_map(),
            "basic map requires a map local space"
        );
        Self {
            core: crate::cow::new(RelationCore::universe(local_space)),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn from_constraints(local_space: LocalSpace, constraints: Vec<Constraint>) -> Self {
        for constraint in &constraints {
            local_space.ctx().assert_same(constraint.ctx());
        }
        let mut result = Self::from_local_space(local_space);
        for constraint in constraints {
            result = result.add_constraint(constraint);
        }
        result
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space().ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        self.core.space()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace {
        self.core.local_space()
    }

    #[must_use]
    pub fn n_equality(&self) -> usize {
        self.core.data.eq.rows()
    }

    #[must_use]
    pub fn n_inequality(&self) -> usize {
        self.core.data.ineq.rows()
    }

    #[must_use]
    pub fn constraints(&self) -> Vec<Constraint> {
        self.core.constraints()
    }

    #[must_use]
    pub fn is_rational(&self) -> bool {
        self.core.is_rational()
    }

    #[must_use]
    pub fn is_explicit_empty(&self) -> bool {
        self.core.is_explicit_empty()
    }

    #[must_use]
    pub fn is_universe(&self) -> bool {
        !self.is_explicit_empty() && self.n_equality() == 0 && self.n_inequality() == 0
    }

    #[must_use]
    pub fn add_constraint(mut self, constraint: Constraint) -> Self {
        self.ctx().assert_same(constraint.ctx());
        RelationCore::add_constraint(&mut self.core, constraint);
        self
    }

    #[must_use]
    pub fn set_rational(mut self, rational: bool) -> Self {
        if self.is_rational() != rational {
            RelationCore::make_mut(&mut self.core).set_rational(rational);
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting domain dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::In)
            .expect("basic map must have a domain tuple");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting range dimension count overflows.
    pub fn add_range_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::Out)
            .expect("basic map must have a range tuple");
        self.insert_range_dims(position, count)
    }

    #[must_use]
    pub fn insert_params(mut self, position: usize, count: usize) -> Self {
        RelationCore::make_mut(&mut self.core).insert_dims(SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    pub fn insert_domain_dims(mut self, position: usize, count: usize) -> Self {
        RelationCore::make_mut(&mut self.core).insert_dims(SpaceDim::In, position, count);
        self
    }

    #[must_use]
    pub fn insert_range_dims(mut self, position: usize, count: usize) -> Self {
        RelationCore::make_mut(&mut self.core).insert_dims(SpaceDim::Out, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        let mut result = self;
        RelationCore::make_mut(&mut result.core).drop_dims(SpaceDim::Param, position, count);
        result
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its domain tuple.
    pub fn remove_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("basic map must have a domain tuple");
        let (position, count) = normalize_range(size, range);
        let mut result = self;
        RelationCore::make_mut(&mut result.core).drop_dims(SpaceDim::In, position, count);
        result
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn remove_range_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("basic map must have a range tuple");
        let (position, count) = normalize_range(size, range);
        let mut result = self;
        RelationCore::make_mut(&mut result.core).drop_dims(SpaceDim::Out, position, count);
        result
    }

    #[must_use]
    #[track_caller]
    pub fn remove_local_divs(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.core.data.div.rows(), range);
        let mut result = self;
        RelationCore::make_mut(&mut result.core).drop_local_divs(position, count);
        result
    }

    #[must_use]
    #[track_caller]
    pub fn move_dims(
        mut self,
        destination: (MapDim, usize),
        source: (MapDim, usize),
        count: usize,
    ) -> Self {
        if relation_move_is_identity(
            self.space(),
            map_dimension(destination.0),
            destination.1,
            map_dimension(source.0),
            source.1,
            count,
        ) {
            return self;
        }
        RelationCore::make_mut(&mut self.core).move_dims(
            map_dimension(destination.0),
            destination.1,
            map_dimension(source.0),
            source.1,
            count,
        );
        self
    }

    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    pub(crate) fn from_core(core: Rc<RelationCore>) -> Self {
        Self { core }
    }

    #[allow(dead_code)] // Entry point for shared basic map algorithms.
    pub(crate) fn into_core(self) -> Rc<RelationCore> {
        self.core
    }

    /// Recover the typed set handle after a shared map algorithm.
    #[allow(dead_code)] // Entry point for shared basic map algorithms.
    pub(crate) fn into_basic_set(self) -> BasicSet {
        BasicSet::from_core(self.into_core())
    }
}

impl fmt::Debug for BasicMap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BasicMap")
            .field("local_space", self.core.local_space())
            .field("equalities", &self.core.data.eq)
            .field("inequalities", &self.core.data.ineq)
            .field("flags", &self.core.data.flags)
            .finish()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct UnionMapFlags(u8);

impl UnionMapFlags {
    const DISJOINT: u8 = 1 << 0;
    const NORMALIZED: u8 = 1 << 1;

    fn contains(self, mask: u8) -> bool {
        self.0 & mask == mask
    }
}

#[derive(Debug)]
struct UnionMemo {
    simple_hulls: RefCell<[Option<Rc<RelationCore>>; 2]>,
}

impl UnionMemo {
    fn not_computed() -> Self {
        Self {
            simple_hulls: RefCell::new([None, None]),
        }
    }

    fn invalidate(&self) {
        *self.simple_hulls.borrow_mut() = [None, None];
    }
}

#[derive(Debug)]
pub(crate) struct UnionCore {
    space: Space,
    disjuncts: Vec<Rc<RelationCore>>,
    flags: Cell<UnionMapFlags>,
    memo: UnionMemo,
}

impl Clone for UnionCore {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            disjuncts: self.disjuncts.clone(),
            flags: self.flags.clone(),
            memo: UnionMemo::not_computed(),
        }
    }
}

impl UnionCore {
    fn empty(space: Space) -> Self {
        Self {
            space,
            disjuncts: Vec::new(),
            flags: Cell::new(UnionMapFlags(
                UnionMapFlags::DISJOINT | UnionMapFlags::NORMALIZED,
            )),
            memo: UnionMemo::not_computed(),
        }
    }

    fn singleton(space: Space, disjunct: Rc<RelationCore>) -> Self {
        Self {
            space,
            disjuncts: vec![disjunct],
            flags: Cell::new(UnionMapFlags(UnionMapFlags::DISJOINT)),
            memo: UnionMemo::not_computed(),
        }
    }

    fn is_disjoint(&self) -> bool {
        self.flags.get().contains(UnionMapFlags::DISJOINT)
    }

    fn make_mut(core: &mut Rc<Self>) -> &mut Self {
        let core = crate::cow::make_mut(core);
        core.memo.invalidate();
        core
    }

    #[cfg(test)]
    fn mark_disjoint(&self) {
        self.flags
            .set(UnionMapFlags(self.flags.get().0 | UnionMapFlags::DISJOINT));
    }

    fn invalidate_after_disjunct_change(&self) {
        self.flags.set(UnionMapFlags(if self.disjuncts.len() <= 1 {
            UnionMapFlags::DISJOINT
        } else {
            0
        }));
    }

    fn clear_normalized(&self) {
        self.flags.set(UnionMapFlags(
            self.flags.get().0 & !UnionMapFlags::NORMALIZED,
        ));
    }

    fn plain_is_equal(&self, other: &Self) -> bool {
        self.space == other.space
            && self.disjuncts.len() == other.disjuncts.len()
            && self
                .disjuncts
                .iter()
                .zip(&other.disjuncts)
                .all(|(left, right)| Rc::ptr_eq(left, right) || left.plain_is_equal(right))
    }
}

/// A finite ordered union of basic sets.
#[derive(Clone)]
pub struct Set {
    core: Rc<UnionCore>,
}

impl Set {
    pub(crate) fn from_core(core: Rc<UnionCore>) -> Self {
        assert!(core.space.is_set(), "set requires set-shaped core");
        Self { core }
    }

    #[allow(dead_code)] // Entry point for shared map algorithms.
    pub(crate) fn into_core(self) -> Rc<UnionCore> {
        self.core
    }

    /// Internal C `set_to_map` reinterpretation, preserving the set-shaped space.
    #[allow(dead_code)] // Entry point for shared map algorithms.
    pub(crate) fn into_map(self) -> Map {
        Map::from_core(self.into_core())
    }

    #[must_use]
    pub fn empty(space: SetSpace) -> Self {
        Self {
            core: crate::cow::new(UnionCore::empty(space.into_space())),
        }
    }

    #[must_use]
    pub fn universe(space: SetSpace) -> Self {
        Self::from_basic_set(BasicSet::universe(space))
    }

    #[must_use]
    pub fn from_basic_set(basic: BasicSet) -> Self {
        if basic.is_explicit_empty() {
            let space = SetSpace::try_from_space(basic.space().clone()).expect("checked set space");
            return Self::empty(space);
        }
        let space = basic.space().clone();
        let core = basic.core;
        Self {
            core: crate::cow::new(UnionCore::singleton(space, core)),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        &self.core.space
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.disjuncts.is_empty()
    }

    #[must_use]
    pub fn n_basic_set(&self) -> usize {
        self.core.disjuncts.len()
    }

    #[must_use]
    pub fn is_disjoint(&self) -> bool {
        self.core.is_disjoint()
    }

    #[must_use]
    pub fn basic_sets(&self) -> impl ExactSizeIterator<Item = BasicSet> + '_ {
        self.core.disjuncts.iter().cloned().map(|core| {
            crate::cow::record_iterator_item();
            BasicSet::from_core(core)
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `basic` has a different space.
    pub fn add_basic_set(mut self, basic: BasicSet) -> Self {
        self.ctx().assert_same(basic.ctx());
        assert_eq!(
            self.space(),
            basic.space(),
            "basic set has a different space"
        );
        if basic.is_explicit_empty() {
            return self;
        }
        let core = UnionCore::make_mut(&mut self.core);
        core.disjuncts.push(basic.core);
        core.invalidate_after_disjunct_change();
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not set-shaped or the resulting dimension count overflows.
    pub fn add_set_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::Set)
            .expect("set must have a set tuple");
        self.insert_set_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::Param, position, count),
            |core| core.insert_dims(SpaceDim::Param, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_set_dims(self, position: usize, count: usize) -> Self {
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::Set, position, count),
            |core| core.insert_dims(SpaceDim::Set, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::Param, position, count),
            |core| core.drop_dims(SpaceDim::Param, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not set-shaped or `range` is out of bounds.
    pub fn remove_set_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Set)
            .expect("set must have a set tuple");
        let (position, count) = normalize_range(size, range);
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::Set, position, count),
            |core| core.drop_dims(SpaceDim::Set, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn move_dims(
        self,
        destination: (SetDim, usize),
        source: (SetDim, usize),
        count: usize,
    ) -> Self {
        let destination_dimension = set_dimension(destination.0);
        let source_dimension = set_dimension(source.0);
        if relation_move_is_identity(
            self.space(),
            destination_dimension,
            destination.1,
            source_dimension,
            source.1,
            count,
        ) {
            return self;
        }
        self.surgery(
            |space| {
                space.move_dims_mut(
                    destination_dimension,
                    destination.1,
                    source_dimension,
                    source.1,
                    count,
                );
            },
            |core| {
                core.move_dims(
                    destination_dimension,
                    destination.1,
                    source_dimension,
                    source.1,
                    count,
                );
            },
        )
    }

    fn surgery(
        mut self,
        update_space: impl FnOnce(&mut Space),
        update_relation: impl Fn(&mut RelationCore),
    ) -> Self {
        let core = UnionCore::make_mut(&mut self.core);
        update_space(&mut core.space);
        for disjunct in &mut core.disjuncts {
            update_relation(RelationCore::make_mut(disjunct));
        }
        core.clear_normalized();
        self
    }

    pub(crate) fn reset_equal_dim_space(&mut self, space: Space) {
        let core = UnionCore::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            let disjunct = crate::cow::make_mut(disjunct);
            disjunct.local_space.take();
            disjunct.space = space.clone();
        }
        core.space = space;
    }

    pub(crate) fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = UnionCore::make_mut(&mut self.core);
        core.space.insert_dims_mut(dimension, position, count);
        for disjunct in &mut core.disjuncts {
            RelationCore::make_mut(disjunct).insert_dims(dimension, position, count);
        }
        core.clear_normalized();
    }

    pub(crate) fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = UnionCore::make_mut(&mut self.core);
        core.space.drop_dims_mut(dimension, position, count);
        for disjunct in &mut core.disjuncts {
            RelationCore::make_mut(disjunct).drop_dims(dimension, position, count);
        }
        core.clear_normalized();
    }

    pub(crate) fn move_dims_mut(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        let core = UnionCore::make_mut(&mut self.core);
        core.space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        for disjunct in &mut core.disjuncts {
            RelationCore::make_mut(disjunct).move_dims(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
        }
        core.clear_normalized();
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        UnionCore::make_mut(&mut self.core).mark_disjoint();
        self
    }

    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    pub(crate) fn is_plainly_disjoint(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        assert_eq!(self.space(), other.space(), "set spaces do not match");
        self.core.disjuncts.iter().all(|left| {
            other
                .core
                .disjuncts
                .iter()
                .all(|right| left.is_plainly_disjoint(right))
        })
    }

    /// Compare unions of piece domains by their basic disjuncts, ignoring
    /// order and exact duplicate disjuncts. Full C normalization also
    /// eliminates redundant constraints, which requires the relation solver.
    pub(crate) fn plain_union_is_equal(left: &[&Self], right: &[&Self]) -> bool {
        let left = left
            .iter()
            .flat_map(|set| &set.core.disjuncts)
            .filter(|basic| !basic.is_explicit_empty());
        let right = right
            .iter()
            .flat_map(|set| &set.core.disjuncts)
            .filter(|basic| !basic.is_explicit_empty());
        left.clone().all(|basic| {
            right
                .clone()
                .any(|other| Rc::ptr_eq(basic, other) || basic.plain_piece_domain_is_equal(other))
        }) && right.clone().all(|basic| {
            left.clone()
                .any(|other| Rc::ptr_eq(basic, other) || basic.plain_piece_domain_is_equal(other))
        })
    }

    pub(crate) fn append_same_space_mut(&mut self, other: Self) {
        self.ctx().assert_same(other.ctx());
        assert_eq!(self.space(), other.space(), "set spaces do not match");
        if other.is_empty() {
            return;
        }
        let other_core = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = UnionCore::make_mut(&mut self.core);
        core.disjuncts.extend(other_core.disjuncts);
        core.invalidate_after_disjunct_change();
    }

    pub(crate) fn append_same_space(mut self, other: Self) -> Self {
        self.append_same_space_mut(other);
        self
    }

    pub(crate) fn align_params_to(mut self, model: &Space) -> Self {
        self.align_params_to_mut(model);
        self
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &Space) {
        self.ctx().assert_same(model.ctx());
        if crate::aff::parameters_match(self.space(), model) {
            return;
        }
        let core = UnionCore::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        for disjunct in &mut core.disjuncts {
            RelationCore::make_mut(disjunct).align_params_to_mut(model);
        }
        core.clear_normalized();
    }
}

impl fmt::Debug for Set {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Set")
            .field("space", &self.core.space)
            .field("disjuncts", &self.core.disjuncts)
            .field("disjoint", &self.core.is_disjoint())
            .finish_non_exhaustive()
    }
}

/// A finite ordered union of basic maps.
#[derive(Clone)]
pub struct Map {
    core: Rc<UnionCore>,
}

impl Map {
    pub(crate) fn from_core(core: Rc<UnionCore>) -> Self {
        Self { core }
    }

    #[allow(dead_code)] // Entry point for shared map algorithms.
    pub(crate) fn into_core(self) -> Rc<UnionCore> {
        self.core
    }

    /// Recover the typed set handle after a shared map algorithm.
    #[allow(dead_code)] // Entry point for shared map algorithms.
    pub(crate) fn into_set(self) -> Set {
        Set::from_core(self.into_core())
    }

    #[must_use]
    pub fn empty(space: MapSpace) -> Self {
        Self {
            core: crate::cow::new(UnionCore::empty(space.into_space())),
        }
    }

    #[must_use]
    pub fn universe(space: MapSpace) -> Self {
        Self::from_basic_map(BasicMap::universe(space))
    }

    #[must_use]
    pub fn from_basic_map(basic: BasicMap) -> Self {
        if basic.is_explicit_empty() {
            return Self::from_core(crate::cow::new(UnionCore::empty(basic.space().clone())));
        }
        let space = basic.space().clone();
        let core = basic.core;
        Self {
            core: crate::cow::new(UnionCore::singleton(space, core)),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        &self.core.space
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.disjuncts.is_empty()
    }

    #[must_use]
    pub fn n_basic_map(&self) -> usize {
        self.core.disjuncts.len()
    }

    #[must_use]
    pub fn is_disjoint(&self) -> bool {
        self.core.is_disjoint()
    }

    #[must_use]
    pub fn basic_maps(&self) -> impl ExactSizeIterator<Item = BasicMap> + '_ {
        self.core.disjuncts.iter().cloned().map(|core| {
            crate::cow::record_iterator_item();
            BasicMap::from_core(core)
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `basic` has a different space.
    pub fn add_basic_map(mut self, basic: BasicMap) -> Self {
        self.ctx().assert_same(basic.ctx());
        assert_eq!(
            self.space(),
            basic.space(),
            "basic map has a different space"
        );
        if basic.is_explicit_empty() {
            return self;
        }
        let core = UnionCore::make_mut(&mut self.core);
        core.disjuncts.push(basic.core);
        core.invalidate_after_disjunct_change();
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting domain dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::In)
            .expect("map must have a domain tuple");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting range dimension count overflows.
    pub fn add_range_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::Out)
            .expect("map must have a range tuple");
        self.insert_range_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::Param, position, count),
            |core| core.insert_dims(SpaceDim::Param, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(self, position: usize, count: usize) -> Self {
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::In, position, count),
            |core| core.insert_dims(SpaceDim::In, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_range_dims(self, position: usize, count: usize) -> Self {
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::Out, position, count),
            |core| core.insert_dims(SpaceDim::Out, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::Param, position, count),
            |core| core.drop_dims(SpaceDim::Param, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its domain tuple.
    pub fn remove_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("map must have a domain tuple");
        let (position, count) = normalize_range(size, range);
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::In, position, count),
            |core| core.drop_dims(SpaceDim::In, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn remove_range_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("map must have a range tuple");
        let (position, count) = normalize_range(size, range);
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::Out, position, count),
            |core| core.drop_dims(SpaceDim::Out, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn move_dims(
        self,
        destination: (MapDim, usize),
        source: (MapDim, usize),
        count: usize,
    ) -> Self {
        let destination_dimension = map_dimension(destination.0);
        let source_dimension = map_dimension(source.0);
        if relation_move_is_identity(
            self.space(),
            destination_dimension,
            destination.1,
            source_dimension,
            source.1,
            count,
        ) {
            return self;
        }
        self.surgery(
            |space| {
                space.move_dims_mut(
                    destination_dimension,
                    destination.1,
                    source_dimension,
                    source.1,
                    count,
                );
            },
            |core| {
                core.move_dims(
                    destination_dimension,
                    destination.1,
                    source_dimension,
                    source.1,
                    count,
                );
            },
        )
    }

    fn surgery(
        mut self,
        update_space: impl FnOnce(&mut Space),
        update_relation: impl Fn(&mut RelationCore),
    ) -> Self {
        let core = UnionCore::make_mut(&mut self.core);
        update_space(&mut core.space);
        for disjunct in &mut core.disjuncts {
            update_relation(RelationCore::make_mut(disjunct));
        }
        core.clear_normalized();
        self
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        UnionCore::make_mut(&mut self.core).mark_disjoint();
        self
    }

    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    pub(crate) fn append_same_space_mut(&mut self, other: Self) {
        self.ctx().assert_same(other.ctx());
        assert_eq!(self.space(), other.space(), "map spaces do not match");
        if other.is_empty() {
            return;
        }
        let other_core = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = UnionCore::make_mut(&mut self.core);
        core.disjuncts.extend(other_core.disjuncts);
        core.invalidate_after_disjunct_change();
    }

    pub(crate) fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if crate::aff::parameters_match(self.space(), model) {
            return self;
        }
        let core = UnionCore::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        for disjunct in &mut core.disjuncts {
            RelationCore::make_mut(disjunct).align_params_to_mut(model);
        }
        core.clear_normalized();
        self
    }
}

impl fmt::Debug for Map {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Map")
            .field("space", &self.core.space)
            .field("disjuncts", &self.core.disjuncts)
            .field("disjoint", &self.core.is_disjoint())
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Debug)]
enum PointRepr {
    Void,
    Coordinates {
        denominator: Int,
        numerators: Vec<Int>,
    },
}

#[derive(Clone, Debug)]
struct PointCore {
    space: Space,
    repr: PointRepr,
}

/// A rational point or the distinguished void point in a set space.
#[derive(Clone)]
pub struct Point {
    core: Rc<PointCore>,
}

impl Point {
    #[must_use]
    pub fn void(space: SetSpace) -> Self {
        Self {
            core: crate::cow::new(PointCore {
                space: space.into_space(),
                repr: PointRepr::Void,
            }),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if arities differ, or the denominator is not a finite nonzero integer.
    pub fn new(space: SetSpace, denominator: impl IntoVal, numerators: IntVec) -> Self {
        space.ctx().assert_same(numerators.ctx());
        let runtime = space.into_space();
        let denominator = denominator.into_val(runtime.ctx());
        let Some((denominator, unit)) = denominator.finite_parts() else {
            panic!("point denominator must be finite");
        };
        assert_eq!(unit, &1, "point denominator must be an integer");
        assert_ne!(denominator, &0, "point denominator must be nonzero");
        let arity = runtime.n_param()
            + runtime
                .tuple_dim(SpaceTuple::Set)
                .expect("checked set space");
        assert_eq!(
            arity,
            numerators.len(),
            "point parameter and coordinate arity mismatch"
        );
        let (denominator, numerators) =
            normalize_point(denominator.clone(), numerators.into_values());
        Self {
            core: crate::cow::new(PointCore {
                space: runtime,
                repr: PointRepr::Coordinates {
                    denominator,
                    numerators,
                },
            }),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        &self.core.space
    }

    #[must_use]
    pub fn is_void(&self) -> bool {
        matches!(self.core.repr, PointRepr::Void)
    }

    #[must_use]
    pub fn denominator(&self) -> Option<Val> {
        match &self.core.repr {
            PointRepr::Void => None,
            PointRepr::Coordinates { denominator, .. } => {
                Some(Val::from_integer(self.ctx(), denominator.clone()))
            }
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this is a void point, the dimension category is invalid, or `position` is out of bounds.
    pub fn coordinate(&self, dimension: SetDim, position: usize) -> Val {
        let offset = match dimension {
            SetDim::Param => {
                assert!(
                    position < self.space().n_param(),
                    "point parameter out of bounds"
                );
                position
            }
            SetDim::Set => {
                let arity = self
                    .space()
                    .tuple_dim(SpaceTuple::Set)
                    .expect("point set space");
                assert!(position < arity, "point coordinate out of bounds");
                self.space().n_param() + position
            }
        };
        match &self.core.repr {
            PointRepr::Void => panic!("void point has no coordinates"),
            PointRepr::Coordinates {
                denominator,
                numerators,
            } => Val::from_integers(self.ctx(), numerators[offset].clone(), denominator.clone()),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this is a void point.
    pub fn coordinates(&self) -> MultiVal {
        assert!(!self.is_void(), "void point has no coordinates");
        let space = SetSpace::try_from_space(self.space().clone()).expect("point set space");
        let arity = self
            .space()
            .tuple_dim(SpaceTuple::Set)
            .expect("point set space");
        let values = (0..arity)
            .map(|position| self.coordinate(SetDim::Set, position))
            .collect();
        MultiVal::new(space, values)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this is a void point, the dimension category is invalid, or `position` is out of bounds.
    pub fn set_coordinate(
        mut self,
        dimension: SetDim,
        position: usize,
        value: impl IntoVal,
    ) -> Self {
        let offset = match dimension {
            SetDim::Param => {
                assert!(
                    position < self.space().n_param(),
                    "point parameter out of bounds"
                );
                position
            }
            SetDim::Set => {
                let arity = self
                    .space()
                    .tuple_dim(SpaceTuple::Set)
                    .expect("point set space");
                assert!(position < arity, "point coordinate out of bounds");
                self.space().n_param() + position
            }
        };
        let value = value.into_val(self.ctx());
        let Some((value_numerator, value_denominator)) = value.finite_parts() else {
            panic!("point coordinate must be finite");
        };
        let core = crate::cow::make_mut(&mut self.core);
        let PointRepr::Coordinates {
            denominator,
            numerators,
        } = &mut core.repr
        else {
            panic!("void point has no coordinates");
        };
        for numerator in numerators.iter_mut() {
            *numerator *= value_denominator;
        }
        numerators[offset] = value_numerator * &*denominator;
        let (normalized_denominator, normalized_numerators) = normalize_point(
            &*denominator * value_denominator,
            core::mem::take(numerators),
        );
        *denominator = normalized_denominator;
        *numerators = normalized_numerators;
        self
    }

    #[must_use]
    pub fn insert_params(mut self, position: usize, count: usize) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.insert_dims_mut(SpaceDim::Param, position, count);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            numerators
                .splice(
                    position..position,
                    std::iter::repeat_with(Int::zero).take(count),
                )
                .for_each(drop);
        }
        self
    }

    #[must_use]
    pub fn insert_set_dims(mut self, position: usize, count: usize) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        let parameter_count = core.space.n_param();
        core.space.insert_dims_mut(SpaceDim::Set, position, count);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            let coordinate_position = parameter_count + position;
            numerators
                .splice(
                    coordinate_position..coordinate_position,
                    std::iter::repeat_with(Int::zero).take(count),
                )
                .for_each(drop);
        }
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the parameter range overflows or is out of bounds.
    pub fn drop_params(mut self, position: usize, count: usize) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.drop_dims_mut(SpaceDim::Param, position, count);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            let end = position
                .checked_add(count)
                .expect("point parameter range overflow");
            numerators.drain(position..end).for_each(drop);
        }
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the set-dimension range overflows or is out of bounds.
    pub fn drop_set_dims(mut self, position: usize, count: usize) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        let parameter_count = core.space.n_param();
        core.space.drop_dims_mut(SpaceDim::Set, position, count);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            let coordinate_position = parameter_count + position;
            let end = coordinate_position
                .checked_add(count)
                .expect("point coordinate range overflow");
            numerators.drain(coordinate_position..end).for_each(drop);
        }
        self
    }

    #[must_use]
    pub fn align_params(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        let core = crate::cow::make_mut(&mut self.core);
        let source_parameters = core.space.n_param();
        let reordering = core.space.align_params_to_mut(model);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            realign_values(
                numerators,
                0,
                source_parameters,
                reordering.destination_len,
                &reordering.positions,
            );
        }
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        if self.space() != other.space() {
            return false;
        }
        match (&self.core.repr, &other.core.repr) {
            (PointRepr::Void, PointRepr::Void) => true,
            (
                PointRepr::Coordinates {
                    denominator: left_denominator,
                    numerators: left_numerators,
                },
                PointRepr::Coordinates {
                    denominator: right_denominator,
                    numerators: right_numerators,
                },
            ) => left_denominator == right_denominator && left_numerators == right_numerators,
            _ => false,
        }
    }
}

fn normalize_point(mut denominator: Int, mut numerators: Vec<Int>) -> (Int, Vec<Int>) {
    if denominator < 0 {
        denominator.neg_assign();
        seq::neg(&mut numerators);
    }
    let divisor = seq::gcd_with(&denominator, &numerators);
    if divisor > 1 {
        seq::scale_down(std::slice::from_mut(&mut denominator), &divisor);
        seq::scale_down(&mut numerators, &divisor);
    }
    (denominator, numerators)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cow::{iterator_items, reset_iterator_items};
    use crate::storage::{int_clones, reset_int_clones};

    fn one_dimensional_set_space(ctx: &Context) -> SetSpace {
        SetSpace::try_from_space(ctx.set_space(0, 1)).expect("set space")
    }
    #[test]
    fn context_free_relation_rows_match_c_fixture() {
        use std::fmt::Write;
        // A bare sample and rows can be used after their source context is dropped.
        let mut data = Context::with(|ctx| {
            let mut core = RelationCore::universe(LocalSpace::from(ctx.set_space(1, 2)));
            let data = core.data_mut();
            for i in 0..2 {
                data.eq.push(
                    [7 + i, 1 + i, 2 + i, 3 + i]
                        .into_iter()
                        .map(Int::from_i64)
                        .collect(),
                );
            }
            for i in 0..3 {
                data.ineq.push(
                    [11 + i, 1 + i, 2 + i, 3 + i]
                        .into_iter()
                        .map(Int::from_i64)
                        .collect(),
                );
            }
            *data.sample.borrow_mut() = Some(ctx.int_vec([1, 0, 0, 0]).into_values());
            core.data
        });
        assert!(data.sample.borrow().is_some());
        let promoted = data.ineq.row(1).as_ptr();
        let moved = data.ineq.row(2).as_ptr();
        data.inequality_to_equality(1);
        assert_eq!(data.eq.row(0).as_ptr(), promoted);
        assert_eq!(data.ineq.row(1).as_ptr(), moved);
        assert!(data.sample.borrow().is_none());
        for i in 0..5 {
            let reserved = data.eq.spare_columns() > 0
                && data.ineq.spare_columns() > 0
                && data.div.spare_columns() > 0
                && data.div.spare_row_count() > 0;
            let existing = data.eq.row(0).as_ptr();
            let slot = data.alloc_div();
            if reserved {
                assert_eq!(data.eq.row(0).as_ptr(), existing);
            }
            assert_eq!(slot, i);
            assert_eq!(data.eq.columns(), 5 + i);
            assert_eq!(data.div.columns(), 6 + i);
            assert!(data.div.row(i).iter().all(Int::is_zero));
            if i % 2 == 0 {
                let (eq, ineq, div) = (&mut data.eq, &mut data.ineq, &mut data.div);
                let row = div.row_mut(i);
                row[0] = Int::from_i64(2);
                row[1] = Int::from_i64(1);
                row[2] = Int::from_i64(3);
                row[4] = Int::one();
                if i > 0 {
                    row[5 + i - 1] = Int::one();
                }
                eq.row_mut(0)[4 + i] = Int::from_i64(9);
                ineq.row_mut(1)[4 + i] = Int::from_i64(-7);
            }
        }
        let layout = data.layout();
        let mut result = format!(
            "BMAP|{}|{}|{}|{}|{}|{}",
            layout.parameters,
            layout.inputs,
            layout.outputs,
            layout.locals,
            data.eq.rows(),
            data.ineq.rows()
        );
        for (tag, table) in [("E", &data.eq), ("I", &data.ineq)] {
            for i in 0..table.rows() {
                write!(result, ";{tag}").unwrap();
                for value in table.row(i) {
                    write!(result, ",{value}").unwrap();
                }
            }
        }
        writeln!(result).unwrap();
        write!(result, "DIVS|{}|{}", data.div.rows(), data.div.columns()).unwrap();
        for i in 0..data.div.rows() {
            result.push(';');
            for (j, value) in data.div.row(i).iter().enumerate() {
                if j > 0 {
                    result.push(',');
                }
                write!(result, "{value}").unwrap();
            }
        }
        assert_eq!(
            result,
            include_str!("../tests/fixtures/relation_data.txt").trim_end()
        );
    }

    #[test]
    fn local_space_view_is_derived_lazily_and_cow_safe() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1)).add_division(2, ctx.int_vec([1, 1]));
            let mut basic = BasicSet::from_local_space(local.clone());
            assert!(basic.core.local_space.get().is_none());
            assert!(basic.local_space().is_equal(&local));
            assert!(basic.core.local_space.get().is_some());
            let sibling = basic.clone();
            let core = crate::cow::make_mut(&mut basic.core);
            assert!(core.local_space.get().is_none());
            let pos = core.data_mut().alloc_div();
            assert_eq!(pos, 1);
            assert_eq!(basic.local_space().n_div(), 2);
            assert!(basic.local_space().div_is_marked_unknown(pos));
            assert!(sibling.local_space().is_equal(&local));
            // Drop and reintroduce the cached local division column to ensure no
            // stale coefficients or cached view survive unique in-place surgery.
            let basic = basic.remove_local_divs(1..2);
            assert!(basic.core.local_space.get().is_none());
            assert!(basic.local_space().is_equal(&local));
            let basic = basic.insert_params(0, 1);
            assert_eq!(basic.local_space().space().n_param(), 1);
            assert_eq!(basic.core.data().layout().parameters, 1);
        });
    }

    #[test]
    fn reinterpret_set_as_map_and_back_reuses_the_same_cores() {
        Context::with(|ctx| {
            let basic = BasicSet::universe(one_dimensional_set_space(&ctx));
            let ptr = Rc::as_ptr(&basic.core);
            let map = basic.into_basic_map();
            assert_eq!(Rc::as_ptr(&map.core), ptr);
            assert!(map.space().is_set());
            let basic = map.into_basic_set();
            assert_eq!(Rc::as_ptr(&basic.core), ptr);
            let set = Set::from_basic_set(basic);
            let ptr = Rc::as_ptr(&set.core);
            let map = set.into_map();
            assert_eq!(Rc::as_ptr(&map.core), ptr);
            assert!(map.space().is_set());
            assert!(map.basic_maps().next().unwrap().space().is_set());
            let set = map.into_set();
            assert_eq!(Rc::as_ptr(&set.core), ptr);
            assert_eq!(set.n_basic_set(), 1);
        });
    }

    #[test]
    fn basic_set_local_div_returns_the_exact_affine_argument() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(1, 2))
                .add_division(3_i64, ctx.int_vec([1, 1, 1, 0]));
            let retained = local.clone();
            let set = BasicSet::from_local_space(local);

            let div = set.local_div(0);
            assert_eq!(div.denominator().and_then(|value| value.to_i64()), Some(3));
            let coefficients = div.coefficients().expect("finite division");
            assert_eq!(
                (0..coefficients.len())
                    .map(|position| coefficients.element(position).to_i64())
                    .collect::<Vec<_>>(),
                [Some(1), Some(1), Some(1), Some(0), Some(0)]
            );
            assert_eq!(div.local_space().n_div(), 1);
            assert!(set.local_space().is_equal(&retained));
        });
    }

    #[test]
    #[should_panic(expected = "some local division expressions are unknown")]
    fn basic_set_local_div_rejects_an_unknown_sibling() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_unknown();
            let set = BasicSet::from_local_space(local);
            let _ = set.local_div(0);
        });
    }

    #[test]
    fn relation_memos_invalidate_without_touching_sibling_clones() {
        Context::with(|ctx| {
            let space = one_dimensional_set_space(&ctx);
            let basic = BasicSet::universe(space.clone());
            *basic.core.data.sample.borrow_mut() = Some(ctx.int_vec([1, 0]).into_values());
            let sibling = basic.clone();
            let shared_core = Rc::as_ptr(&basic.core);
            let constraint = Constraint::inequality(
                LocalSpace::from(space.as_space().clone()),
                ctx.int_vec([0, 1]),
            );

            let changed = basic.add_constraint(constraint);
            assert_ne!(shared_core, Rc::as_ptr(&changed.core));
            assert!(changed.core.data.sample.borrow().is_none());
            assert!(sibling.core.data.sample.borrow().is_some());

            let unique = BasicSet::universe(space.clone());
            let unique_core = Rc::as_ptr(&unique.core);
            let constraint = Constraint::inequality(
                LocalSpace::from(space.as_space().clone()),
                ctx.int_vec([1, 0]),
            );
            let unique = unique.add_constraint(constraint);
            assert_eq!(unique_core, Rc::as_ptr(&unique.core));

            let empty = BasicSet::empty(space);
            let constraint = Constraint::equality(empty.local_space().clone(), ctx.int_vec([0, 0]));
            let empty = empty.add_constraint(constraint);
            assert!(empty.core.data.sample.borrow().is_none());
            assert!(empty.is_explicit_empty());
        });
    }

    #[test]
    fn empty_relation_keeps_canonical_constraint_on_insertion() {
        Context::with(|ctx| {
            let empty = BasicSet::empty(one_dimensional_set_space(&ctx));
            assert_eq!(empty.n_equality(), 1);
            assert_eq!(empty.n_inequality(), 0);
            let constraint = empty.constraints().pop().unwrap();
            assert_eq!(constraint.coefficients().element(0).to_i64(), Some(1));
            assert_eq!(constraint.coefficients().element(1).to_i64(), Some(0));
            let sibling = empty.clone();
            let constraint =
                Constraint::inequality(empty.local_space().clone(), ctx.int_vec([2, 1]));
            let changed = empty.add_constraint(constraint);
            assert!(Rc::ptr_eq(&changed.core, &sibling.core));
            assert_eq!(changed.n_equality(), 1);
            assert_eq!(changed.n_inequality(), 0);
            let local = changed
                .local_space()
                .clone()
                .add_division(2, ctx.int_vec([0, 1]));
            let constraint = Constraint::equality(local, ctx.int_vec([2, 1, 1]));
            let changed = changed.add_constraint(constraint);
            assert!(Rc::ptr_eq(&changed.core, &sibling.core));
            let changed = changed.add_set_dims(1).remove_set_dims(..);
            assert!(changed.is_explicit_empty());
            assert!(changed.core.has_canonical_empty_constraint());
        });
    }

    #[test]
    fn union_core_clone_does_not_copy_hull_cache() {
        Context::with(|ctx| {
            let basic = BasicSet::universe(one_dimensional_set_space(&ctx));
            let mut relation = Set::from_basic_set(basic.clone());
            *relation.core.memo.simple_hulls.borrow_mut() =
                [Some(Rc::clone(&basic.core)), Some(Rc::clone(&basic.core))];
            let cloned = (*relation.core).clone();
            assert!(
                cloned
                    .memo
                    .simple_hulls
                    .borrow()
                    .iter()
                    .all(Option::is_none)
            );
            assert!(
                relation
                    .core
                    .memo
                    .simple_hulls
                    .borrow()
                    .iter()
                    .all(Option::is_some)
            );
            let unique = UnionCore::make_mut(&mut relation.core);
            assert!(
                unique
                    .memo
                    .simple_hulls
                    .borrow()
                    .iter()
                    .all(Option::is_none)
            );
        });
    }

    #[test]
    fn relation_surgery_invalidates_coordinate_dependent_facts() {
        use BasicMapFlags as F;
        Context::with(|ctx| {
            let basic =
                BasicSet::from_local_space(LocalSpace::from(ctx.set_space(1, 1)).add_unknown());
            let known =
                F::FINAL | F::RATIONAL | F::EMPTY | F::COORDINATE_FACTS | F::CONSTRAINT_FACTS;
            basic.core.data.flags.set(BasicMapFlags(known));
            *basic.core.data.sample.borrow_mut() = Some(vec![]);
            let sibling = basic.clone();
            let moved = basic.move_dims((SetDim::Param, 0), (SetDim::Set, 0), 1);
            assert_eq!(
                moved.core.data.flags.get(),
                BasicMapFlags(F::RATIONAL | F::EMPTY | F::CONSTRAINT_FACTS)
            );
            assert!(moved.core.data.sample.borrow().is_none());
            assert_eq!(sibling.core.data.flags.get(), BasicMapFlags(known));
            assert!(sibling.core.data.sample.borrow().is_some());

            for dropped in [
                sibling.clone().remove_params(..),
                sibling.remove_local_divs(..),
            ] {
                assert_eq!(dropped.core.data.flags.get(), BasicMapFlags(F::RATIONAL));
                assert!(dropped.core.data.sample.borrow().is_none());
            }
        });
    }

    #[test]
    fn raw_relation_mutations_clear_division_facts_and_samples() {
        use BasicMapFlags as F;
        Context::with(|ctx| {
            let mut core = RelationCore::universe(LocalSpace::from(ctx.set_space(0, 1)));
            let data = core.data_mut();
            data.ineq.push_zero_row();
            let all = F::FINAL | F::RATIONAL | F::EMPTY | F::COORDINATE_FACTS | F::CONSTRAINT_FACTS;
            data.flags.set(BasicMapFlags(all));
            *data.sample.borrow_mut() = Some(vec![Int::one(), Int::zero()]);
            data.inequality_to_equality(0);
            assert_eq!(
                data.flags.get(),
                BasicMapFlags(F::RATIONAL | F::EMPTY | F::NO_IMPLICIT | F::REDUCED_COEFFICIENTS)
            );
            assert!(data.sample.borrow().is_none());

            data.flags.set(BasicMapFlags(all));
            *data.sample.borrow_mut() = Some(vec![Int::one(), Int::zero()]);
            data.alloc_div();
            assert_eq!(
                data.flags.get(),
                BasicMapFlags(all & !(F::FINAL | F::NORMALIZED_DIVS))
            );
            assert!(data.sample.borrow().is_none());
        });
    }

    #[test]
    fn basic_relation_cow_clears_only_final_flag_and_retains_sample() {
        use BasicMapFlags as F;
        Context::with(|ctx| {
            let basic = BasicSet::universe(one_dimensional_set_space(&ctx));
            let flags = F::FINAL | F::RATIONAL | F::SORTED;
            basic.core.data.flags.set(BasicMapFlags(flags));
            *basic.core.data.sample.borrow_mut() = Some(ctx.int_vec([1, 0]).into_values());
            let mut core = basic.core.clone();
            let cloned_core = RelationCore::make_mut(&mut core);
            assert_eq!(
                cloned_core.data.flags.get(),
                BasicMapFlags(F::RATIONAL | F::SORTED)
            );
            assert!(cloned_core.data.sample.borrow().is_some());
            assert_eq!(basic.core.data.flags.get(), BasicMapFlags(flags));
            assert!(basic.core.data.sample.borrow().is_some());
            let mut unique = basic.core;
            let unique = RelationCore::make_mut(&mut unique);
            assert_eq!(
                unique.data.flags.get(),
                BasicMapFlags(F::RATIONAL | F::SORTED)
            );
            assert!(unique.data.sample.borrow().is_some());
        });
    }

    #[test]
    fn finite_union_memos_and_fact_states_follow_cow_mutation() {
        Context::with(|ctx| {
            let space = one_dimensional_set_space(&ctx);
            let basic = BasicSet::universe(space.clone());
            let relation = Set::from_basic_set(basic.clone());
            relation.core.memo.simple_hulls.borrow_mut()[0] = Some(Rc::clone(&basic.core));
            let sibling = relation.clone();
            let shared_core = Rc::as_ptr(&relation.core);

            let changed = relation.add_basic_set(basic.clone());
            assert_ne!(shared_core, Rc::as_ptr(&changed.core));
            assert!(!changed.is_disjoint());
            assert!(changed.core.memo.simple_hulls.borrow()[0].is_none());
            assert!(sibling.core.memo.simple_hulls.borrow()[0].is_some());
            assert!(changed.clone().mark_disjoint().is_disjoint());

            let unique = Set::empty(space);
            let unique_core = Rc::as_ptr(&unique.core);
            let unique = unique.add_basic_set(basic);
            assert_eq!(unique_core, Rc::as_ptr(&unique.core));
            assert!(unique.is_disjoint());

            let map_space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map space");
            let basic_map = BasicMap::universe(map_space);
            let map = Map::from_basic_map(basic_map.clone()).add_basic_map(basic_map);
            assert!(!map.is_disjoint());
            assert!(map.mark_disjoint().is_disjoint());
        });
    }

    #[test]
    fn numeric_domain_changes_preserve_only_sound_empty_facts_and_samples() {
        use BasicMapFlags as F;
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let mut widened = RelationCore::universe(local.clone());
            widened.data.set_flags(F::EMPTY);
            *widened.data.sample.borrow_mut() = Some(vec![]);
            widened.set_rational(true);
            assert!(!widened.is_explicit_empty());
            assert!(widened.data.sample.borrow().is_none());

            let mut explicit_empty = RelationCore::empty(local.clone());
            explicit_empty.set_rational(true);
            assert!(explicit_empty.is_explicit_empty());
            assert!(explicit_empty.data.sample.borrow().is_none());
            explicit_empty.drop_dims(SpaceDim::Set, 0, 1);
            assert!(explicit_empty.is_explicit_empty());
            assert!(explicit_empty.has_canonical_empty_constraint());

            let mut known_nonempty = RelationCore::universe(local.clone());
            *known_nonempty.data.sample.borrow_mut() = Some(ctx.int_vec([1, 0]).into_values());
            known_nonempty.set_rational(true);
            assert!(!known_nonempty.is_explicit_empty());
            assert!(known_nonempty.data.sample.borrow().is_some());
            known_nonempty.set_rational(false);
            assert!(!known_nonempty.is_explicit_empty());
            assert!(known_nonempty.data.sample.borrow().is_none());

            let mut known_empty = RelationCore::universe(local);
            known_empty.data.set_flags(F::EMPTY | F::RATIONAL);
            *known_empty.data.sample.borrow_mut() = Some(vec![]);
            known_empty.set_rational(false);
            assert!(known_empty.is_explicit_empty());
            assert!(known_empty.data.sample.borrow().is_none());
        });
    }

    #[test]
    fn parameter_alignment_invalidates_union_caches_and_point_rows_normalize() {
        Context::with(|ctx| {
            let source = ctx
                .set_space(2, 1)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            let local_space = LocalSpace::from(source);
            let basic = BasicSet::from_constraints(
                local_space.clone(),
                vec![Constraint::equality(
                    local_space,
                    ctx.int_vec([10, 20, 30, 40]),
                )],
            );
            let relation = Set::from_basic_set(basic.clone());
            relation.core.flags.set(UnionMapFlags(
                UnionMapFlags::DISJOINT | UnionMapFlags::NORMALIZED,
            ));
            relation.core.memo.simple_hulls.borrow_mut()[0] = Some(Rc::clone(&basic.core));
            let model = ctx
                .params_space(3)
                .set_dim_name(SpaceDim::Param, 0, "b")
                .set_dim_name(SpaceDim::Param, 1, "a")
                .set_dim_name(SpaceDim::Param, 2, "c");
            let aligned = relation.align_params_to(&model);
            assert!(!aligned.core.flags.get().contains(UnionMapFlags::NORMALIZED));
            assert!(aligned.core.memo.simple_hulls.borrow()[0].is_none());
            let coefficients = aligned
                .basic_sets()
                .next()
                .expect("aligned basic set")
                .constraints()
                .into_iter()
                .next()
                .expect("aligned equality")
                .coefficients();
            assert_eq!(
                (0..coefficients.len())
                    .map(|position| coefficients.element(position).to_i64())
                    .collect::<Vec<_>>(),
                [Some(10), Some(30), Some(20), Some(0), Some(40)]
            );

            let (denominator, numerators) = normalize_point(
                Int::from_i64(-6),
                [3, 9].into_iter().map(Int::from_i64).collect(),
            );
            assert_eq!(denominator, 2);
            assert_eq!(numerators[0], -1);
            assert_eq!(numerators[1], -3);
            let (denominator, numerators) = normalize_point(
                Int::from_i64(12),
                [18, 5].into_iter().map(Int::from_i64).collect(),
            );
            assert_eq!(denominator, 12);
            assert_eq!(numerators[0], 18);
            assert_eq!(numerators[1], 5);

            let point = Point::new(
                SetSpace::try_from_space(ctx.set_space(2, 3)).expect("point space"),
                1_i64,
                ctx.int_vec([10, 20, 30, 40, 50]),
            );
            let inserted = point.clone().insert_set_dims(1, 2);
            assert_eq!(inserted.coordinate(SetDim::Set, 0).to_i64(), Some(30));
            assert_eq!(inserted.coordinate(SetDim::Set, 1).to_i64(), Some(0));
            assert_eq!(inserted.coordinate(SetDim::Set, 2).to_i64(), Some(0));
            assert_eq!(inserted.coordinate(SetDim::Set, 3).to_i64(), Some(40));
            let dropped = point.drop_set_dims(1, 1);
            assert_eq!(dropped.coordinate(SetDim::Set, 0).to_i64(), Some(30));
            assert_eq!(dropped.coordinate(SetDim::Set, 1).to_i64(), Some(50));
        });
    }
    #[test]
    fn owned_relation_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let set_space = one_dimensional_set_space(&ctx);
            let basic_set = BasicSet::universe(set_space);
            let set = Set::from_basic_set(basic_set.clone())
                .add_basic_set(basic_set.clone())
                .add_basic_set(basic_set);

            reset_iterator_items();
            let mut basic_sets = set.basic_sets();
            assert_eq!(iterator_items(), 0);
            assert_eq!(basic_sets.len(), 3);
            let first = basic_sets.next().expect("first basic set");
            assert_eq!(iterator_items(), 1);
            assert!(first.is_universe());
            assert_eq!(basic_sets.count(), 2);
            assert_eq!(iterator_items(), 3);
            drop(set);
            assert!(first.is_universe());

            let map_space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map space");
            let basic_map = BasicMap::universe(map_space);
            let map = Map::from_basic_map(basic_map.clone())
                .add_basic_map(basic_map.clone())
                .add_basic_map(basic_map);

            reset_iterator_items();
            let mut basic_maps = map.basic_maps();
            assert_eq!(iterator_items(), 0);
            assert_eq!(basic_maps.len(), 3);
            let first_map = basic_maps.next().expect("first basic map");
            assert!(first_map.is_universe());
            assert_eq!(iterator_items(), 1);
            assert_eq!(basic_maps.count(), 2);
            assert_eq!(iterator_items(), 3);
            drop(map);
            assert!(first_map.is_universe());
        });
    }

    #[test]
    fn unique_relation_column_surgery_does_not_clone_integer_payloads() {
        Context::with(|ctx| {
            let runtime = ctx
                .set_space(2, 2)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            let local = LocalSpace::from(runtime);
            let constraint = Constraint::equality(local.clone(), ctx.int_vec([1, 2, 3, 4, 5]));
            let basic = BasicSet::from_constraints(local, vec![constraint]);

            reset_int_clones();
            let basic = basic
                .insert_params(2, 1)
                .remove_params(2..3)
                .insert_set_dims(1, 1)
                .remove_set_dims(1..2)
                .move_dims((SetDim::Param, 2), (SetDim::Set, 0), 1)
                .move_dims((SetDim::Set, 0), (SetDim::Param, 2), 1);
            assert_eq!(int_clones(), 0);
            assert_eq!(basic.space().n_param(), 2);
            assert_eq!(basic.space().tuple_dim(SpaceTuple::Set), Some(2));

            let constraints = basic.constraints();
            assert_eq!(constraints.len(), 1);
            assert_eq!(constraints[0].coefficients().len(), 5);
        });
    }
    #[test]
    fn exact_relation_dimension_moves_preserve_tuple_metadata() {
        Context::with(|ctx| {
            let space = ctx
                .map_space(1, 2, 2)
                .set_tuple_name(SpaceTuple::In, "Domain")
                .set_dim_name(SpaceDim::In, 0, "i")
                .set_dim_name(SpaceDim::In, 1, "j");
            let basic =
                BasicMap::universe(MapSpace::try_from_space(space).expect("map-shaped test space"));
            let basic = basic.move_dims((MapDim::In, 0), (MapDim::In, 0), 1);
            assert_eq!(basic.space().tuple_name(SpaceTuple::In), Some("Domain"));
            assert_eq!(basic.space().dim_name(SpaceDim::In, 0), Some("i"));
            assert_eq!(basic.space().dim_name(SpaceDim::In, 1), Some("j"));

            let map = Map::from_basic_map(basic).move_dims((MapDim::In, 0), (MapDim::In, 0), 1);
            assert_eq!(map.space().tuple_name(SpaceTuple::In), Some("Domain"));
            assert_eq!(map.space().dim_name(SpaceDim::In, 0), Some("i"));
            assert_eq!(map.space().dim_name(SpaceDim::In, 1), Some("j"));
        });
    }
}
