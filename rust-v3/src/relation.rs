use crate::aff::Aff;
use crate::int::Int;
use crate::space::normalize_range;
use crate::storage::{CoeffCategory, DenseRows, IntVec, realign_values};
use crate::{
    Constraint, ConstraintKind, Context, IntoVal, LocalSpace, MapDim, MapSpace, MultiVal, SetDim,
    SetSpace, Space, SpaceDim, SpaceTuple, Val,
};
use core::cell::{Cell, RefCell};
use core::fmt;
use core::ops::RangeBounds;
use std::rc::Rc;

const FLAG_RATIONAL: u8 = 1 << 0;
const FLAG_EXPLICIT_EMPTY: u8 = 1 << 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TruthState {
    Unknown,
    KnownFalse,
    KnownTrue,
}

#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "memo payload producers are excluded algorithms; tests inject states to verify COW invalidation"
    )
)]
#[derive(Clone, Debug)]
enum Memo<T> {
    NotComputed,
    Absent,
    Present(T),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RelationFacts {
    empty: TruthState,
    finalized: TruthState,
    sorted: TruthState,
    normalized_divisions: TruthState,
    implicit_equalities: TruthState,
    redundancies_removed: TruthState,
    all_equalities: TruthState,
    reduced_coefficients: TruthState,
}

impl RelationFacts {
    fn constructed(local_space: &LocalSpace) -> Self {
        Self {
            empty: TruthState::KnownFalse,
            finalized: TruthState::KnownTrue,
            sorted: TruthState::Unknown,
            normalized_divisions: if local_space.n_div() == 0 {
                TruthState::KnownTrue
            } else {
                TruthState::Unknown
            },
            implicit_equalities: TruthState::Unknown,
            redundancies_removed: TruthState::Unknown,
            all_equalities: TruthState::Unknown,
            reduced_coefficients: TruthState::Unknown,
        }
    }
}

#[derive(Clone, Debug)]
struct RelationMemo {
    feasibility_sample: RefCell<Memo<IntVec>>,
}

impl RelationMemo {
    fn not_computed() -> Self {
        Self {
            feasibility_sample: RefCell::new(Memo::NotComputed),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum RelationChange {
    ConstraintInserted,
    NumericDomainWidened,
    NumericDomainNarrowed,
    CoordinateLayoutChanged,
    ParametersRealigned,
}

#[derive(Clone, Debug)]
struct RelationCore {
    local_space: LocalSpace,
    equalities: DenseRows,
    inequalities: DenseRows,
    semantic_flags: u8,
    facts: Cell<RelationFacts>,
    memo: RelationMemo,
}

impl RelationCore {
    fn universe(local_space: LocalSpace) -> Self {
        let columns = local_space.layout().constraint_width();
        let facts = RelationFacts::constructed(&local_space);
        Self {
            local_space,
            equalities: DenseRows::empty(columns),
            inequalities: DenseRows::empty(columns),
            semantic_flags: 0,
            facts: Cell::new(facts),
            memo: RelationMemo::not_computed(),
        }
    }

    fn empty(local_space: LocalSpace) -> Self {
        let mut result = Self::universe(local_space);
        result.semantic_flags |= FLAG_EXPLICIT_EMPTY;
        let mut facts = result.facts.get();
        facts.empty = TruthState::KnownTrue;
        result.facts.set(facts);
        *result.memo.feasibility_sample.borrow_mut() = Memo::Absent;
        result
    }

    fn plain_is_equal(&self, other: &Self) -> bool {
        self.local_space.plain_is_equal(&other.local_space)
            && self.equalities == other.equalities
            && self.inequalities == other.inequalities
            && self.semantic_flags == other.semantic_flags
    }

    fn is_plainly_disjoint(&self, other: &Self) -> bool {
        if self.is_explicit_empty() || other.is_explicit_empty() {
            return true;
        }
        if !self.local_space.plain_is_equal(&other.local_space) {
            return false;
        }
        (0..self.equalities.rows()).any(|left_row| {
            let left = self.equalities.row(left_row);
            (0..other.equalities.rows()).any(|right_row| {
                let right = other.equalities.row(right_row);
                left[1..] == right[1..] && left[0] != right[0]
            })
        })
    }

    fn is_rational(&self) -> bool {
        self.semantic_flags & FLAG_RATIONAL != 0
    }

    fn is_explicit_empty(&self) -> bool {
        self.semantic_flags & FLAG_EXPLICIT_EMPTY != 0
    }

    fn set_rational(&mut self, rational: bool) {
        let was_rational = self.is_rational();
        if was_rational == rational {
            return;
        }
        if rational {
            self.semantic_flags |= FLAG_RATIONAL;
            self.invalidate(RelationChange::NumericDomainWidened);
        } else {
            self.semantic_flags &= !FLAG_RATIONAL;
            self.invalidate(RelationChange::NumericDomainNarrowed);
        }
    }

    fn invalidate(&self, change: RelationChange) {
        let mut facts = self.facts.get();
        let mut sample = self.memo.feasibility_sample.borrow_mut();
        match change {
            RelationChange::ConstraintInserted => {
                if facts.empty != TruthState::KnownTrue {
                    facts.empty = TruthState::Unknown;
                }
                facts.sorted = TruthState::Unknown;
                facts.implicit_equalities = TruthState::Unknown;
                facts.redundancies_removed = TruthState::Unknown;
                facts.all_equalities = TruthState::Unknown;
                facts.reduced_coefficients = TruthState::Unknown;
                if matches!(*sample, Memo::Present(_)) {
                    *sample = Memo::NotComputed;
                }
            }
            RelationChange::NumericDomainWidened => {
                if !self.is_explicit_empty() && facts.empty == TruthState::KnownTrue {
                    facts.empty = TruthState::Unknown;
                }
                facts.implicit_equalities = TruthState::Unknown;
                facts.redundancies_removed = TruthState::Unknown;
                facts.all_equalities = TruthState::Unknown;
                facts.reduced_coefficients = TruthState::Unknown;
                if matches!(*sample, Memo::Absent) {
                    *sample = Memo::NotComputed;
                }
            }
            RelationChange::NumericDomainNarrowed => {
                if facts.empty == TruthState::KnownFalse {
                    facts.empty = TruthState::Unknown;
                }
                facts.implicit_equalities = TruthState::Unknown;
                facts.redundancies_removed = TruthState::Unknown;
                facts.all_equalities = TruthState::Unknown;
                facts.reduced_coefficients = TruthState::Unknown;
                if matches!(*sample, Memo::Present(_)) {
                    *sample = Memo::NotComputed;
                }
            }
            RelationChange::CoordinateLayoutChanged => {
                if matches!(*sample, Memo::Present(_)) {
                    *sample = Memo::NotComputed;
                }
            }
            RelationChange::ParametersRealigned => {
                facts.sorted = TruthState::Unknown;
                if matches!(*sample, Memo::Present(_)) {
                    *sample = Memo::NotComputed;
                }
            }
        }
        self.facts.set(facts);
    }

    fn add_constraint(&mut self, constraint: Constraint) {
        let (local_space, kind, coefficients) = constraint.into_parts();
        assert!(
            self.local_space.plain_is_equal(&local_space),
            "constraint has a different local space"
        );
        match kind {
            ConstraintKind::Equality => self.equalities.push(coefficients),
            ConstraintKind::Inequality => self.inequalities.push(coefficients),
        }
        self.invalidate(RelationChange::ConstraintInserted);
    }

    fn constraints(&self) -> Vec<Constraint> {
        let mut result = Vec::with_capacity(self.equalities.rows() + self.inequalities.rows());
        for row in 0..self.equalities.rows() {
            result.push(Constraint::equality(
                self.local_space.clone(),
                IntVec::from_ints(self.local_space.ctx(), self.equalities.row(row).to_vec()),
            ));
        }
        for row in 0..self.inequalities.rows() {
            result.push(Constraint::inequality(
                self.local_space.clone(),
                IntVec::from_ints(self.local_space.ctx(), self.inequalities.row(row).to_vec()),
            ));
        }
        result
    }

    fn insert_dims(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        if count == 0 {
            self.local_space.insert_dims_mut(dimension, position, count);
            return;
        }
        let column = relation_column(&self.local_space, dimension, position);
        self.local_space.insert_dims_mut(dimension, position, count);
        self.equalities.insert_columns(column, count);
        self.inequalities.insert_columns(column, count);
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }

    fn drop_dims(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        if count == 0 {
            self.local_space.drop_dims_mut(dimension, position, count);
            return;
        }
        let column = relation_column(&self.local_space, dimension, position);
        self.local_space.drop_dims_mut(dimension, position, count);
        self.equalities.drop_columns(column, count);
        self.inequalities.drop_columns(column, count);
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }

    fn drop_local_divs(&mut self, position: usize, count: usize) {
        if count == 0 {
            self.local_space.drop_local_divs_mut(position, count);
            return;
        }
        let column = self
            .local_space
            .layout()
            .range(CoeffCategory::Local, 1)
            .start
            + position;
        self.local_space.drop_local_divs_mut(position, count);
        self.equalities.drop_columns(column, count);
        self.inequalities.drop_columns(column, count);
        self.invalidate(RelationChange::CoordinateLayoutChanged);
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
            self.local_space.space(),
            destination,
            destination_position,
            source,
            source_position,
            count,
        ) {
            return;
        }
        if count == 0 {
            self.local_space.move_dims_mut(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
            return;
        }
        let source_column = relation_column(&self.local_space, source, source_position);
        let destination_column =
            relation_column(&self.local_space, destination, destination_position);
        self.local_space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        self.equalities
            .move_columns(destination_column, source_column, count);
        self.inequalities
            .move_columns(destination_column, source_column, count);
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }
    fn align_params_to_mut(&mut self, model: &Space) {
        self.local_space.ctx().assert_same(model.ctx());
        let source_params = self.local_space.space().n_param();
        let reordering = self.local_space.align_params_to_mut(model);
        self.equalities.realign_columns(
            1,
            source_params,
            reordering.destination_len,
            &reordering.positions,
        );
        self.inequalities.realign_columns(
            1,
            source_params,
            reordering.destination_len,
            &reordering.positions,
        );
        self.invalidate(RelationChange::ParametersRealigned);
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

fn relation_column(local_space: &LocalSpace, dimension: SpaceDim, position: usize) -> usize {
    let layout = local_space.layout();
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
        self.core.local_space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        self.core.local_space.space()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace {
        &self.core.local_space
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
        self.core.equalities.rows()
    }

    #[must_use]
    pub fn n_inequality(&self) -> usize {
        self.core.inequalities.rows()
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
        crate::cow::make_mut(&mut self.core).add_constraint(constraint);
        self
    }

    #[must_use]
    pub fn set_rational(mut self, rational: bool) -> Self {
        crate::cow::make_mut(&mut self.core).set_rational(rational);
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
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    pub fn insert_set_dims(mut self, position: usize, count: usize) -> Self {
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::Set, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        let mut result = self;
        crate::cow::make_mut(&mut result.core).drop_dims(SpaceDim::Param, position, count);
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
        crate::cow::make_mut(&mut result.core).drop_dims(SpaceDim::Set, position, count);
        result
    }

    #[must_use]
    #[track_caller]
    pub fn remove_local_divs(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.local_space().n_div(), range);
        let mut result = self;
        crate::cow::make_mut(&mut result.core).drop_local_divs(position, count);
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
        crate::cow::make_mut(&mut self.core).move_dims(
            set_dimension(destination.0),
            destination.1,
            set_dimension(source.0),
            source.1,
            count,
        );
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    fn from_core(core: Rc<RelationCore>) -> Self {
        Self { core }
    }
}

impl fmt::Debug for BasicSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BasicSet")
            .field("local_space", &self.core.local_space)
            .field("equalities", &self.core.equalities)
            .field("inequalities", &self.core.inequalities)
            .field("flags", &self.core.semantic_flags)
            .field("facts", &self.core.facts)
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
        self.core.local_space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        self.core.local_space.space()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace {
        &self.core.local_space
    }

    #[must_use]
    pub fn n_equality(&self) -> usize {
        self.core.equalities.rows()
    }

    #[must_use]
    pub fn n_inequality(&self) -> usize {
        self.core.inequalities.rows()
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
        crate::cow::make_mut(&mut self.core).add_constraint(constraint);
        self
    }

    #[must_use]
    pub fn set_rational(mut self, rational: bool) -> Self {
        crate::cow::make_mut(&mut self.core).set_rational(rational);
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
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    pub fn insert_domain_dims(mut self, position: usize, count: usize) -> Self {
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::In, position, count);
        self
    }

    #[must_use]
    pub fn insert_range_dims(mut self, position: usize, count: usize) -> Self {
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::Out, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        let mut result = self;
        crate::cow::make_mut(&mut result.core).drop_dims(SpaceDim::Param, position, count);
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
        crate::cow::make_mut(&mut result.core).drop_dims(SpaceDim::In, position, count);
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
        crate::cow::make_mut(&mut result.core).drop_dims(SpaceDim::Out, position, count);
        result
    }

    #[must_use]
    #[track_caller]
    pub fn remove_local_divs(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.local_space().n_div(), range);
        let mut result = self;
        crate::cow::make_mut(&mut result.core).drop_local_divs(position, count);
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
        crate::cow::make_mut(&mut self.core).move_dims(
            map_dimension(destination.0),
            destination.1,
            map_dimension(source.0),
            source.1,
            count,
        );
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    fn from_core(core: Rc<RelationCore>) -> Self {
        Self { core }
    }
}

impl fmt::Debug for BasicMap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BasicMap")
            .field("local_space", &self.core.local_space)
            .field("equalities", &self.core.equalities)
            .field("inequalities", &self.core.inequalities)
            .field("flags", &self.core.semantic_flags)
            .field("facts", &self.core.facts)
            .finish()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct UnionFacts {
    disjoint: TruthState,
    normalized: TruthState,
}

#[derive(Clone, Debug)]
struct UnionMemo {
    simple_hulls: RefCell<[Memo<Rc<RelationCore>>; 2]>,
}

impl UnionMemo {
    fn not_computed() -> Self {
        Self {
            simple_hulls: RefCell::new([Memo::NotComputed, Memo::NotComputed]),
        }
    }

    fn invalidate(&self) {
        *self.simple_hulls.borrow_mut() = [Memo::NotComputed, Memo::NotComputed];
    }
}

#[derive(Clone, Debug)]
struct UnionCore {
    space: Space,
    disjuncts: Vec<Rc<RelationCore>>,
    facts: Cell<UnionFacts>,
    memo: UnionMemo,
}

impl UnionCore {
    fn empty(space: Space) -> Self {
        Self {
            space,
            disjuncts: Vec::new(),
            facts: Cell::new(UnionFacts {
                disjoint: TruthState::KnownTrue,
                normalized: TruthState::KnownTrue,
            }),
            memo: UnionMemo::not_computed(),
        }
    }

    fn singleton(space: Space, disjunct: Rc<RelationCore>) -> Self {
        Self {
            space,
            disjuncts: vec![disjunct],
            facts: Cell::new(UnionFacts {
                disjoint: TruthState::KnownTrue,
                normalized: TruthState::Unknown,
            }),
            memo: UnionMemo::not_computed(),
        }
    }

    fn is_disjoint(&self) -> bool {
        self.facts.get().disjoint == TruthState::KnownTrue
    }

    #[cfg(test)]
    fn mark_disjoint(&self) {
        let mut facts = self.facts.get();
        facts.disjoint = TruthState::KnownTrue;
        self.facts.set(facts);
    }

    fn invalidate_after_disjunct_change(&self) {
        let mut facts = self.facts.get();
        facts.disjoint = if self.disjuncts.len() <= 1 {
            TruthState::KnownTrue
        } else {
            TruthState::Unknown
        };
        facts.normalized = TruthState::Unknown;
        self.facts.set(facts);
        self.memo.invalidate();
    }

    fn invalidate_after_parameter_alignment(&self) {
        let mut facts = self.facts.get();
        facts.normalized = TruthState::Unknown;
        self.facts.set(facts);
        self.memo.invalidate();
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
        let core = crate::cow::make_mut(&mut self.core);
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
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.space);
        for disjunct in &mut core.disjuncts {
            update_relation(crate::cow::make_mut(disjunct));
        }
        core.memo.invalidate();
        self
    }

    pub(crate) fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.insert_dims_mut(dimension, position, count);
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).insert_dims(dimension, position, count);
        }
        core.memo.invalidate();
    }

    pub(crate) fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.drop_dims_mut(dimension, position, count);
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).drop_dims(dimension, position, count);
        }
        core.memo.invalidate();
    }

    pub(crate) fn move_dims_mut(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).move_dims(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
        }
        core.memo.invalidate();
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).mark_disjoint();
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    pub(crate) fn is_plainly_disjoint(&self, other: &Self) -> bool {
        assert_eq!(self.space(), other.space(), "set spaces do not match");
        self.core.disjuncts.iter().all(|left| {
            other
                .core
                .disjuncts
                .iter()
                .all(|right| left.is_plainly_disjoint(right))
        })
    }

    pub(crate) fn append_same_space_mut(&mut self, other: Self) {
        self.ctx().assert_same(other.ctx());
        assert_eq!(self.space(), other.space(), "set spaces do not match");
        if other.is_empty() {
            return;
        }
        let other_core = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = crate::cow::make_mut(&mut self.core);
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
        let core = crate::cow::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).align_params_to_mut(model);
        }
        core.invalidate_after_parameter_alignment();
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
            let space = MapSpace::try_from_space(basic.space().clone()).expect("checked map space");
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
        let core = crate::cow::make_mut(&mut self.core);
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
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.space);
        for disjunct in &mut core.disjuncts {
            update_relation(crate::cow::make_mut(disjunct));
        }
        core.memo.invalidate();
        self
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).mark_disjoint();
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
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
        let core = crate::cow::make_mut(&mut self.core);
        core.disjuncts.extend(other_core.disjuncts);
        core.invalidate_after_disjunct_change();
    }

    pub(crate) fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if crate::aff::parameters_match(self.space(), model) {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).align_params_to_mut(model);
        }
        core.invalidate_after_parameter_alignment();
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
        for numerator in &mut numerators {
            numerator.neg_assign();
        }
    }
    let mut divisor = denominator.clone();
    for numerator in &numerators {
        divisor = divisor.gcd(numerator);
    }
    if divisor > 1 {
        denominator.div_exact_assign(&divisor);
        for numerator in &mut numerators {
            numerator.div_exact_assign(&divisor);
        }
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
            *basic.core.memo.feasibility_sample.borrow_mut() = Memo::Present(ctx.int_vec([1, 0]));
            let sibling = basic.clone();
            let shared_core = Rc::as_ptr(&basic.core);
            let constraint = Constraint::inequality(
                LocalSpace::from(space.as_space().clone()),
                ctx.int_vec([0, 1]),
            );

            let changed = basic.add_constraint(constraint);
            assert_ne!(shared_core, Rc::as_ptr(&changed.core));
            assert!(matches!(
                *changed.core.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));
            assert!(matches!(
                *sibling.core.memo.feasibility_sample.borrow(),
                Memo::Present(_)
            ));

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
            assert!(matches!(
                *empty.core.memo.feasibility_sample.borrow(),
                Memo::Absent
            ));
            assert_eq!(empty.core.facts.get().empty, TruthState::KnownTrue);
        });
    }

    #[test]
    fn finite_union_memos_and_fact_states_follow_cow_mutation() {
        Context::with(|ctx| {
            let space = one_dimensional_set_space(&ctx);
            let basic = BasicSet::universe(space.clone());
            let relation = Set::from_basic_set(basic.clone());
            relation.core.memo.simple_hulls.borrow_mut()[0] = Memo::Present(Rc::clone(&basic.core));
            let sibling = relation.clone();
            let shared_core = Rc::as_ptr(&relation.core);

            let changed = relation.add_basic_set(basic.clone());
            assert_ne!(shared_core, Rc::as_ptr(&changed.core));
            assert!(!changed.is_disjoint());
            assert!(matches!(
                changed.core.memo.simple_hulls.borrow()[0],
                Memo::NotComputed
            ));
            assert!(matches!(
                sibling.core.memo.simple_hulls.borrow()[0],
                Memo::Present(_)
            ));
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
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));

            let mut widened = RelationCore::universe(local.clone());
            let mut facts = widened.facts.get();
            facts.empty = TruthState::KnownTrue;
            widened.facts.set(facts);
            *widened.memo.feasibility_sample.borrow_mut() = Memo::Absent;
            widened.set_rational(true);
            assert_eq!(widened.facts.get().empty, TruthState::Unknown);
            assert!(matches!(
                *widened.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));

            let mut explicit_empty = RelationCore::empty(local.clone());
            explicit_empty.set_rational(true);
            assert_eq!(explicit_empty.facts.get().empty, TruthState::KnownTrue);
            assert!(matches!(
                *explicit_empty.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));

            let mut known_nonempty = RelationCore::universe(local.clone());
            *known_nonempty.memo.feasibility_sample.borrow_mut() =
                Memo::Present(ctx.int_vec([1, 0]));
            known_nonempty.set_rational(true);
            assert_eq!(known_nonempty.facts.get().empty, TruthState::KnownFalse);
            assert!(matches!(
                *known_nonempty.memo.feasibility_sample.borrow(),
                Memo::Present(_)
            ));

            known_nonempty.set_rational(false);
            assert_eq!(known_nonempty.facts.get().empty, TruthState::Unknown);
            assert!(matches!(
                *known_nonempty.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));

            let mut known_empty = RelationCore::universe(local);
            let mut facts = known_empty.facts.get();
            facts.empty = TruthState::KnownTrue;
            known_empty.facts.set(facts);
            known_empty.semantic_flags |= FLAG_RATIONAL;
            *known_empty.memo.feasibility_sample.borrow_mut() = Memo::Present(ctx.int_vec([1, 0]));
            known_empty.set_rational(false);
            assert_eq!(known_empty.facts.get().empty, TruthState::KnownTrue);
            assert!(matches!(
                *known_empty.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));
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
            relation.core.facts.set(UnionFacts {
                disjoint: TruthState::KnownTrue,
                normalized: TruthState::KnownTrue,
            });
            relation.core.memo.simple_hulls.borrow_mut()[0] = Memo::Present(Rc::clone(&basic.core));
            let model = ctx
                .params_space(3)
                .set_dim_name(SpaceDim::Param, 0, "b")
                .set_dim_name(SpaceDim::Param, 1, "a")
                .set_dim_name(SpaceDim::Param, 2, "c");
            let aligned = relation.align_params_to(&model);
            assert_eq!(aligned.core.facts.get().normalized, TruthState::Unknown);
            assert!(matches!(
                aligned.core.memo.simple_hulls.borrow()[0],
                Memo::NotComputed
            ));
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
