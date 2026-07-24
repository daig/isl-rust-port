//! Final basic-set and set representations.

use std::cmp::Ordering;
use std::ops::{Bound, Range, RangeBounds};

use crate::aff::{Aff, MultiAff};
use crate::low_level::{Constraint, IntMat, SetMatrixOrder};
use crate::private::coeff::CoefficientLayout;
use crate::private::composite::StoredResult2;
use crate::private::int::Integer;
use crate::private::relation::{BasicRelationData, RelationData, RelationDim};
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::private::typed_handle::TypedSetHandle;
use crate::space::reorder::ReorderingPlan;
use crate::{
    Anonymous, BasicSetDim, Context, Dyn, Id, IntoIdArg, IntoName, IntoVal, LocalSpace, Map,
    MapSpace, MultiVal, Pair, Point, SetDim, SetSpace, Space, SpaceDim, SpaceTuple, TupleSpec, Val,
};

/// One conjunction of affine constraints over a typed set space.
#[must_use]
pub struct BasicSet<S: TupleSpec = Dyn> {
    pub(crate) handle: TypedSetHandle<S, BasicRelationData>,
}

/// A finite union of basic sets over one typed set space.
#[must_use]
pub struct Set<S: TupleSpec = Dyn> {
    pub(crate) handle: TypedSetHandle<S, RelationData>,
}

/// A fixed half-open box result represented by affine offset and exact size.
#[must_use]
pub struct FixedBox<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    space: MapSpace<D, R>,
    values: StoredResult2<MultiAff<D, R>, MultiVal<R>>,
}

/// A stride and affine offset for one typed set coordinate.
#[must_use]
pub struct StrideInfo<S: TupleSpec = Dyn> {
    values: StoredResult2<Val, Aff<S>>,
}

impl<S: TupleSpec> BasicSet<S> {
    /// Constructs the empty basic set in `space`.
    pub fn empty(space: SetSpace<S>) -> BasicSet<S> {
        let layout = set_layout(&space, 0);
        Self::new(space, BasicRelationData::empty(layout))
    }

    /// Constructs the unconstrained basic set in `space`.
    pub fn universe(space: SetSpace<S>) -> BasicSet<S> {
        let layout = set_layout(&space, 0);
        Self::new(space, BasicRelationData::universe(layout))
    }

    /// Constructs the nonnegative orthant in `space`.
    pub fn nat_universe(space: SetSpace<S>) -> BasicSet<S> {
        let mut result = Self::universe(space);
        for pos in 0..result.dim(BasicSetDim::Param) {
            result = result.lower_bound(BasicSetDim::Param, pos, 0);
        }
        for pos in 0..result.dim(BasicSetDim::Set) {
            result = result.lower_bound(BasicSetDim::Set, pos, 0);
        }
        result
    }

    /// Constructs a box with inclusive rational point bounds.
    pub fn box_from_points(lower: Point<S>, upper: Point<S>) -> BasicSet<S> {
        assert!(
            lower.ctx().same_context(upper.ctx()) && lower.space() == upper.space(),
            "box endpoints have incompatible spaces"
        );
        let mut result = Self::universe(lower.space().clone());
        for pos in 0..lower.space().as_space().dim(SpaceDim::Set) {
            result = result.add_rational_bound(
                BasicSetDim::Set,
                pos,
                lower.coordinate(SetDim::Set, pos),
                true,
            );
            result = result.add_rational_bound(
                BasicSetDim::Set,
                pos,
                upper.coordinate(SetDim::Set, pos),
                false,
            );
        }
        result
    }

    /// Reconstructs a basic set from exact constraint matrices.
    pub fn from_constraint_matrices(
        space: SetSpace<S>,
        equalities: IntMat,
        inequalities: IntMat,
        order: SetMatrixOrder,
    ) -> BasicSet<S> {
        let layout = set_layout(&space, infer_set_divs(&space, &equalities, order));
        let context = space.as_space().ctx().clone();
        let data =
            BasicRelationData::from_set_matrices(&context, layout, equalities, inequalities, order);
        Self::new(space, data)
    }

    pub(crate) fn new(space: SetSpace<S>, data: BasicRelationData) -> BasicSet<S> {
        BasicSet {
            handle: TypedSetHandle::new_checked(space, data, validate_basic_set),
        }
    }

    pub(crate) fn from_parts(
        space: SetSpace<S>,
        payload: CowHandle<BasicRelationData>,
    ) -> BasicSet<S> {
        BasicSet {
            handle: TypedSetHandle::from_parts(space, payload, validate_basic_set),
        }
    }

    pub(crate) fn payload(&self) -> &BasicRelationData {
        self.handle.payload()
    }

    /// Returns the retaining context.
    pub fn ctx(&self) -> &Context {
        self.space().as_space().ctx()
    }

    /// Writes the C `isl_basic_set_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!(
            "{}",
            crate::set::structural::format_basic_relation_dump(
                self.space().as_space(),
                self.payload(),
            )
        );
    }

    /// Returns the stable typed set space.
    pub fn space(&self) -> &SetSpace<S> {
        self.handle.space()
    }

    /// Returns an owned local space with all division definitions.
    pub fn local_space(&self) -> LocalSpace {
        self.payload().local_space(self.space().as_space().clone())
    }

    /// Returns the selected dimension count.
    pub fn dim(&self, dim: BasicSetDim) -> usize {
        match dim {
            BasicSetDim::Param => self.payload().layout().parameter_count(),
            BasicSetDim::Set => self.payload().layout().input_or_set_count(),
            BasicSetDim::Div => self.payload().layout().division_count(),
        }
    }

    /// Returns the total parameter, set, and local-division count.
    pub fn total_dim(&self) -> usize {
        self.dim(BasicSetDim::Param) + self.dim(BasicSetDim::Set) + self.dim(BasicSetDim::Div)
    }

    /// Returns whether this basic set is in rational mode.
    pub fn is_rational(&self) -> bool {
        self.payload().is_rational()
    }

    /// Returns whether stored structural evidence proves emptiness.
    pub fn plain_is_empty(&self) -> bool {
        self.payload().plain_is_empty()
    }

    /// Returns whether this is a structurally unconstrained universe.
    pub fn plain_is_universe(&self) -> bool {
        self.payload().plain_is_universe()
    }

    /// Compares exact ordered rows and local divisions.
    pub fn plain_is_equal(&self, other: &BasicSet<S>) -> bool {
        self.space()
            .as_space()
            .structural_cmp(other.space().as_space())
            .then_with(|| self.payload().structural_cmp(other.payload()))
            == Ordering::Equal
    }

    /// Returns one dimension identifier.
    pub fn dim_id(&self, dim: BasicSetDim, pos: usize) -> Option<Id> {
        self.space()
            .as_space()
            .dim_id(basic_set_space_dim(dim), pos)
    }

    /// Returns one dimension name.
    pub fn dim_name(&self, dim: BasicSetDim, pos: usize) -> Option<&str> {
        if dim == BasicSetDim::Div {
            assert!(
                pos < self.dim(dim),
                "local division position is out of bounds"
            );
            None
        } else {
            self.space()
                .as_space()
                .dim_name(basic_set_space_dim(dim), pos)
        }
    }

    /// Returns the set tuple name.
    pub fn tuple_name(&self) -> Option<&str> {
        self.space().as_space().tuple_name(SpaceTuple::Set)
    }

    /// Finds the first dimension named `name`.
    pub fn find_dim_by_name(&self, dim: BasicSetDim, name: &str) -> Option<usize> {
        if dim == BasicSetDim::Div {
            None
        } else {
            self.space()
                .as_space()
                .find_dim_by_name(basic_set_space_dim(dim), name)
        }
    }

    /// Returns one local division expression.
    pub fn local_div(&self, pos: usize) -> Aff<S> {
        assert!(
            (0..self.payload().layout().division_count()).all(|div| !self
                .payload()
                .divisions()
                .element(div, 0)
                .is_zero()),
            "some local division expressions are unknown"
        );
        self.local_space().div(pos).retag()
    }

    /// Iterates through equality rows followed by inequality rows.
    pub fn constraints(&self) -> impl ExactSizeIterator<Item = Constraint> + '_ {
        let local = self.local_space();
        self.payload().rows().map(move |(equality, row)| {
            Constraint::from_row(
                if equality {
                    crate::low_level::constraint::ConstraintKind::Equality
                } else {
                    crate::low_level::constraint::ConstraintKind::Inequality
                },
                local.clone(),
                &row,
            )
        })
    }

    /// Adds one compatible equality or inequality.
    pub fn add_constraint(self, constraint: Constraint) -> BasicSet<S> {
        let local = self.local_space();
        assert!(
            local.is_equal(&constraint.local_space()),
            "constraint local space does not match the basic set"
        );
        self.handle
            .transaction(
                |space, data| {
                    if constraint.is_equality() {
                        data.add_equality(constraint.row());
                    } else {
                        data.add_inequality(constraint.row());
                    }
                    space.clone()
                },
                validate_basic_set,
            )
            .into()
    }

    /// Returns a defining equality whose later coefficients are zero.
    pub fn defining_equality(&self, dim: BasicSetDim, pos: usize) -> Option<Constraint> {
        let column = relation_column(self.payload().layout(), basic_set_relation_dim(dim), pos);
        self.payload()
            .equalities()
            .data()
            .chunks(self.payload().equalities().cols())
            .find(|row| !row[column].is_zero() && row[column + 1..].iter().all(Integer::is_zero))
            .map(|row| {
                Constraint::from_row(
                    crate::low_level::constraint::ConstraintKind::Equality,
                    self.local_space(),
                    row,
                )
            })
    }

    /// Returns opposing defining inequalities, when both are structurally present.
    pub fn defining_inequalities(
        &self,
        dim: BasicSetDim,
        pos: usize,
    ) -> Option<(Constraint, Constraint)> {
        let column = relation_column(self.payload().layout(), basic_set_relation_dim(dim), pos);
        let inequality_table = self.payload().inequalities();
        let rows = inequality_table
            .data()
            .chunks(inequality_table.cols())
            .collect::<Vec<_>>();
        for (index, first) in rows.iter().enumerate() {
            if first[column].is_zero()
                || first[column].cmp_abs(&Integer::one()) == Ordering::Equal
                || first[column + 1..].iter().any(|value| !value.is_zero())
            {
                continue;
            }
            for second in &rows[index + 1..] {
                if !first[1..].iter().zip(&second[1..]).all(|(left, right)| {
                    let mut sum = left.clone();
                    sum.add_assign(right);
                    sum.is_zero()
                }) {
                    continue;
                }
                let mut constant_sum = first[0].clone();
                constant_sum.add_assign(&second[0]);
                if constant_sum.cmp_abs(&first[column]) != Ordering::Less {
                    continue;
                }
                let (lower, upper) = if first[column].sign() == Ordering::Greater {
                    (*first, *second)
                } else {
                    (*second, *first)
                };
                let local = self.local_space();
                return Some((
                    Constraint::from_row(
                        crate::low_level::constraint::ConstraintKind::Inequality,
                        local.clone(),
                        lower,
                    ),
                    Constraint::from_row(
                        crate::low_level::constraint::ConstraintKind::Inequality,
                        local,
                        upper,
                    ),
                ));
            }
        }
        None
    }

    /// Exports equality rows in the requested block order.
    pub fn equalities_matrix(&self, order: SetMatrixOrder) -> IntMat {
        self.payload().export_set_matrix(self.ctx(), true, order)
    }

    /// Exports inequality rows in the requested block order.
    pub fn inequalities_matrix(&self, order: SetMatrixOrder) -> IntMat {
        self.payload().export_set_matrix(self.ctx(), false, order)
    }

    /// Returns structural coefficient signs for selected dimensions.
    pub fn dim_signs(&self, dim: BasicSetDim, range: impl RangeBounds<usize>) -> Vec<Ordering> {
        let range = normalize_range(range, self.dim(dim));
        range
            .map(|pos| direct_dimension_sign(self.ctx(), self.payload(), dim, pos))
            .collect()
    }

    /// Returns whether selected dimensions occur in any row or active division.
    pub fn involves_dims(&self, dim: BasicSetDim, range: impl RangeBounds<usize>) -> bool {
        let range = normalize_range(range, self.dim(dim));
        self.payload()
            .involves_dims(basic_set_relation_dim(dim), range)
    }

    /// Removes constraints involving selected dimensions.
    pub fn drop_constraints_involving(
        self,
        dim: BasicSetDim,
        range: impl RangeBounds<usize>,
    ) -> BasicSet<S> {
        self.filter_constraints(dim, range, true)
    }

    /// Removes constraints not involving selected dimensions.
    pub fn drop_constraints_not_involving(
        self,
        dim: BasicSetDim,
        range: impl RangeBounds<usize>,
    ) -> BasicSet<S> {
        self.filter_constraints(dim, range, false)
    }

    /// Fixes one dimension to an exact integer.
    pub fn fix(self, dim: BasicSetDim, pos: usize, value: impl IntoVal) -> BasicSet<S> {
        let value = value.into_val(self.ctx());
        let value = crate::low_level::vec::integer_from_val(self.ctx(), value);
        self.add_scalar_constraint(dim, pos, value, ScalarConstraint::Equal)
    }

    /// Adds an inclusive integer lower bound.
    pub fn lower_bound(self, dim: BasicSetDim, pos: usize, value: impl IntoVal) -> BasicSet<S> {
        let value = value.into_val(self.ctx());
        let value = crate::low_level::vec::integer_from_val(self.ctx(), value);
        self.add_scalar_constraint(dim, pos, value, ScalarConstraint::Lower)
    }

    /// Adds an inclusive integer upper bound.
    pub fn upper_bound(self, dim: BasicSetDim, pos: usize, value: impl IntoVal) -> BasicSet<S> {
        let value = value.into_val(self.ctx());
        let value = crate::low_level::vec::integer_from_val(self.ctx(), value);
        self.add_scalar_constraint(dim, pos, value, ScalarConstraint::Upper)
    }

    /// Returns a structurally evident fixed rational value.
    pub fn plain_fixed_value(&self, dim: BasicSetDim, pos: usize) -> Option<Val> {
        plain_fixed_value(self.ctx(), self.payload(), basic_set_relation_dim(dim), pos)
    }

    /// Appends anonymous parameters.
    pub fn add_params(self, n: usize) -> BasicSet<S> {
        let pos = self.dim(BasicSetDim::Param);
        self.insert_params(pos, n)
    }

    /// Appends anonymous set dimensions and weakens the tuple proof.
    pub fn add_set_dims(self, n: usize) -> BasicSet<S::Weakened> {
        let pos = self.dim(BasicSetDim::Set);
        self.insert_set_dims(pos, n)
    }

    /// Inserts anonymous parameters.
    pub fn insert_params(self, at: usize, n: usize) -> BasicSet<S> {
        BasicSet {
            handle: self.handle.transaction(
                |space, data| {
                    data.insert_dims(RelationDim::Parameter, at, n);
                    SetSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::Param,
                        at,
                        n,
                    ))
                },
                validate_basic_set,
            ),
        }
    }

    /// Inserts anonymous set dimensions and weakens the tuple proof.
    pub fn insert_set_dims(self, at: usize, n: usize) -> BasicSet<S::Weakened> {
        BasicSet {
            handle: self.handle.transaction(
                |space, data| {
                    data.insert_dims(RelationDim::InputOrSet, at, n);
                    SetSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::Set,
                        at,
                        n,
                    ))
                },
                validate_basic_set,
            ),
        }
    }

    /// Moves ordinary parameter or set dimensions.
    pub fn move_dims(
        self,
        dst: (SetDim, usize),
        src: (SetDim, usize),
        n: usize,
    ) -> BasicSet<S::Weakened> {
        assert!(
            dst.0 != src.0,
            "same-kind moves preserve a stronger signature"
        );
        BasicSet {
            handle: self.handle.transaction(
                |space, data| {
                    data.move_dims(
                        set_relation_dim(dst.0),
                        dst.1,
                        set_relation_dim(src.0),
                        src.1,
                        n,
                    );
                    SetSpace::from_valid_space(space.as_space().clone().move_dims(
                        (set_space_dim(dst.0), dst.1),
                        (set_space_dim(src.0), src.1),
                        n,
                    ))
                },
                validate_basic_set,
            ),
        }
    }

    /// Reorders parameters to the named model.
    pub fn align_params(self, model: Space) -> BasicSet<S> {
        BasicSet {
            handle: self.handle.transaction(
                |space, data| {
                    let plan =
                        ReorderingPlan::for_parameter_alignment(space.as_space().clone(), &model);
                    data.reorder_params(&plan);
                    SetSpace::from_valid_space(plan.into_target())
                },
                validate_basic_set,
            ),
        }
    }

    /// Negates every set coordinate.
    pub fn neg(self) -> BasicSet<S> {
        BasicSet {
            handle: self.handle.transaction(
                |space, data| {
                    data.negate_coordinates(
                        RelationDim::InputOrSet,
                        0..space.as_space().dim(SpaceDim::Set),
                    );
                    space.clone()
                },
                validate_basic_set,
            ),
        }
    }

    /// Replaces one ordinary dimension name.
    pub fn set_dim_name<'a>(
        self,
        dim: BasicSetDim,
        pos: usize,
        name: impl IntoName<'a>,
    ) -> BasicSet<S> {
        assert!(dim != BasicSetDim::Div, "local divisions cannot be named");
        let space = SetSpace::from_valid_space(self.space().as_space().clone().set_dim_name(
            basic_set_space_dim(dim),
            pos,
            name,
        ));
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Flattens tuple identity and nested shape.
    pub fn flatten(self) -> BasicSet<Anonymous> {
        let (space, payload) = self.handle.into_parts();
        BasicSet::from_parts(space.flatten_tuple(), payload)
    }

    /// Returns whether the set tuple is a wrapped map.
    pub fn is_wrapping(&self) -> bool {
        self.space().as_space().is_wrapping()
    }

    /// Forms a set union without coalescing.
    pub fn union(self, other: BasicSet<S>) -> Set<S> {
        assert!(
            self.ctx().same_context(other.ctx()) && self.space() == other.space(),
            "basic set union operands have incompatible spaces"
        );
        let (space, left) = self.handle.into_parts();
        let (_, right) = other.handle.into_parts();
        let pieces = [left, right]
            .into_iter()
            .filter(|piece| !piece.get().plain_is_empty())
            .collect();
        Set::new(space, RelationData::from_pieces(pieces, false))
    }

    fn filter_constraints(
        self,
        dim: BasicSetDim,
        range: impl RangeBounds<usize>,
        involving: bool,
    ) -> BasicSet<S> {
        let range = normalize_range(range, self.dim(dim));
        BasicSet {
            handle: self.handle.transaction(
                |space, data| {
                    data.drop_constraints(basic_set_relation_dim(dim), range, involving);
                    space.clone()
                },
                validate_basic_set,
            ),
        }
    }

    fn add_scalar_constraint(
        self,
        dim: BasicSetDim,
        pos: usize,
        value: Integer,
        kind: ScalarConstraint,
    ) -> BasicSet<S> {
        let column = relation_column(self.payload().layout(), basic_set_relation_dim(dim), pos);
        let mut row = vec![Integer::zero(); self.payload().layout().constraint_cols()];
        let local = self.local_space();
        match kind {
            ScalarConstraint::Equal => {
                row[0].set_neg(&value);
                row[column].assign_i64(1);
                self.add_constraint(Constraint::from_row(
                    crate::low_level::constraint::ConstraintKind::Equality,
                    local,
                    &row,
                ))
            }
            ScalarConstraint::Lower => {
                row[0].set_neg(&value);
                row[column].assign_i64(1);
                self.add_constraint(Constraint::from_row(
                    crate::low_level::constraint::ConstraintKind::Inequality,
                    local,
                    &row,
                ))
            }
            ScalarConstraint::Upper => {
                row[0].assign(&value);
                row[column].assign_i64(-1);
                self.add_constraint(Constraint::from_row(
                    crate::low_level::constraint::ConstraintKind::Inequality,
                    local,
                    &row,
                ))
            }
        }
    }

    fn add_rational_bound(
        self,
        dim: BasicSetDim,
        pos: usize,
        value: Val,
        lower: bool,
    ) -> BasicSet<S> {
        assert!(value.is_rational(), "box coordinates must be rational");
        let denominator_value = value.denominator().unwrap();
        let numerator =
            crate::low_level::vec::integer_from_val(self.ctx(), value * denominator_value.clone());
        let denominator = crate::low_level::vec::integer_from_val(self.ctx(), denominator_value);
        let column = relation_column(self.payload().layout(), basic_set_relation_dim(dim), pos);
        let mut row = vec![Integer::zero(); self.payload().layout().constraint_cols()];
        if lower {
            row[0].set_neg(&numerator);
            row[column].assign(&denominator);
        } else {
            row[0].assign(&numerator);
            row[column].set_neg(&denominator);
        }
        let local = self.local_space();
        self.add_constraint(Constraint::from_row(
            crate::low_level::constraint::ConstraintKind::Inequality,
            local,
            &row,
        ))
    }
}

impl BasicSet<Dyn> {
    /// Parses one complete basic set.
    pub fn parse(ctx: &Context, text: &str) -> Result<BasicSet<Dyn>, crate::ParseError> {
        <Self as crate::Parse>::parse(ctx, text)
    }

    /// Replaces the dynamic set tuple identifier.
    pub fn set_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> BasicSet<Dyn> {
        let space = SetSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .set_tuple_id(SpaceTuple::Set, id),
        );
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Replaces the dynamic set tuple name.
    pub fn set_tuple_name<'a>(self, name: impl IntoName<'a>) -> BasicSet<Dyn> {
        let space = SetSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .set_tuple_name(SpaceTuple::Set, name),
        );
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }
}

impl TryFrom<Constraint> for BasicSet<Dyn> {
    type Error = Constraint;

    fn try_from(value: Constraint) -> Result<Self, Constraint> {
        if !value.local_space().is_set() {
            return Err(value);
        }
        let local = value.local_space();
        let space = SetSpace::<Dyn>::from_valid_space(local.space());
        let layout = set_layout(&space, local.dim(crate::LocalSpaceDim::Div));
        Ok(BasicSet::new(
            space,
            BasicRelationData::from_constraint(
                layout,
                local.division_table().clone(),
                value.is_equality(),
                value.row(),
            ),
        ))
    }
}

impl BasicSet<Anonymous> {
    /// Interprets a zero-tuple set as a parameter-domain basic set.
    pub fn from_params(params: BasicSet<Anonymous>) -> BasicSet<Anonymous> {
        assert_eq!(params.dim(BasicSetDim::Set), 0);
        params
    }
}

impl<D: TupleSpec, R: TupleSpec> BasicSet<Pair<D, R>> {
    /// Unwraps a nested set tuple as a basic map.
    pub fn unwrap(self) -> crate::BasicMap<D, R> {
        let (space, payload) = self.handle.into_parts();
        let map_space = space.unwrap();
        let mut payload = payload;
        let divisions = payload.get().layout().division_count();
        payload.make_mut().reclassify(CoefficientLayout::map(
            map_space.as_space().dim(SpaceDim::Param),
            map_space.as_space().dim(SpaceDim::In),
            map_space.as_space().dim(SpaceDim::Out),
            divisions,
        ));
        crate::BasicMap::from_parts(map_space, payload)
    }
}

impl<S: TupleSpec> From<Point<S>> for BasicSet<S> {
    fn from(point: Point<S>) -> Self {
        let mut result = Self::universe(point.space().clone());
        let denominator = point.row()[0].clone();
        for pos in 0..result.dim(BasicSetDim::Param) {
            let mut row = vec![Integer::zero(); result.payload().layout().constraint_cols()];
            row[0].set_neg(&point.row()[1 + pos]);
            row[1 + pos].assign(&denominator);
            let constraint = Constraint::from_row(
                crate::low_level::constraint::ConstraintKind::Equality,
                result.local_space(),
                &row,
            );
            result = result.add_constraint(constraint);
        }
        for pos in 0..result.dim(BasicSetDim::Set) {
            let mut row = vec![Integer::zero(); result.payload().layout().constraint_cols()];
            row[0].set_neg(&point.row()[1 + result.dim(BasicSetDim::Param) + pos]);
            let column = relation_column(result.payload().layout(), RelationDim::InputOrSet, pos);
            row[column].assign(&denominator);
            let constraint = Constraint::from_row(
                crate::low_level::constraint::ConstraintKind::Equality,
                result.local_space(),
                &row,
            );
            result = result.add_constraint(constraint);
        }
        result
    }
}

impl<S: TupleSpec> Clone for BasicSet<S> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl<S: TupleSpec> From<TypedSetHandle<S, BasicRelationData>> for BasicSet<S> {
    fn from(handle: TypedSetHandle<S, BasicRelationData>) -> Self {
        Self { handle }
    }
}

impl<S: TupleSpec> Set<S> {
    /// Constructs an empty union in `space`.
    pub fn empty(space: SetSpace<S>) -> Set<S> {
        Self::new(space, RelationData::empty())
    }

    /// Constructs the unconstrained set in `space`.
    pub fn universe(space: SetSpace<S>) -> Set<S> {
        BasicSet::universe(space).into()
    }

    /// Constructs the nonnegative orthant in `space`.
    pub fn nat_universe(space: SetSpace<S>) -> Set<S> {
        BasicSet::nat_universe(space).into()
    }

    /// Constructs a box with inclusive point bounds.
    pub fn box_from_points(lower: Point<S>, upper: Point<S>) -> Set<S> {
        BasicSet::box_from_points(lower, upper).into()
    }

    pub(crate) fn new(space: SetSpace<S>, data: RelationData) -> Set<S> {
        Set {
            handle: TypedSetHandle::new_checked(space, data, validate_set),
        }
    }

    pub(crate) fn from_parts(space: SetSpace<S>, payload: CowHandle<RelationData>) -> Set<S> {
        Set {
            handle: TypedSetHandle::from_parts(space, payload, validate_set),
        }
    }

    /// Returns the retaining context.
    pub fn ctx(&self) -> &Context {
        self.space().as_space().ctx()
    }

    /// Writes the C `isl_set_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!(
            "{}",
            crate::set::structural::format_relation_dump(
                self.space().as_space(),
                self.handle.payload(),
            )
        );
    }

    /// Returns the stable typed set space.
    pub fn space(&self) -> &SetSpace<S> {
        self.handle.space()
    }

    /// Returns the selected ordinary dimension count.
    pub fn dim(&self, dim: SetDim) -> usize {
        self.space().as_space().dim(set_space_dim(dim))
    }

    /// Returns the total parameter and set dimension count.
    pub fn total_dim(&self) -> usize {
        self.dim(SetDim::Param) + self.dim(SetDim::Set)
    }

    /// Returns one dimension identifier.
    pub fn dim_id(&self, dim: SetDim, pos: usize) -> Option<Id> {
        self.space().as_space().dim_id(set_space_dim(dim), pos)
    }

    /// Returns one dimension name.
    pub fn dim_name(&self, dim: SetDim, pos: usize) -> Option<&str> {
        self.space().as_space().dim_name(set_space_dim(dim), pos)
    }

    /// Finds one dimension identifier.
    pub fn find_dim_by_id(&self, dim: SetDim, id: &Id) -> Option<usize> {
        self.space()
            .as_space()
            .find_dim_by_id(set_space_dim(dim), id)
    }

    /// Finds one dimension name.
    pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize> {
        self.space()
            .as_space()
            .find_dim_by_name(set_space_dim(dim), name)
    }

    /// Returns whether one dimension has an identifier.
    pub fn has_dim_id(&self, dim: SetDim, pos: usize) -> bool {
        self.space().as_space().has_dim_id(set_space_dim(dim), pos)
    }

    /// Returns whether one dimension has a name.
    pub fn has_dim_name(&self, dim: SetDim, pos: usize) -> bool {
        self.space()
            .as_space()
            .has_dim_name(set_space_dim(dim), pos)
    }

    /// Returns the set tuple identifier.
    pub fn tuple_id(&self) -> Option<Id> {
        self.space().as_space().tuple_id(SpaceTuple::Set)
    }

    /// Returns the set tuple name.
    pub fn tuple_name(&self) -> Option<&str> {
        self.space().as_space().tuple_name(SpaceTuple::Set)
    }

    /// Returns whether the set tuple has an identifier.
    pub fn has_tuple_id(&self) -> bool {
        self.space().as_space().has_tuple_id(SpaceTuple::Set)
    }

    /// Returns whether the set tuple has a name.
    pub fn has_tuple_name(&self) -> bool {
        self.space().as_space().has_tuple_name(SpaceTuple::Set)
    }

    /// Returns whether two sets have equal dynamic spaces.
    pub fn has_equal_space(&self, other: &Set<S>) -> bool {
        self.space() == other.space()
    }

    /// Returns whether the set tuple wraps a map.
    pub fn is_wrapping(&self) -> bool {
        self.space().as_space().is_wrapping()
    }

    /// Returns whether stored structure proves emptiness.
    pub fn plain_is_empty(&self) -> bool {
        self.handle.payload().plain_is_empty()
    }

    /// Returns whether this is a structural universe.
    pub fn plain_is_universe(&self) -> bool {
        self.handle.payload().plain_is_universe()
    }

    /// Compares ordered basic pieces exactly.
    pub fn plain_is_equal(&self, other: &Set<S>) -> bool {
        assert_compatible_set_spaces(self.space(), other.space());
        self.handle.payload().plain_is_equal(other.handle.payload())
    }

    /// Returns only structurally proven disjointness.
    pub fn plain_is_disjoint(&self, other: &Set<S>) -> bool {
        assert!(
            self.ctx().same_context(other.ctx()),
            "sets belong to different Contexts"
        );
        if self.plain_is_empty() || other.plain_is_empty() {
            return true;
        }
        if !self.space().as_space().tuple_is_equal(
            crate::SpaceTuple::Set,
            other.space().as_space(),
            crate::SpaceTuple::Set,
        ) {
            return true;
        }
        if !self
            .space()
            .as_space()
            .has_equal_params(other.space().as_space())
            || self.plain_is_equal(other)
        {
            return false;
        }
        self.handle.payload().pieces().iter().all(|left| {
            other
                .handle
                .payload()
                .pieces()
                .iter()
                .all(|right| basic_plain_is_disjoint(self.ctx(), left.get(), right.get()))
        })
    }

    /// Compares ordered structural pieces.
    pub fn structural_cmp(&self, other: &Set<S>) -> Ordering {
        self.handle.payload().structural_cmp(
            self.space().as_space(),
            other.handle.payload(),
            other.space().as_space(),
        )
    }

    /// Returns whether selected dimensions occur in any basic piece.
    pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
        let range = normalize_range(range, self.dim(dim));
        self.handle.payload().pieces().iter().any(|piece| {
            piece
                .get()
                .involves_dims(set_relation_dim(dim), range.clone())
        })
    }

    /// Returns whether any basic piece contains local divisions.
    pub fn involves_locals(&self) -> bool {
        self.handle
            .payload()
            .pieces()
            .iter()
            .any(|piece| piece.get().layout().division_count() != 0)
    }

    /// Returns a structurally evident fixed value common to every piece.
    pub fn plain_fixed_value(&self, dim: SetDim, pos: usize) -> Option<Val> {
        let mut pieces = self.handle.payload().pieces().iter();
        let first = pieces.next()?;
        let value = plain_fixed_value(self.ctx(), first.get(), set_relation_dim(dim), pos)?;
        pieces
            .all(|piece| {
                plain_fixed_value(self.ctx(), piece.get(), set_relation_dim(dim), pos)
                    .is_some_and(|candidate| candidate == value)
            })
            .then_some(value)
    }

    /// Returns fixed set coordinates, using NaN for non-fixed coordinates.
    pub fn plain_fixed_values(&self) -> MultiVal<S> {
        let space =
            SetSpace::from_valid_space(self.space().as_space().clone().project_out_all_params());
        MultiVal::from_iter(
            space,
            (0..self.dim(SetDim::Set)).map(|pos| {
                self.plain_fixed_value(SetDim::Set, pos)
                    .unwrap_or_else(|| Val::nan(self.ctx()))
            }),
        )
    }

    /// Returns whether a direct lower-bound coefficient is stored.
    pub fn dim_has_any_lower_bound(&self, dim: SetDim, pos: usize) -> bool {
        self.has_bound(dim, pos, Ordering::Greater, false)
    }

    /// Returns whether a direct upper-bound coefficient is stored.
    pub fn dim_has_any_upper_bound(&self, dim: SetDim, pos: usize) -> bool {
        self.has_bound(dim, pos, Ordering::Less, false)
    }

    /// Returns whether every nonempty piece stores a lower bound.
    pub fn dim_has_lower_bound(&self, dim: SetDim, pos: usize) -> bool {
        self.has_bound(dim, pos, Ordering::Greater, true)
    }

    /// Returns whether every nonempty piece stores an upper bound.
    pub fn dim_has_upper_bound(&self, dim: SetDim, pos: usize) -> bool {
        self.has_bound(dim, pos, Ordering::Less, true)
    }

    /// Returns whether both direct lower and upper bounds are stored.
    pub fn dim_is_bounded(&self, dim: SetDim, pos: usize) -> bool {
        self.dim_has_lower_bound(dim, pos) && self.dim_has_upper_bound(dim, pos)
    }

    /// Returns a structurally evident residue class `(modulus, residue)`.
    pub fn dim_residue_class(&self, pos: usize) -> (Val, Val) {
        assert!(
            pos < self.dim(SetDim::Set),
            "set dimension is out of bounds"
        );
        let mut pieces = self.handle.payload().pieces().iter();
        let Some(first) = pieces.next() else {
            return (Val::zero(self.ctx()), Val::zero(self.ctx()));
        };
        let (mut modulus, mut residue) = basic_residue_class(self.ctx(), first.get(), pos);
        for piece in pieces {
            let (piece_modulus, piece_residue) = basic_residue_class(self.ctx(), piece.get(), pos);
            modulus.gcd_assign(&piece_modulus);
            let mut difference = residue.clone();
            difference.sub_assign(&piece_residue);
            modulus.gcd_assign(&difference);
            if !modulus.is_zero() {
                residue = Integer::div_rem_floor(&residue, &modulus).1;
            }
            if modulus.is_one() {
                residue.assign_i64(0);
                break;
            }
        }
        (
            crate::low_level::vec::integer_to_val(self.ctx(), &modulus),
            crate::low_level::vec::integer_to_val(self.ctx(), &residue),
        )
    }

    /// Returns whether this is one structurally axis-aligned basic box.
    pub fn is_box(&self) -> bool {
        let [piece] = self.handle.payload().pieces() else {
            return false;
        };
        let data = piece.get();
        if data.layout().division_count() != 0 {
            return false;
        }
        let dimensions = data.layout().input_or_set();
        (0..dimensions.len()).all(|pos| {
            let column = dimensions.start + pos;
            if let Some(row) = data
                .equalities()
                .data()
                .chunks(data.equalities().cols())
                .find(|row| !row[column].is_zero())
            {
                return row[dimensions.clone()]
                    .iter()
                    .enumerate()
                    .all(|(other, coefficient)| other == pos || coefficient.is_zero());
            }
            let mut lower = false;
            let mut upper = false;
            for row in data
                .inequalities()
                .data()
                .chunks(data.inequalities().cols())
                .filter(|row| !row[column].is_zero())
            {
                if row[dimensions.clone()]
                    .iter()
                    .enumerate()
                    .any(|(other, coefficient)| other != pos && !coefficient.is_zero())
                {
                    return false;
                }
                if row[column].sign() == Ordering::Greater {
                    lower = true;
                } else {
                    upper = true;
                }
            }
            lower && upper
        })
    }

    /// Unions two sets without implicit coalescing or sorting.
    pub fn union(self, other: Set<S>) -> Set<S> {
        self.union_with(other, false)
    }

    /// Unions two sets while recording the caller's disjointness proof.
    pub fn union_disjoint(self, other: Set<S>) -> Set<S> {
        self.union_with(other, true)
    }

    /// Fixes one ordinary dimension to an integer.
    pub fn fix(self, dim: SetDim, pos: usize, value: impl IntoVal) -> Set<S> {
        let value = value.into_val(self.ctx());
        self.map_basic(move |basic| basic.fix(set_to_basic_dim(dim), pos, value.clone()))
    }

    /// Adds an inclusive integer lower bound.
    pub fn lower_bound(self, dim: SetDim, pos: usize, value: impl IntoVal) -> Set<S> {
        let value = value.into_val(self.ctx());
        self.map_basic(move |basic| basic.lower_bound(set_to_basic_dim(dim), pos, value.clone()))
    }

    /// Adds an inclusive integer upper bound.
    pub fn upper_bound(self, dim: SetDim, pos: usize, value: impl IntoVal) -> Set<S> {
        let value = value.into_val(self.ctx());
        self.map_basic(move |basic| basic.upper_bound(set_to_basic_dim(dim), pos, value.clone()))
    }

    /// Adds componentwise lower bounds.
    pub fn lower_bound_values(self, bound: MultiVal<S>) -> Set<S> {
        assert!(self.space() == &bound.checked_set_space());
        bound
            .values()
            .iter()
            .cloned()
            .enumerate()
            .fold(self, |set, (pos, value)| {
                set.lower_bound(SetDim::Set, pos, value)
            })
    }

    /// Adds componentwise upper bounds.
    pub fn upper_bound_values(self, bound: MultiVal<S>) -> Set<S> {
        assert!(self.space() == &bound.checked_set_space());
        bound
            .values()
            .iter()
            .cloned()
            .enumerate()
            .fold(self, |set, (pos, value)| {
                set.upper_bound(SetDim::Set, pos, value)
            })
    }

    /// Equates two ordinary dimensions.
    pub fn equate(self, lhs: SetDim, lhs_pos: usize, rhs: SetDim, rhs_pos: usize) -> Set<S> {
        self.map_basic(move |basic| {
            let local = basic.local_space();
            let mut constraint =
                Constraint::equality(local).set_coefficient(set_to_constraint_dim(lhs), lhs_pos, 1);
            constraint = constraint.set_coefficient(set_to_constraint_dim(rhs), rhs_pos, -1);
            basic.add_constraint(constraint)
        })
    }

    /// Removes constraints involving selected dimensions.
    pub fn drop_constraints_involving(
        self,
        dim: SetDim,
        range: impl RangeBounds<usize> + Clone,
    ) -> Set<S> {
        self.map_basic(move |basic| {
            basic.drop_constraints_involving(set_to_basic_dim(dim), range.clone())
        })
    }

    /// Removes constraints not involving selected dimensions.
    pub fn drop_constraints_not_involving(
        self,
        dim: SetDim,
        range: impl RangeBounds<usize> + Clone,
    ) -> Set<S> {
        self.map_basic(move |basic| {
            basic.drop_constraints_not_involving(set_to_basic_dim(dim), range.clone())
        })
    }

    /// Appends anonymous parameters.
    pub fn add_params(self, n: usize) -> Set<S> {
        let pos = self.dim(SetDim::Param);
        self.insert_params(pos, n)
    }

    /// Appends anonymous set dimensions and weakens the tuple proof.
    pub fn add_set_dims(self, n: usize) -> Set<S::Weakened> {
        let pos = self.dim(SetDim::Set);
        self.insert_set_dims(pos, n)
    }

    /// Inserts anonymous parameters.
    pub fn insert_params(self, at: usize, n: usize) -> Set<S> {
        Set {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| piece.insert_dims(RelationDim::Parameter, at, n));
                    SetSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::Param,
                        at,
                        n,
                    ))
                },
                validate_set,
            ),
        }
    }

    /// Inserts anonymous set dimensions and weakens the tuple proof.
    pub fn insert_set_dims(self, at: usize, n: usize) -> Set<S::Weakened> {
        Set {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| piece.insert_dims(RelationDim::InputOrSet, at, n));
                    SetSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::Set,
                        at,
                        n,
                    ))
                },
                validate_set,
            ),
        }
    }

    /// Moves parameters and set dimensions.
    pub fn move_dims(
        self,
        dst: (SetDim, usize),
        src: (SetDim, usize),
        n: usize,
    ) -> Set<S::Weakened> {
        Set {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| {
                        piece.move_dims(
                            set_relation_dim(dst.0),
                            dst.1,
                            set_relation_dim(src.0),
                            src.1,
                            n,
                        )
                    });
                    SetSpace::from_valid_space(space.as_space().clone().move_dims(
                        (set_space_dim(dst.0), dst.1),
                        (set_space_dim(src.0), src.1),
                        n,
                    ))
                },
                validate_set,
            ),
        }
    }

    /// Reorders parameters to the named model.
    pub fn align_params(self, model: Space) -> Set<S> {
        Set {
            handle: self.handle.transaction(
                |space, data| {
                    let plan =
                        ReorderingPlan::for_parameter_alignment(space.as_space().clone(), &model);
                    data.map_pieces(|piece| piece.reorder_params(&plan));
                    SetSpace::from_valid_space(plan.into_target())
                },
                validate_set,
            ),
        }
    }

    /// Negates every set coordinate.
    pub fn neg(self) -> Set<S> {
        Set {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| {
                        piece.negate_coordinates(
                            RelationDim::InputOrSet,
                            0..space.as_space().dim(SpaceDim::Set),
                        )
                    });
                    space.clone()
                },
                validate_set,
            ),
        }
    }

    /// Replaces one ordinary dimension identifier.
    pub fn set_dim_id<'a>(self, dim: SetDim, pos: usize, id: impl IntoIdArg<'a>) -> Set<S> {
        let space = SetSpace::from_valid_space(self.space().as_space().clone().set_dim_id(
            set_space_dim(dim),
            pos,
            id,
        ));
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Replaces one ordinary dimension name.
    pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Set<S> {
        let space = SetSpace::from_valid_space(self.space().as_space().clone().set_dim_name(
            set_space_dim(dim),
            pos,
            name,
        ));
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Replaces the complete checked set space without changing coefficients.
    pub fn reset_space<T: TupleSpec>(self, space: SetSpace<T>) -> Set<T> {
        assert!(
            self.ctx().same_context(space.as_space().ctx()),
            "replacement space belongs to a different Context"
        );
        let (_, payload) = self.handle.into_parts();
        Set::from_parts(space, payload)
    }

    /// Forms the Cartesian product of two sets.
    pub fn product<T: TupleSpec>(self, other: Set<T>) -> Set<Pair<S, T>> {
        crate::map::structural::set_product(self, other)
    }

    /// Flattens tuple identity and nested shape.
    pub fn flatten(self) -> Set<Anonymous> {
        let (space, payload) = self.handle.into_parts();
        Set::from_parts(space.flatten_tuple(), payload)
    }

    /// Maps each point to its flattened anonymous tuple.
    pub fn flatten_map(self) -> Map<S, Anonymous> {
        let domain = self.space().clone();
        let range = domain.clone().flatten_tuple();
        set_projection_map(self, MapSpace::from_domain_and_range(domain, range), 0)
    }

    /// Returns the identity relation over this set's ambient space.
    pub fn identity(self) -> Map<S, S> {
        let space = MapSpace::from_set(self.space().clone());
        set_projection_map(self, space, 0)
    }

    /// Constructs the coordinate projection map for the selected range.
    pub fn project_onto(self, range: impl RangeBounds<usize>) -> Map<S, S::Weakened> {
        let range = normalize_range(range, self.dim(SetDim::Set));
        let mut output = self.space().as_space().clone();
        output = output.drop_dims(SpaceDim::Set, range.end..self.dim(SetDim::Set));
        output = output.drop_dims(SpaceDim::Set, 0..range.start);
        let output = SetSpace::from_valid_space(output);
        let target = MapSpace::from_domain_and_range(self.space().clone(), output);
        set_projection_map(self, target, range.start)
    }

    /// Negates tuple nesting order for a wrapped set.
    pub(crate) fn map_basic(self, mut operation: impl FnMut(BasicSet<S>) -> BasicSet<S>) -> Set<S> {
        let (space, payload) = self.handle.into_parts();
        let pieces = payload
            .get()
            .pieces()
            .iter()
            .cloned()
            .map(|payload| operation(BasicSet::from_parts(space.clone(), payload)))
            .map(|basic| basic.handle.into_parts().1)
            .collect();
        Set::new(space, RelationData::from_pieces(pieces, false))
    }

    fn union_with(self, other: Set<S>, disjoint: bool) -> Set<S> {
        let left = self.align_params(other.space().as_space().clone());
        let right = other.align_params(left.space().as_space().clone());
        assert_compatible_set_spaces(left.space(), right.space());
        let (space, mut left_payload) = left.handle.into_parts();
        let (_, right_payload) = right.handle.into_parts();
        let right_data = right_payload.get().clone_for_write();
        let merged = std::mem::replace(left_payload.make_mut(), RelationData::empty())
            .union(right_data, disjoint);
        *left_payload.make_mut() = merged;
        Set::from_parts(space, left_payload)
    }

    fn has_bound(&self, dim: SetDim, pos: usize, sign: Ordering, every: bool) -> bool {
        assert!(pos < self.dim(dim), "set dimension is out of bounds");
        let predicate = |piece: &CowHandle<BasicRelationData>| {
            basic_has_bound(piece.get(), set_relation_dim(dim), pos, sign)
        };
        if every {
            self.handle.payload().pieces().iter().all(predicate)
        } else {
            self.handle.payload().pieces().iter().any(predicate)
        }
    }
}

impl Set<Dyn> {
    /// Parses one complete set.
    pub fn parse(ctx: &Context, text: &str) -> Result<Set<Dyn>, crate::ParseError> {
        <Self as crate::Parse>::parse(ctx, text)
    }

    /// Removes the dynamic tuple identifier.
    pub fn reset_tuple_id(self) -> Set<Dyn> {
        let space = SetSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .reset_tuple_id(SpaceTuple::Set),
        );
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Replaces payload-bearing identifiers by name-only identifiers.
    pub fn reset_user(self) -> Set<Dyn> {
        let space = SetSpace::from_valid_space(self.space().as_space().clone().reset_user());
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Replaces the dynamic tuple identifier.
    pub fn set_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Set<Dyn> {
        let space = SetSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .set_tuple_id(SpaceTuple::Set, id),
        );
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Replaces the dynamic tuple name.
    pub fn set_tuple_name<'a>(self, name: impl IntoName<'a>) -> Set<Dyn> {
        let space = SetSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .set_tuple_name(SpaceTuple::Set, name),
        );
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }
}

impl Set<Anonymous> {
    /// Interprets a zero-tuple set as a parameter domain.
    pub fn from_params(params: Set<Anonymous>) -> Set<Anonymous> {
        assert_eq!(params.dim(SetDim::Set), 0);
        params
    }
}

impl<A: TupleSpec, B: TupleSpec> Set<Pair<A, B>> {
    /// Reverses the two tuple factors.
    pub fn wrapped_reverse(self) -> Set<Pair<B, A>> {
        let (space, mut payload) = self.handle.into_parts();
        let params = space.as_space().dim(SpaceDim::Param);
        let total = space.as_space().dim(SpaceDim::Set);
        let a = space.clone().factor_domain().as_space().dim(SpaceDim::Set);
        let b = total - a;
        let order = (0..params)
            .chain(params + a..params + a + b)
            .chain(params..params + a)
            .collect::<Vec<_>>();
        let target = space.wrapped_reverse();
        payload.make_mut().map_pieces(|piece| {
            piece.permute_ordinary(
                &order,
                CoefficientLayout::set(params, total, piece.layout().division_count()),
            )
        });
        Set::from_parts(target, payload)
    }

    /// Unwraps the set tuple into a map.
    pub fn unwrap(self) -> Map<A, B> {
        let (space, mut payload) = self.handle.into_parts();
        let map_space = space.unwrap();
        let params = map_space.as_space().dim(SpaceDim::Param);
        let input = map_space.as_space().dim(SpaceDim::In);
        let output = map_space.as_space().dim(SpaceDim::Out);
        payload.make_mut().map_pieces(|piece| {
            piece.reclassify(CoefficientLayout::map(
                params,
                input,
                output,
                piece.layout().division_count(),
            ))
        });
        Map::from_parts(map_space, payload)
    }

    /// Constructs the wrapped-domain projection map.
    pub fn wrapped_domain_map(self) -> Map<Pair<A, B>, A> {
        let wrapped = self.space().clone().unwrap();
        let output = wrapped.domain();
        let target = MapSpace::from_domain_and_range(self.space().clone(), output);
        set_projection_map(self, target, 0)
    }
}

impl<S: TupleSpec> From<BasicSet<S>> for Set<S> {
    fn from(value: BasicSet<S>) -> Self {
        let (space, payload) = value.handle.into_parts();
        let data = if payload.get().plain_is_empty() {
            RelationData::empty()
        } else {
            RelationData::from_pieces(vec![payload], true)
        };
        Set::new(space, data)
    }
}

impl<S: TupleSpec> From<Point<S>> for Set<S> {
    fn from(point: Point<S>) -> Self {
        BasicSet::from(point).into()
    }
}

impl<S: TupleSpec> Clone for Set<S> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Clone for FixedBox<D, R> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            values: self.values.clone(),
        }
    }
}

impl<S: TupleSpec> Clone for StrideInfo<S> {
    fn clone(&self) -> Self {
        Self {
            values: self.values.clone(),
        }
    }
}

fn set_projection_map<S: TupleSpec, R: TupleSpec>(
    source: Set<S>,
    target: MapSpace<S, R>,
    input_start: usize,
) -> Map<S, R> {
    let (_, mut payload) = source.handle.into_parts();
    let output = target.as_space().dim(SpaceDim::Out);
    let input = target.as_space().dim(SpaceDim::In);
    assert!(
        input_start + output <= input,
        "set projection range exceeds the source tuple"
    );
    payload.make_mut().map_pieces(|piece| {
        piece.insert_dims(RelationDim::Output, 0, output);
        for pos in 0..output {
            let mut row = vec![Integer::zero(); piece.layout().constraint_cols()];
            row[relation_column(piece.layout(), RelationDim::InputOrSet, input_start + pos)]
                .assign_i64(1);
            row[relation_column(piece.layout(), RelationDim::Output, pos)].assign_i64(-1);
            piece.add_equality(&row);
        }
    });
    Map::from_parts(target, payload)
}

enum ScalarConstraint {
    Equal,
    Lower,
    Upper,
}

fn validate_basic_set<S: TupleSpec>(space: &SetSpace<S>, data: &BasicRelationData) {
    assert_eq!(
        data.layout().parameter_count(),
        space.as_space().dim(SpaceDim::Param)
    );
    assert_eq!(
        data.layout().input_or_set_count(),
        space.as_space().dim(SpaceDim::Set)
    );
    assert_eq!(data.layout().output_count(), 0);
}

fn validate_set<S: TupleSpec>(space: &SetSpace<S>, data: &RelationData) {
    for piece in data.pieces() {
        validate_basic_set(space, piece.get());
    }
}

pub(crate) fn set_layout<S: TupleSpec>(space: &SetSpace<S>, divisions: usize) -> CoefficientLayout {
    CoefficientLayout::set(
        space.as_space().dim(SpaceDim::Param),
        space.as_space().dim(SpaceDim::Set),
        divisions,
    )
}

fn infer_set_divs<S: TupleSpec>(
    space: &SetSpace<S>,
    matrix: &IntMat,
    order: SetMatrixOrder,
) -> usize {
    let fixed = 1 + space.as_space().dim(SpaceDim::Param) + space.as_space().dim(SpaceDim::Set);
    let _ = order;
    matrix
        .cols()
        .checked_sub(fixed)
        .expect("constraint matrix is too narrow for its set space")
}

fn basic_set_relation_dim(dim: BasicSetDim) -> RelationDim {
    match dim {
        BasicSetDim::Param => RelationDim::Parameter,
        BasicSetDim::Set => RelationDim::InputOrSet,
        BasicSetDim::Div => RelationDim::Division,
    }
}

fn set_relation_dim(dim: SetDim) -> RelationDim {
    match dim {
        SetDim::Param => RelationDim::Parameter,
        SetDim::Set => RelationDim::InputOrSet,
    }
}

fn basic_set_space_dim(dim: BasicSetDim) -> SpaceDim {
    match dim {
        BasicSetDim::Param => SpaceDim::Param,
        BasicSetDim::Set => SpaceDim::Set,
        BasicSetDim::Div => panic!("local divisions are not ordinary space dimensions"),
    }
}

fn set_space_dim(dim: SetDim) -> SpaceDim {
    match dim {
        SetDim::Param => SpaceDim::Param,
        SetDim::Set => SpaceDim::Set,
    }
}

fn set_to_basic_dim(dim: SetDim) -> BasicSetDim {
    match dim {
        SetDim::Param => BasicSetDim::Param,
        SetDim::Set => BasicSetDim::Set,
    }
}

fn set_to_constraint_dim(dim: SetDim) -> crate::ConstraintDim {
    match dim {
        SetDim::Param => crate::ConstraintDim::Param,
        SetDim::Set => crate::ConstraintDim::In,
    }
}

fn relation_column(layout: CoefficientLayout, dim: RelationDim, pos: usize) -> usize {
    let range = match dim {
        RelationDim::Parameter => layout.parameters(),
        RelationDim::InputOrSet => layout.input_or_set(),
        RelationDim::Output => layout.output(),
        RelationDim::Division => layout.divisions(),
    };
    assert!(
        pos < range.len(),
        "relation dimension position is out of bounds"
    );
    range.start + pos
}

fn plain_fixed_value(
    context: &Context,
    data: &BasicRelationData,
    dim: RelationDim,
    pos: usize,
) -> Option<Val> {
    let column = relation_column(data.layout(), dim, pos);
    let dimension = column - 1;
    let total = data.equalities().cols() - 1;
    let mut last = total as isize - 1;
    for row in data.equalities().data().chunks(data.equalities().cols()) {
        if last + 1 <= dimension as isize {
            break;
        }
        while last + 1 > dimension as isize && row[1 + last as usize].is_zero() {
            last -= 1;
        }
        if last != dimension as isize {
            continue;
        }
        if row[1..1 + dimension].iter().any(|value| !value.is_zero())
            || row[2 + dimension..1 + total]
                .iter()
                .any(|value| !value.is_zero())
            || !row[column].is_one()
        {
            return None;
        }
        let mut value = row[0].clone();
        value.neg_assign();
        return Some(crate::low_level::vec::integer_to_val(context, &value));
    }
    None
}

fn basic_plain_is_disjoint(
    context: &Context,
    left: &BasicRelationData,
    right: &BasicRelationData,
) -> bool {
    if left.layout().division_count() != 0 || right.layout().division_count() != 0 {
        return false;
    }
    for dim in [RelationDim::Parameter, RelationDim::InputOrSet] {
        let count = match dim {
            RelationDim::Parameter => left.layout().parameter_count(),
            RelationDim::InputOrSet => left.layout().input_or_set_count(),
            RelationDim::Output | RelationDim::Division => unreachable!(),
        };
        for pos in 0..count {
            let Some(left_value) = plain_fixed_value(context, left, dim, pos) else {
                continue;
            };
            let Some(right_value) = plain_fixed_value(context, right, dim, pos) else {
                continue;
            };
            if left_value != right_value {
                return true;
            }
        }
    }
    false
}

fn basic_residue_class(
    context: &Context,
    data: &BasicRelationData,
    pos: usize,
) -> (Integer, Integer) {
    if let Some(value) = plain_fixed_value(context, data, RelationDim::InputOrSet, pos) {
        if value.is_integer() {
            return (
                Integer::zero(),
                crate::low_level::vec::integer_from_val(context, value),
            );
        }
    }

    let column = relation_column(data.layout(), RelationDim::InputOrSet, pos);
    for row in data.equalities().data().chunks(data.equalities().cols()) {
        let mut selected = row[column].clone();
        if selected.sign() == Ordering::Less {
            selected.neg_assign();
        }
        if !selected.is_one() {
            continue;
        }
        let mut modulus = Integer::zero();
        for (index, coefficient) in row[1..].iter().enumerate() {
            if index + 1 != column {
                modulus.gcd_assign(coefficient);
            }
        }
        if modulus.is_zero() || modulus.is_one() {
            continue;
        }
        let mut residue = row[0].clone();
        residue.neg_assign();
        if row[column].sign() == Ordering::Less {
            residue.neg_assign();
        }
        residue = Integer::div_rem_floor(&residue, &modulus).1;
        return (modulus, residue);
    }

    (Integer::one(), Integer::zero())
}

fn basic_has_bound(data: &BasicRelationData, dim: RelationDim, pos: usize, sign: Ordering) -> bool {
    let column = relation_column(data.layout(), dim, pos);
    if data
        .divisions()
        .data()
        .chunks(data.divisions().cols())
        .any(|row| !row[0].is_zero() && !row[column + 1].is_zero())
    {
        return true;
    }
    if data
        .equalities()
        .data()
        .chunks(data.equalities().cols())
        .any(|row| !row[column].is_zero())
    {
        return true;
    }
    data.inequalities()
        .data()
        .chunks(data.inequalities().cols())
        .any(|row| row[column].sign() == sign)
}

fn direct_dimension_sign(
    context: &Context,
    data: &BasicRelationData,
    dim: BasicSetDim,
    pos: usize,
) -> Ordering {
    if data.plain_is_empty() {
        return Ordering::Greater;
    }
    let column = relation_column(data.layout(), basic_set_relation_dim(dim), pos);
    let is_univariate = |row: &[Integer]| {
        row[1..]
            .iter()
            .enumerate()
            .all(|(index, coefficient)| index + 1 == column || coefficient.is_zero())
    };
    for row in data
        .equalities()
        .data()
        .chunks(data.equalities().cols())
        .filter(|row| !row[column].is_zero() && is_univariate(row))
    {
        let value = -crate::low_level::vec::integer_to_val(context, &row[0])
            / crate::low_level::vec::integer_to_val(context, &row[column]);
        return if value.is_non_negative() {
            Ordering::Greater
        } else {
            Ordering::Less
        };
    }

    let mut non_negative = false;
    let mut non_positive = false;
    for row in data
        .inequalities()
        .data()
        .chunks(data.inequalities().cols())
        .filter(|row| !row[column].is_zero() && is_univariate(row))
    {
        let coefficient = crate::low_level::vec::integer_to_val(context, &row[column]);
        let bound = -crate::low_level::vec::integer_to_val(context, &row[0]) / coefficient;
        if row[column].sign() == Ordering::Greater {
            non_negative |= bound.ceil().is_non_negative();
        } else {
            non_positive |= bound.floor().is_non_positive();
        }
    }
    if non_negative {
        Ordering::Greater
    } else if non_positive {
        Ordering::Less
    } else {
        Ordering::Equal
    }
}

fn assert_compatible_set_spaces<S: TupleSpec>(left: &SetSpace<S>, right: &SetSpace<S>) {
    assert!(
        left.as_space().ctx().same_context(right.as_space().ctx()),
        "sets belong to different Contexts"
    );
    assert!(left == right, "sets have incompatible spaces");
}

fn normalize_range(range: impl RangeBounds<usize>, len: usize) -> Range<usize> {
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
    assert!(
        start <= end && end <= len,
        "dimension range is out of bounds"
    );
    start..end
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use super::*;
    use crate::low_level::SetMatrixOrder;
    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    assert_not_impl_any!(BasicSet<Dyn>: Send, Sync, PartialEq);
    assert_not_impl_any!(Set<Dyn>: Send, Sync, PartialEq);
    assert_not_impl_any!(FixedBox<Dyn, Dyn>: Send, Sync, PartialEq);
    assert_not_impl_any!(StrideInfo<Dyn>: Send, Sync, PartialEq);

    #[test]
    fn defining_rows_matrix_cycles_and_cow_follow_the_frozen_structure() {
        let context = Context::new();
        let basic =
            BasicSet::parse(&context, "[n] -> { S[i, j] : 0 <= 2i <= 1 and j = n }").unwrap();
        assert!(basic.defining_equality(BasicSetDim::Set, 1).is_some());
        let (lower, upper) = basic
            .defining_inequalities(BasicSetDim::Set, 0)
            .expect("opposing non-unit rows define an integer coordinate");
        assert_eq!(
            lower.coefficient(crate::ConstraintDim::In, 0),
            Val::from_i64(&context, 2)
        );
        assert_eq!(
            upper.coefficient(crate::ConstraintDim::In, 0),
            Val::from_i64(&context, -2)
        );
        let unit_bounds = BasicSet::parse(&context, "{ [i] : 0 <= i <= 4 }").unwrap();
        assert!(
            unit_bounds
                .defining_inequalities(BasicSetDim::Set, 0)
                .is_none()
        );

        let allocations = measure(|| {
            let _ = black_box(basic.clone());
        });
        assert_eq!(allocations.count_total, 0);
        let order = SetMatrixOrder::new(2, 0, 3, 1);
        let equalities = basic.equalities_matrix(order);
        let inequalities = basic.inequalities_matrix(order);
        let rebuilt = BasicSet::from_constraint_matrices(
            basic.space().clone(),
            equalities,
            inequalities,
            order,
        );
        assert!(basic.plain_is_equal(&rebuilt));

        let shared = basic.clone();
        assert!(basic.handle.same_payload_allocation(&shared.handle));
        let changed = shared.fix(BasicSetDim::Set, 0, 7);
        assert!(!basic.handle.same_payload_allocation(&changed.handle));
        assert_eq!(basic.constraints().len(), 3);
        assert_eq!(changed.constraints().len(), 4);
    }

    #[test]
    fn boxes_bounds_signs_residues_disjointness_and_parameter_alignment_are_exact() {
        let context = Context::new();
        let boxed = Set::parse(&context, "{ S[i, j] : 0 <= i <= 4 and 1 <= j <= 3 }").unwrap();
        assert!(boxed.is_box());
        assert!(boxed.dim_is_bounded(SetDim::Set, 0));
        assert!(boxed.dim_has_lower_bound(SetDim::Set, 1));
        assert!(boxed.dim_has_upper_bound(SetDim::Set, 1));
        let coupled =
            Set::parse(&context, "{ S[i, j] : 0 <= i and 0 <= j and i + j <= 4 }").unwrap();
        assert!(!coupled.is_box());

        let signs = BasicSet::parse(
            &context,
            "{ [negative, zero, positive] : negative <= -1 and zero = 0 and positive >= 0 }",
        )
        .unwrap()
        .dim_signs(BasicSetDim::Set, ..);
        assert_eq!(
            signs,
            vec![Ordering::Less, Ordering::Greater, Ordering::Greater]
        );

        let residues = Set::parse(&context, "{ [i] : i mod 3 = 1; [i] : i mod 6 = 4 }").unwrap();
        assert_eq!(
            residues.dim_residue_class(0),
            (Val::from_i64(&context, 3), Val::one(&context))
        );

        let zero = Set::parse(&context, "{ [i] : i = 0 }").unwrap();
        let one = Set::parse(&context, "{ [i] : i = 1 }").unwrap();
        assert!(zero.plain_is_disjoint(&one));
        assert!(!zero.plain_is_disjoint(&zero));

        let left = Set::parse(&context, "[n] -> { A[i] : i = n }").unwrap();
        let right = Set::parse(&context, "[m] -> { A[i] : i = m }").unwrap();
        let allocations = measure(|| {
            let _ = black_box(left.clone());
        });
        assert_eq!(allocations.count_total, 0);
        let union = left.union(right);
        assert_eq!(union.dim(SetDim::Param), 2);
        assert_eq!(union.dim_name(SetDim::Param, 0), Some("m"));
        assert_eq!(union.dim_name(SetDim::Param, 1), Some("n"));
        assert_eq!(union.to_string().matches("A[").count(), 2);
    }

    #[test]
    fn plain_fixed_and_basic_conversion_follow_c_syntactic_rules() {
        let context = Context::new();
        let non_integral =
            BasicSet::parse(&context, "{ [i] : 2i = 1 }").expect("valid basic set syntax");
        assert!(
            non_integral
                .plain_fixed_value(BasicSetDim::Set, 0)
                .is_none()
        );

        let empty_basic = BasicSet::empty(non_integral.space().clone());
        let empty: Set = empty_basic.into();
        assert!(empty.handle.payload().pieces().is_empty());
        assert!(empty.plain_is_empty());
        assert!(empty.dim_has_lower_bound(SetDim::Set, 0));
        assert!(empty.dim_has_upper_bound(SetDim::Set, 0));
        assert!(empty.dim_is_bounded(SetDim::Set, 0));
    }
}
