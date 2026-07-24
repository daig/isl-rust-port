//! Final basic-map and map representations.

use std::cmp::Ordering;
use std::ops::{Bound, Range, RangeBounds};

use crate::aff::Aff;
use crate::low_level::{Constraint, IntMat, MapMatrixOrder};
use crate::private::coeff::{CoefficientLayout, DenseMatrix};
use crate::private::int::Integer;
use crate::private::relation::{BasicRelationData, RelationData, RelationDim};
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::private::typed_handle::TypedMapHandle;
use crate::space::reorder::ReorderingPlan;
use crate::{
    Anonymous, BasicMapDim, BasicSet, Context, Dyn, Id, IntoName, IntoVal, LocalSpace, MapDim,
    MapSpace, Pair, Set, SetSpace, Space, SpaceDim, SpaceTuple, TupleSpec, Val,
};

/// One conjunction of affine constraints over a typed map space.
#[must_use]
pub struct BasicMap<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    pub(crate) handle: TypedMapHandle<D, R, BasicRelationData>,
}

/// A finite union of basic maps over one typed map space.
#[must_use]
pub struct Map<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    pub(crate) handle: TypedMapHandle<D, R, RelationData>,
}

impl<D: TupleSpec, R: TupleSpec> BasicMap<D, R> {
    /// Constructs an empty basic map in `space`.
    pub fn empty(space: MapSpace<D, R>) -> BasicMap<D, R> {
        let layout = map_layout(&space, 0);
        Self::new(space, BasicRelationData::empty(layout))
    }

    /// Constructs an unconstrained basic map in `space`.
    pub fn universe(space: MapSpace<D, R>) -> BasicMap<D, R> {
        let layout = map_layout(&space, 0);
        Self::new(space, BasicRelationData::universe(layout))
    }

    /// Constructs a nonnegative orthant over both map endpoints.
    pub fn nat_universe(space: MapSpace<D, R>) -> BasicMap<D, R> {
        let mut result = Self::universe(space);
        for pos in 0..result.dim(BasicMapDim::Param) {
            result = result.lower_bound(BasicMapDim::Param, pos, 0);
        }
        for pos in 0..result.dim(BasicMapDim::In) {
            result = result.lower_bound(BasicMapDim::In, pos, 0);
        }
        for pos in 0..result.dim(BasicMapDim::Out) {
            result = result.lower_bound(BasicMapDim::Out, pos, 0);
        }
        result
    }

    /// Constructs strict lexicographic less-than at coordinate `pos`.
    pub fn less_at(space: MapSpace<D, R>, pos: usize) -> BasicMap<D, R> {
        assert!(
            pos < space.as_space().dim(SpaceDim::In) && pos < space.as_space().dim(SpaceDim::Out),
            "lexicographic position is out of bounds"
        );
        let result = Self::equal_prefix(space, pos);
        let constraint = Constraint::inequality(result.local_space())
            .set_constant(-1)
            .set_coefficient(crate::ConstraintDim::In, pos, -1)
            .set_coefficient(crate::ConstraintDim::Out, pos, 1);
        result.add_constraint(constraint)
    }

    /// Constructs strict lexicographic greater-than at coordinate `pos`.
    pub fn more_at(space: MapSpace<D, R>, pos: usize) -> BasicMap<D, R> {
        assert!(
            pos < space.as_space().dim(SpaceDim::In) && pos < space.as_space().dim(SpaceDim::Out),
            "lexicographic position is out of bounds"
        );
        let result = Self::equal_prefix(space, pos);
        let constraint = Constraint::inequality(result.local_space())
            .set_constant(-1)
            .set_coefficient(crate::ConstraintDim::In, pos, 1)
            .set_coefficient(crate::ConstraintDim::Out, pos, -1);
        result.add_constraint(constraint)
    }

    /// Reconstructs a basic map from exact constraint matrices.
    pub fn from_constraint_matrices(
        space: MapSpace<D, R>,
        equalities: IntMat,
        inequalities: IntMat,
        order: MapMatrixOrder,
    ) -> BasicMap<D, R> {
        let fixed = 1
            + space.as_space().dim(SpaceDim::Param)
            + space.as_space().dim(SpaceDim::In)
            + space.as_space().dim(SpaceDim::Out);
        let divisions = equalities
            .cols()
            .checked_sub(fixed)
            .expect("constraint matrix is too narrow for its map space");
        let layout = map_layout(&space, divisions);
        let context = space.as_space().ctx().clone();
        Self::new(
            space,
            BasicRelationData::from_map_matrices(&context, layout, equalities, inequalities, order),
        )
    }

    /// Constructs equality between the first `n` input and output coordinates.
    pub fn equal_prefix(space: MapSpace<D, R>, n: usize) -> BasicMap<D, R> {
        assert!(
            n <= space.as_space().dim(SpaceDim::In) && n <= space.as_space().dim(SpaceDim::Out),
            "equal prefix exceeds map endpoint arity"
        );
        let mut result = Self::universe(space);
        for pos in 0..n {
            let constraint = Constraint::equality(result.local_space())
                .set_coefficient(crate::ConstraintDim::In, pos, 1)
                .set_coefficient(crate::ConstraintDim::Out, pos, -1);
            result = result.add_constraint(constraint);
        }
        result
    }

    /// Constructs the identity map, requiring equal endpoint tuples.
    pub fn identity(space: MapSpace<D, R>) -> BasicMap<D, R> {
        assert!(
            space.as_space().tuple_is_equal(
                crate::SpaceTuple::In,
                space.as_space(),
                crate::SpaceTuple::Out,
            ),
            "identity requires equal domain and range tuples"
        );
        let n = space.as_space().dim(SpaceDim::In);
        Self::equal_prefix(space, n)
    }

    pub(crate) fn new(space: MapSpace<D, R>, data: BasicRelationData) -> BasicMap<D, R> {
        BasicMap {
            handle: TypedMapHandle::new_checked(space, data, validate_basic_map),
        }
    }

    pub(crate) fn from_parts(
        space: MapSpace<D, R>,
        payload: CowHandle<BasicRelationData>,
    ) -> BasicMap<D, R> {
        BasicMap {
            handle: TypedMapHandle::from_parts(space, payload, validate_basic_map),
        }
    }

    pub(crate) fn payload(&self) -> &BasicRelationData {
        self.handle.payload()
    }

    /// Returns the retaining context.
    pub fn ctx(&self) -> &Context {
        self.space().as_space().ctx()
    }

    /// Writes the C `isl_basic_map_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!(
            "{}",
            crate::set::structural::format_basic_relation_dump(
                self.space().as_space(),
                self.payload(),
            )
        );
    }

    /// Returns the stable typed map space.
    pub fn space(&self) -> &MapSpace<D, R> {
        self.handle.space()
    }

    /// Returns the complete local space.
    pub fn local_space(&self) -> crate::LocalSpace {
        self.payload().local_space(self.space().as_space().clone())
    }

    /// Returns the selected dimension count.
    pub fn dim(&self, dim: BasicMapDim) -> usize {
        match dim {
            BasicMapDim::Param => self.payload().layout().parameter_count(),
            BasicMapDim::In => self.payload().layout().input_or_set_count(),
            BasicMapDim::Out => self.payload().layout().output_count(),
            BasicMapDim::Div => self.payload().layout().division_count(),
        }
    }

    /// Returns the total parameter, endpoint, and local-division count.
    pub fn total_dim(&self) -> usize {
        self.dim(BasicMapDim::Param)
            + self.dim(BasicMapDim::In)
            + self.dim(BasicMapDim::Out)
            + self.dim(BasicMapDim::Div)
    }

    /// Returns whether this basic map is in rational mode.
    pub fn is_rational(&self) -> bool {
        self.payload().is_rational()
    }

    /// Returns one ordinary dimension name.
    pub fn dim_name(&self, dim: BasicMapDim, pos: usize) -> Option<&str> {
        if dim == BasicMapDim::Div {
            assert!(
                pos < self.dim(dim),
                "local division position is out of bounds"
            );
            None
        } else {
            self.space()
                .as_space()
                .dim_name(basic_map_space_dim(dim), pos)
        }
    }

    /// Finds the first ordinary dimension named `name`.
    pub fn find_dim_by_name(&self, dim: BasicMapDim, name: &str) -> Option<usize> {
        if dim == BasicMapDim::Div {
            None
        } else {
            self.space()
                .as_space()
                .find_dim_by_name(basic_map_space_dim(dim), name)
        }
    }

    /// Returns whether an ordinary dimension has an identifier.
    pub fn has_dim_id(&self, dim: BasicMapDim, pos: usize) -> bool {
        assert!(
            dim != BasicMapDim::Div,
            "local divisions have no identifiers"
        );
        self.space()
            .as_space()
            .has_dim_id(basic_map_space_dim(dim), pos)
    }

    /// Returns one endpoint tuple name.
    pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.space().as_space().tuple_name(tuple)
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
    pub fn add_constraint(self, constraint: Constraint) -> BasicMap<D, R> {
        assert!(
            self.local_space().is_equal(&constraint.local_space()),
            "constraint local space does not match the basic map"
        );
        BasicMap {
            handle: self.handle.transaction(
                |space, data| {
                    if constraint.is_equality() {
                        data.add_equality(constraint.row());
                    } else {
                        data.add_inequality(constraint.row());
                    }
                    space.clone()
                },
                validate_basic_map,
            ),
        }
    }

    /// Returns a defining equality whose later coefficients are zero.
    pub fn defining_equality(&self, dim: BasicMapDim, pos: usize) -> Option<Constraint> {
        let column = relation_column(self.payload().layout(), basic_map_relation_dim(dim), pos);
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

    /// Exports equality rows in the requested coefficient-block order.
    pub fn equalities_matrix(&self, order: MapMatrixOrder) -> IntMat {
        self.payload().export_map_matrix(self.ctx(), true, order)
    }

    /// Exports inequality rows in the requested coefficient-block order.
    pub fn inequalities_matrix(&self, order: MapMatrixOrder) -> IntMat {
        self.payload().export_map_matrix(self.ctx(), false, order)
    }

    /// Returns whether selected dimensions occur in rows or active divisions.
    pub fn involves_dims(&self, dim: BasicMapDim, range: impl RangeBounds<usize>) -> bool {
        let range = normalize_range(range, self.dim(dim));
        self.payload()
            .involves_dims(basic_map_relation_dim(dim), range)
    }

    /// Returns whether structural evidence proves emptiness.
    pub fn plain_is_empty(&self) -> bool {
        self.payload().plain_is_empty()
    }

    /// Returns whether this is a structurally unconstrained universe.
    pub fn plain_is_universe(&self) -> bool {
        self.payload().plain_is_universe()
    }

    /// Returns a structurally evident fixed value.
    pub fn plain_fixed_value(&self, dim: BasicMapDim, pos: usize) -> Option<Val> {
        plain_fixed_value(self.ctx(), self.payload(), basic_map_relation_dim(dim), pos)
    }

    /// Fixes one dimension to an integer.
    pub fn fix(self, dim: BasicMapDim, pos: usize, value: impl IntoVal) -> BasicMap<D, R> {
        self.add_scalar_constraint(dim, pos, value, ScalarConstraint::Equal)
    }

    /// Adds an inclusive integer lower bound.
    pub fn lower_bound(self, dim: BasicMapDim, pos: usize, value: impl IntoVal) -> BasicMap<D, R> {
        self.add_scalar_constraint(dim, pos, value, ScalarConstraint::Lower)
    }

    /// Adds an inclusive integer upper bound.
    pub fn upper_bound(self, dim: BasicMapDim, pos: usize, value: impl IntoVal) -> BasicMap<D, R> {
        self.add_scalar_constraint(dim, pos, value, ScalarConstraint::Upper)
    }

    /// Equates two selected dimensions.
    pub fn equate(
        self,
        lhs: BasicMapDim,
        lhs_pos: usize,
        rhs: BasicMapDim,
        rhs_pos: usize,
    ) -> BasicMap<D, R> {
        let constraint = Constraint::equality(self.local_space())
            .set_coefficient(basic_to_constraint_dim(lhs), lhs_pos, 1)
            .set_coefficient(basic_to_constraint_dim(rhs), rhs_pos, -1);
        self.add_constraint(constraint)
    }

    /// Adds `lhs - rhs >= 0`.
    pub fn order_ge(self, lhs: (BasicMapDim, usize), rhs: (BasicMapDim, usize)) -> BasicMap<D, R> {
        let constraint = Constraint::inequality(self.local_space())
            .set_coefficient(basic_to_constraint_dim(lhs.0), lhs.1, 1)
            .set_coefficient(basic_to_constraint_dim(rhs.0), rhs.1, -1);
        self.add_constraint(constraint)
    }

    /// Adds `lhs - rhs - 1 >= 0`.
    pub fn order_gt(self, lhs: (BasicMapDim, usize), rhs: (BasicMapDim, usize)) -> BasicMap<D, R> {
        let constraint = Constraint::inequality(self.local_space())
            .set_constant(-1)
            .set_coefficient(basic_to_constraint_dim(lhs.0), lhs.1, 1)
            .set_coefficient(basic_to_constraint_dim(rhs.0), rhs.1, -1);
        self.add_constraint(constraint)
    }

    /// Removes constraints involving selected dimensions.
    pub fn drop_constraints_involving(
        self,
        dim: BasicMapDim,
        range: impl RangeBounds<usize>,
    ) -> BasicMap<D, R> {
        self.filter_constraints(dim, range, true)
    }

    /// Removes constraints not involving selected dimensions.
    pub fn drop_constraints_not_involving(
        self,
        dim: BasicMapDim,
        range: impl RangeBounds<usize>,
    ) -> BasicMap<D, R> {
        self.filter_constraints(dim, range, false)
    }

    /// Appends anonymous parameters.
    pub fn add_params(self, n: usize) -> BasicMap<D, R> {
        let pos = self.dim(BasicMapDim::Param);
        self.insert_params(pos, n)
    }

    /// Appends anonymous domain dimensions.
    pub fn add_domain_dims(self, n: usize) -> BasicMap<D::Weakened, R> {
        let pos = self.dim(BasicMapDim::In);
        self.insert_domain_dims(pos, n)
    }

    /// Appends anonymous range dimensions.
    pub fn add_range_dims(self, n: usize) -> BasicMap<D, R::Weakened> {
        let pos = self.dim(BasicMapDim::Out);
        self.insert_range_dims(pos, n)
    }

    /// Inserts anonymous parameters.
    pub fn insert_params(self, at: usize, n: usize) -> BasicMap<D, R> {
        BasicMap {
            handle: self.handle.transaction(
                |space, data| {
                    data.insert_dims(RelationDim::Parameter, at, n);
                    MapSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::Param,
                        at,
                        n,
                    ))
                },
                validate_basic_map,
            ),
        }
    }

    /// Inserts anonymous domain dimensions and weakens the domain proof.
    pub fn insert_domain_dims(self, at: usize, n: usize) -> BasicMap<D::Weakened, R> {
        BasicMap {
            handle: self.handle.transaction(
                |space, data| {
                    data.insert_dims(RelationDim::InputOrSet, at, n);
                    MapSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::In,
                        at,
                        n,
                    ))
                },
                validate_basic_map,
            ),
        }
    }

    /// Inserts anonymous range dimensions and weakens the range proof.
    pub fn insert_range_dims(self, at: usize, n: usize) -> BasicMap<D, R::Weakened> {
        BasicMap {
            handle: self.handle.transaction(
                |space, data| {
                    data.insert_dims(RelationDim::Output, at, n);
                    MapSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::Out,
                        at,
                        n,
                    ))
                },
                validate_basic_map,
            ),
        }
    }

    /// Moves dimensions between ordinary coefficient blocks.
    pub fn move_dims(
        self,
        dst: (MapDim, usize),
        src: (MapDim, usize),
        n: usize,
    ) -> BasicMap<D::Weakened, R::Weakened> {
        BasicMap {
            handle: self.handle.transaction(
                |space, data| {
                    data.move_dims(
                        map_relation_dim(dst.0),
                        dst.1,
                        map_relation_dim(src.0),
                        src.1,
                        n,
                    );
                    MapSpace::from_valid_space(space.as_space().clone().move_dims(
                        (map_space_dim(dst.0), dst.1),
                        (map_space_dim(src.0), src.1),
                        n,
                    ))
                },
                validate_basic_map,
            ),
        }
    }

    /// Reorders parameters to the named model.
    pub fn align_params(self, model: Space) -> BasicMap<D, R> {
        BasicMap {
            handle: self.handle.transaction(
                |space, data| {
                    let plan =
                        ReorderingPlan::for_parameter_alignment(space.as_space().clone(), &model);
                    data.reorder_params(&plan);
                    MapSpace::from_valid_space(plan.into_target())
                },
                validate_basic_map,
            ),
        }
    }

    /// Negates every range coordinate.
    pub fn neg(self) -> BasicMap<D, R> {
        BasicMap {
            handle: self.handle.transaction(
                |space, data| {
                    data.negate_coordinates(
                        RelationDim::Output,
                        0..space.as_space().dim(SpaceDim::Out),
                    );
                    space.clone()
                },
                validate_basic_map,
            ),
        }
    }

    /// Replaces one ordinary dimension name.
    pub fn set_dim_name<'a>(
        self,
        dim: BasicMapDim,
        pos: usize,
        name: impl IntoName<'a>,
    ) -> BasicMap<D, R> {
        assert!(dim != BasicMapDim::Div, "local divisions cannot be named");
        let space = MapSpace::from_valid_space(self.space().as_space().clone().set_dim_name(
            basic_map_space_dim(dim),
            pos,
            name,
        ));
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Reverses domain and range.
    pub fn reverse(self) -> BasicMap<R, D> {
        let (space, mut payload) = self.handle.into_parts();
        let params = space.as_space().dim(SpaceDim::Param);
        let input = space.as_space().dim(SpaceDim::In);
        let output = space.as_space().dim(SpaceDim::Out);
        let order = (0..params)
            .chain(params + input..params + input + output)
            .chain(params..params + input)
            .collect::<Vec<_>>();
        let divisions = payload.get().layout().division_count();
        payload.make_mut().permute_ordinary(
            &order,
            CoefficientLayout::map(params, output, input, divisions),
        );
        BasicMap::from_parts(space.reverse(), payload)
    }

    /// Extracts the existentially projected domain.
    pub fn domain(self) -> BasicSet<D> {
        let (space, mut payload) = self.handle.into_parts();
        project_basic_to_domain(space.as_space(), payload.make_mut());
        BasicSet::from_parts(space.domain(), payload)
    }

    /// Extracts the existentially projected range.
    pub fn range(self) -> BasicSet<R> {
        let (space, mut payload) = self.handle.into_parts();
        project_basic_to_range(space.as_space(), payload.make_mut());
        BasicSet::from_parts(space.range(), payload)
    }

    /// Wraps the relation as a set.
    pub fn wrap(self) -> BasicSet<Pair<D, R>> {
        let (space, mut payload) = self.handle.into_parts();
        let params = space.as_space().dim(SpaceDim::Param);
        let total = space.as_space().dim(SpaceDim::In) + space.as_space().dim(SpaceDim::Out);
        let divisions = payload.get().layout().division_count();
        payload
            .make_mut()
            .reclassify(CoefficientLayout::set(params, total, divisions));
        BasicSet::from_parts(space.wrap(), payload)
    }

    /// Flattens both endpoint tuple identities and nesting.
    pub fn flatten(self) -> BasicMap<Anonymous, Anonymous> {
        self.flatten_domain().flatten_range()
    }

    /// Flattens the domain tuple.
    pub fn flatten_domain(self) -> BasicMap<Anonymous, R> {
        let (space, payload) = self.handle.into_parts();
        BasicMap::from_parts(
            MapSpace::from_valid_space(space.flatten_domain().into_space()),
            payload,
        )
    }

    /// Flattens the range tuple.
    pub fn flatten_range(self) -> BasicMap<D, Anonymous> {
        let (space, payload) = self.handle.into_parts();
        BasicMap::from_parts(
            MapSpace::from_valid_space(space.flatten_range().into_space()),
            payload,
        )
    }

    /// Forms the union of two basic maps.
    pub fn union(self, other: BasicMap<D, R>) -> Map<D, R> {
        assert!(
            self.ctx().same_context(other.ctx()) && self.space() == other.space(),
            "basic map union operands have incompatible spaces"
        );
        let (space, left) = self.handle.into_parts();
        let (_, right) = other.handle.into_parts();
        let pieces = [left, right]
            .into_iter()
            .filter(|piece| !piece.get().plain_is_empty())
            .collect();
        Map::new(space, RelationData::from_pieces(pieces, false))
    }

    /// Returns whether the domain is wrapped and can be curried.
    pub fn can_curry(&self) -> bool {
        self.space().as_space().domain_is_wrapping()
    }

    /// Returns whether the range is wrapped and can be uncurried.
    pub fn can_uncurry(&self) -> bool {
        self.space().as_space().range_is_wrapping()
    }

    /// Returns whether both endpoints are wrapped and can be zipped.
    pub fn can_zip(&self) -> bool {
        self.can_curry() && self.can_uncurry()
    }

    fn add_scalar_constraint(
        self,
        dim: BasicMapDim,
        pos: usize,
        value: impl IntoVal,
        kind: ScalarConstraint,
    ) -> BasicMap<D, R> {
        let value = value.into_val(self.ctx());
        let value = crate::low_level::vec::integer_from_val(self.ctx(), value);
        let column = relation_column(self.payload().layout(), basic_map_relation_dim(dim), pos);
        let mut row = vec![Integer::zero(); self.payload().layout().constraint_cols()];
        match kind {
            ScalarConstraint::Equal | ScalarConstraint::Lower => {
                row[0].set_neg(&value);
                row[column].assign_i64(1);
            }
            ScalarConstraint::Upper => {
                row[0].assign(&value);
                row[column].assign_i64(-1);
            }
        }
        let local = self.local_space();
        self.add_constraint(Constraint::from_row(
            if matches!(kind, ScalarConstraint::Equal) {
                crate::low_level::constraint::ConstraintKind::Equality
            } else {
                crate::low_level::constraint::ConstraintKind::Inequality
            },
            local,
            &row,
        ))
    }

    fn filter_constraints(
        self,
        dim: BasicMapDim,
        range: impl RangeBounds<usize>,
        involving: bool,
    ) -> BasicMap<D, R> {
        let range = normalize_range(range, self.dim(dim));
        BasicMap {
            handle: self.handle.transaction(
                |space, data| {
                    data.drop_constraints(basic_map_relation_dim(dim), range, involving);
                    space.clone()
                },
                validate_basic_map,
            ),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Clone for BasicMap<D, R> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> BasicMap<D, R> {
    /// Constructs the graph of an ordered tuple of affine expressions.
    pub fn from_affs(
        domain: SetSpace<D>,
        values: impl IntoIterator<Item = Aff<D>>,
    ) -> BasicMap<D, Anonymous> {
        let values = values.into_iter().collect::<Vec<_>>();
        let params = domain.as_space().clone().params().set_from_params();
        let range = SetSpace::<Anonymous>::from_valid_space(params.into_space().insert_dims(
            SpaceDim::Set,
            0,
            values.len(),
        ));
        BasicMap::from_aff_components(
            MapSpace::from_domain_and_range(domain, range),
            values.into_iter().map(Aff::erase).collect(),
        )
        .unwrap_or_else(|_| panic!("NaN cannot define an affine map"))
    }

    pub(crate) fn from_aff_components(
        space: MapSpace<D, R>,
        values: Vec<Aff<Dyn>>,
    ) -> Result<BasicMap<D, R>, Vec<Aff<Dyn>>> {
        if values.len() != space.as_space().dim(SpaceDim::Out) || values.iter().any(Aff::is_nan) {
            return Err(values);
        }
        let domain = space.clone().domain().erase();
        if values.iter().any(|value| value.domain_space() != domain) {
            return Err(values);
        }
        let mut local = LocalSpace::from(domain.clone().into_space());
        for value in &values {
            local = local.merge_scoped(value.domain_local_space());
        }
        let values = values
            .into_iter()
            .map(|value| value.align_to_local(local.clone()))
            .collect::<Vec<_>>();
        let divisions = local.dim(crate::LocalSpaceDim::Div);
        let layout = map_layout(&space, divisions);
        let mut division_table = local.division_table().clone();
        division_table.insert_zero_cols(
            2 + layout.parameter_count() + layout.input_or_set_count(),
            layout.output_count(),
        );
        let mut equalities = DenseMatrix::zero(0, layout.constraint_cols());
        for (output, value) in values.iter().enumerate() {
            let source = value.coefficient_row();
            let mut row = vec![Integer::zero(); layout.constraint_cols()];
            for pos in 0..layout.parameter_count() + layout.input_or_set_count() {
                row[layout.parameters().start + pos].set_neg(&source[2 + pos]);
            }
            row[0].set_neg(&source[1]);
            row[layout.output().start + output].assign(&source[0]);
            for div in 0..divisions {
                row[layout.divisions().start + div].set_neg(
                    &source[2 + layout.parameter_count() + layout.input_or_set_count() + div],
                );
            }
            equalities.push_row(&row);
        }
        Ok(BasicMap::new(
            space,
            BasicRelationData::from_tables(
                layout,
                division_table,
                equalities,
                DenseMatrix::zero(0, layout.constraint_cols()),
            ),
        ))
    }

    /// Forms the Cartesian product of two basic maps.
    pub fn product<D2: TupleSpec, R2: TupleSpec>(
        self,
        other: BasicMap<D2, R2>,
    ) -> BasicMap<Pair<D, D2>, Pair<R, R2>> {
        crate::map::structural::basic_map_product(self, other)
    }

    /// Products two domains while sharing one range.
    pub fn domain_product<D2: TupleSpec>(self, other: BasicMap<D2, R>) -> BasicMap<Pair<D, D2>, R> {
        crate::map::structural::basic_domain_product(self, other)
    }

    /// Products two ranges while sharing one domain.
    pub fn range_product<R2: TupleSpec>(self, other: BasicMap<D, R2>) -> BasicMap<D, Pair<R, R2>> {
        crate::map::structural::basic_range_product(self, other)
    }

    /// Constructs a map from a basic-set domain.
    pub fn from_domain(domain: BasicSet<D>) -> BasicMap<D, Anonymous> {
        let (space, mut payload) = domain.handle.into_parts();
        let params = space.as_space().dim(SpaceDim::Param);
        let input = space.as_space().dim(SpaceDim::Set);
        let divisions = payload.get().layout().division_count();
        payload
            .make_mut()
            .reclassify(CoefficientLayout::map(params, input, 0, divisions));
        BasicMap::from_parts(MapSpace::from_domain(space), payload)
    }

    /// Constructs a map from a basic-set range.
    pub fn from_range(range: BasicSet<R>) -> BasicMap<Anonymous, R> {
        let (space, mut payload) = range.handle.into_parts();
        let params = space.as_space().dim(SpaceDim::Param);
        let output = space.as_space().dim(SpaceDim::Set);
        let divisions = payload.get().layout().division_count();
        payload
            .make_mut()
            .reclassify(CoefficientLayout::map(params, 0, output, divisions));
        BasicMap::from_parts(MapSpace::from_range(space), payload)
    }

    /// Constructs the Cartesian relation between two basic sets.
    pub fn from_domain_and_range(domain: BasicSet<D>, range: BasicSet<R>) -> BasicMap<D, R> {
        crate::map::structural::basic_from_domain_and_range(domain, range)
    }

    /// Maps the wrapped graph to its domain.
    pub fn domain_map(self) -> BasicMap<Pair<D, R>, D> {
        crate::map::structural::basic_domain_map(self)
    }

    /// Maps the wrapped graph to its range.
    pub fn range_map(self) -> BasicMap<Pair<D, R>, R> {
        crate::map::structural::basic_range_map(self)
    }
}

impl TryFrom<Constraint> for BasicMap<Dyn, Dyn> {
    type Error = Constraint;

    fn try_from(value: Constraint) -> Result<Self, Constraint> {
        if !value.local_space().space().is_map() {
            return Err(value);
        }
        let local = value.local_space();
        let space = MapSpace::<Dyn, Dyn>::from_valid_space(local.space());
        let layout = map_layout(&space, local.dim(crate::LocalSpaceDim::Div));
        Ok(BasicMap::new(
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

impl BasicMap<Dyn, Dyn> {
    /// Parses one complete basic map.
    pub fn parse(ctx: &Context, text: &str) -> Result<BasicMap<Dyn, Dyn>, crate::ParseError> {
        <Self as crate::Parse>::parse(ctx, text)
    }
}

impl<R: TupleSpec> BasicMap<Dyn, R> {
    /// Replaces the dynamic domain tuple identifier.
    pub fn set_domain_tuple_id<'a>(self, id: impl crate::IntoIdArg<'a>) -> BasicMap<Dyn, R> {
        let space = MapSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .set_tuple_id(SpaceTuple::In, id),
        );
        let (_, payload) = self.handle.into_parts();
        BasicMap::from_parts(space, payload)
    }

    /// Replaces the dynamic domain tuple name.
    pub fn set_domain_tuple_name<'a>(self, name: impl IntoName<'a>) -> BasicMap<Dyn, R> {
        let space = MapSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .set_tuple_name(SpaceTuple::In, name),
        );
        let (_, payload) = self.handle.into_parts();
        BasicMap::from_parts(space, payload)
    }
}

impl<D: TupleSpec> BasicMap<D, Dyn> {
    /// Replaces the dynamic range tuple identifier.
    pub fn set_range_tuple_id<'a>(self, id: impl crate::IntoIdArg<'a>) -> BasicMap<D, Dyn> {
        let space = MapSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .set_tuple_id(SpaceTuple::Out, id),
        );
        let (_, payload) = self.handle.into_parts();
        BasicMap::from_parts(space, payload)
    }

    /// Replaces the dynamic range tuple name.
    pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> BasicMap<D, Dyn> {
        let space = MapSpace::from_valid_space(
            self.space()
                .as_space()
                .clone()
                .set_tuple_name(SpaceTuple::Out, name),
        );
        let (_, payload) = self.handle.into_parts();
        BasicMap::from_parts(space, payload)
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec> BasicMap<Pair<A, B>, C> {
    /// Curries `[A -> B] -> C` into `A -> [B -> C]`.
    pub fn curry(self) -> BasicMap<A, Pair<B, C>> {
        let (space, mut payload) = self.handle.into_parts();
        let target = space.curry();
        let divisions = payload.get().layout().division_count();
        payload
            .make_mut()
            .reclassify(map_layout(&target, divisions));
        BasicMap::from_parts(target, payload)
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec> BasicMap<A, Pair<B, C>> {
    /// Uncurries `A -> [B -> C]` into `[A -> B] -> C`.
    pub fn uncurry(self) -> BasicMap<Pair<A, B>, C> {
        let (space, mut payload) = self.handle.into_parts();
        let target = space.uncurry();
        let divisions = payload.get().layout().division_count();
        payload
            .make_mut()
            .reclassify(map_layout(&target, divisions));
        BasicMap::from_parts(target, payload)
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec, E: TupleSpec> BasicMap<Pair<A, B>, Pair<C, E>> {
    /// Zips `[A -> B] -> [C -> E]` into `[A -> C] -> [B -> E]`.
    pub fn zip(self) -> BasicMap<Pair<A, C>, Pair<B, E>> {
        let (space, mut payload) = self.handle.into_parts();
        let params = space.as_space().dim(SpaceDim::Param);
        let a = space
            .clone()
            .domain_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = space.as_space().dim(SpaceDim::In) - a;
        let c = space
            .clone()
            .range_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let e = space.as_space().dim(SpaceDim::Out) - c;
        let order = (0..params)
            .chain(params..params + a)
            .chain(params + a + b..params + a + b + c)
            .chain(params + a..params + a + b)
            .chain(params + a + b + c..params + a + b + c + e)
            .collect::<Vec<_>>();
        let target = space.zip();
        let divisions = payload.get().layout().division_count();
        payload
            .make_mut()
            .permute_ordinary(&order, map_layout(&target, divisions));
        BasicMap::from_parts(target, payload)
    }
}

impl<D: TupleSpec, R: TupleSpec> Map<D, R> {
    /// Constructs an empty map in `space`.
    pub fn empty(space: MapSpace<D, R>) -> Map<D, R> {
        Self::new(space, RelationData::empty())
    }

    /// Constructs an unconstrained map in `space`.
    pub fn universe(space: MapSpace<D, R>) -> Map<D, R> {
        BasicMap::universe(space).into()
    }

    /// Constructs a nonnegative orthant over both endpoints.
    pub fn nat_universe(space: MapSpace<D, R>) -> Map<D, R> {
        BasicMap::nat_universe(space).into()
    }

    /// Constructs equality between the first `n` input and output coordinates.
    pub(crate) fn identity_prefix(space: MapSpace<D, R>, n: usize) -> Map<D, R> {
        BasicMap::equal_prefix(space, n).into()
    }

    /// Constructs the identity map, requiring equal endpoints.
    pub fn identity(space: MapSpace<D, R>) -> Map<D, R> {
        BasicMap::identity(space).into()
    }

    /// Constructs strict lexicographic less-than on the first `n` coordinates.
    pub fn lex_lt_first(space: MapSpace<D, R>, n: usize) -> Map<D, R> {
        assert!(
            n <= space.as_space().dim(SpaceDim::In) && n <= space.as_space().dim(SpaceDim::Out),
            "lexicographic prefix exceeds an endpoint arity"
        );
        let mut result = Map::empty(space.clone());
        for pos in 0..n {
            result = result.union(BasicMap::less_at(space.clone(), pos).into());
        }
        result
    }

    /// Constructs non-strict lexicographic less-than on the first `n` coordinates.
    pub fn lex_le_first(space: MapSpace<D, R>, n: usize) -> Map<D, R> {
        Self::lex_lt_first(space.clone(), n).union(Self::identity_prefix(space, n))
    }

    /// Constructs strict lexicographic greater-than on the first `n` coordinates.
    pub fn lex_gt_first(space: MapSpace<D, R>, n: usize) -> Map<D, R> {
        Map::<R, D>::lex_lt_first(space.reverse(), n).reverse()
    }

    /// Constructs non-strict lexicographic greater-than on the first `n` coordinates.
    pub fn lex_ge_first(space: MapSpace<D, R>, n: usize) -> Map<D, R> {
        Self::lex_gt_first(space.clone(), n).union(Self::identity_prefix(space, n))
    }

    pub(crate) fn new(space: MapSpace<D, R>, data: RelationData) -> Map<D, R> {
        Map {
            handle: TypedMapHandle::new_checked(space, data, validate_map),
        }
    }

    pub(crate) fn from_parts(space: MapSpace<D, R>, payload: CowHandle<RelationData>) -> Map<D, R> {
        Map {
            handle: TypedMapHandle::from_parts(space, payload, validate_map),
        }
    }

    /// Returns the retaining context.
    pub fn ctx(&self) -> &Context {
        self.space().as_space().ctx()
    }

    /// Writes the C `isl_map_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!(
            "{}",
            crate::set::structural::format_relation_dump(
                self.space().as_space(),
                self.handle.payload(),
            )
        );
    }

    /// Returns the stable typed map space.
    pub fn space(&self) -> &MapSpace<D, R> {
        self.handle.space()
    }

    /// Returns the selected ordinary dimension count.
    pub fn dim(&self, dim: MapDim) -> usize {
        self.space().as_space().dim(map_space_dim(dim))
    }

    /// Returns the total parameter and endpoint dimension count.
    pub fn total_dim(&self) -> usize {
        self.dim(MapDim::Param) + self.dim(MapDim::In) + self.dim(MapDim::Out)
    }

    /// Returns one ordinary dimension identifier.
    pub fn dim_id(&self, dim: MapDim, pos: usize) -> Option<Id> {
        self.space().as_space().dim_id(map_space_dim(dim), pos)
    }

    /// Returns one ordinary dimension name.
    pub fn dim_name(&self, dim: MapDim, pos: usize) -> Option<&str> {
        self.space().as_space().dim_name(map_space_dim(dim), pos)
    }

    /// Finds the first dimension carrying `id`.
    pub fn find_dim_by_id(&self, dim: MapDim, id: &Id) -> Option<usize> {
        self.space()
            .as_space()
            .find_dim_by_id(map_space_dim(dim), id)
    }

    /// Finds the first dimension named `name`.
    pub fn find_dim_by_name(&self, dim: MapDim, name: &str) -> Option<usize> {
        self.space()
            .as_space()
            .find_dim_by_name(map_space_dim(dim), name)
    }

    /// Returns whether one dimension has an identifier.
    pub fn has_dim_id(&self, dim: MapDim, pos: usize) -> bool {
        self.space().as_space().has_dim_id(map_space_dim(dim), pos)
    }

    /// Returns whether one dimension has a name.
    pub fn has_dim_name(&self, dim: MapDim, pos: usize) -> bool {
        self.space()
            .as_space()
            .has_dim_name(map_space_dim(dim), pos)
    }

    /// Returns one endpoint tuple identifier.
    pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<Id> {
        self.space().as_space().tuple_id(tuple)
    }

    /// Returns one endpoint tuple name.
    pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.space().as_space().tuple_name(tuple)
    }

    /// Returns whether one endpoint tuple has an identifier.
    pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool {
        self.space().as_space().has_tuple_id(tuple)
    }

    /// Returns whether one endpoint tuple has a name.
    pub fn has_tuple_name(&self, tuple: SpaceTuple) -> bool {
        self.space().as_space().has_tuple_name(tuple)
    }

    /// Returns the domain tuple identifier.
    pub fn domain_tuple_id(&self) -> Option<Id> {
        self.space().as_space().domain_tuple_id()
    }

    /// Returns the range tuple identifier.
    pub fn range_tuple_id(&self) -> Option<Id> {
        self.space().as_space().range_tuple_id()
    }

    /// Returns whether the domain tuple has an identifier.
    pub fn has_domain_tuple_id(&self) -> bool {
        self.space().as_space().has_domain_tuple_id()
    }

    /// Returns whether the range tuple has an identifier.
    pub fn has_range_tuple_id(&self) -> bool {
        self.space().as_space().has_range_tuple_id()
    }

    /// Returns whether two maps have equal dynamic spaces.
    pub fn has_equal_space(&self, other: &Map<D, R>) -> bool {
        self.space() == other.space()
    }

    /// Returns whether the domain tuple wraps a map.
    pub fn domain_is_wrapping(&self) -> bool {
        self.space().as_space().domain_is_wrapping()
    }

    /// Returns whether the range tuple wraps a map.
    pub fn range_is_wrapping(&self) -> bool {
        self.space().as_space().range_is_wrapping()
    }

    /// Returns whether the complete space has product-shaped endpoints.
    pub fn is_product(&self) -> bool {
        self.space().as_space().is_product()
    }

    /// Returns whether the tuple shape can be curried.
    pub fn can_curry(&self) -> bool {
        self.space().as_space().can_curry()
    }

    /// Returns whether the tuple shape can be uncurried.
    pub fn can_uncurry(&self) -> bool {
        self.space().as_space().can_uncurry()
    }

    /// Returns whether the range tuple can be curried.
    pub fn can_range_curry(&self) -> bool {
        self.space().as_space().can_range_curry()
    }

    /// Returns whether the tuple shape can be zipped.
    pub fn can_zip(&self) -> bool {
        self.space().as_space().can_zip()
    }

    /// Returns whether structural evidence proves emptiness.
    pub fn plain_is_empty(&self) -> bool {
        self.handle.payload().plain_is_empty()
    }

    /// Returns whether this is a structural universe.
    pub fn plain_is_universe(&self) -> bool {
        self.handle.payload().plain_is_universe()
    }

    /// Compares exact ordered basic pieces.
    pub fn plain_is_equal(&self, other: &Map<D, R>) -> bool {
        assert_compatible_map_spaces(self.space(), other.space());
        self.handle.payload().plain_is_equal(other.handle.payload())
    }

    /// Returns a structurally evident fixed value.
    pub fn plain_fixed_value(&self, dim: MapDim, pos: usize) -> Option<Val> {
        let mut pieces = self.handle.payload().pieces().iter();
        let first = pieces.next()?;
        let value = plain_fixed_value(self.ctx(), first.get(), map_relation_dim(dim), pos)?;
        pieces
            .all(|piece| {
                plain_fixed_value(self.ctx(), piece.get(), map_relation_dim(dim), pos)
                    .is_some_and(|candidate| candidate == value)
            })
            .then_some(value)
    }

    /// Returns whether every output is structurally fixed by defining equalities.
    pub fn plain_is_single_valued(&self) -> bool {
        match self.handle.payload().pieces() {
            [] => true,
            [piece] => basic_plain_is_single_valued(piece.get()),
            _ => false,
        }
    }

    /// Returns whether every input is structurally fixed by defining equalities.
    pub fn plain_is_injective(&self) -> bool {
        let [piece] = self.handle.payload().pieces() else {
            return self.handle.payload().pieces().is_empty();
        };
        let mut reversed = piece.get().clone_for_write();
        let layout = reversed.layout();
        let params = layout.parameter_count();
        let input = layout.input_or_set_count();
        let output = layout.output_count();
        let order = (0..params)
            .chain(params + input..params + input + output)
            .chain(params..params + input)
            .collect::<Vec<_>>();
        reversed.permute_ordinary(
            &order,
            CoefficientLayout::map(params, output, input, layout.division_count()),
        );
        basic_plain_is_single_valued(&reversed)
    }

    /// Returns whether selected dimensions occur in any basic piece.
    pub fn involves_dims(&self, dim: MapDim, range: impl RangeBounds<usize>) -> bool {
        let range = normalize_range(range, self.dim(dim));
        self.handle.payload().pieces().iter().any(|piece| {
            piece
                .get()
                .involves_dims(map_relation_dim(dim), range.clone())
        })
    }

    /// Fixes one ordinary dimension to an integer.
    pub fn fix(self, dim: MapDim, pos: usize, value: impl IntoVal) -> Map<D, R> {
        let value = value.into_val(self.ctx());
        self.map_basic(move |basic| basic.fix(map_to_basic_dim(dim), pos, value.clone()))
    }

    /// Adds an inclusive integer lower bound.
    pub fn lower_bound(self, dim: MapDim, pos: usize, value: impl IntoVal) -> Map<D, R> {
        let value = value.into_val(self.ctx());
        self.map_basic(move |basic| basic.lower_bound(map_to_basic_dim(dim), pos, value.clone()))
    }

    /// Adds an inclusive integer upper bound.
    pub fn upper_bound(self, dim: MapDim, pos: usize, value: impl IntoVal) -> Map<D, R> {
        let value = value.into_val(self.ctx());
        self.map_basic(move |basic| basic.upper_bound(map_to_basic_dim(dim), pos, value.clone()))
    }

    /// Equates two selected dimensions.
    pub fn equate(self, lhs: MapDim, lhs_pos: usize, rhs: MapDim, rhs_pos: usize) -> Map<D, R> {
        self.map_basic(move |basic| {
            basic.equate(
                map_to_basic_dim(lhs),
                lhs_pos,
                map_to_basic_dim(rhs),
                rhs_pos,
            )
        })
    }

    /// Adds an opposite-value equality.
    pub fn oppose(self, lhs: (MapDim, usize), rhs: (MapDim, usize)) -> Map<D, R> {
        self.map_basic(move |basic| {
            let constraint = Constraint::equality(basic.local_space())
                .set_coefficient(map_to_constraint_dim(lhs.0), lhs.1, 1)
                .set_coefficient(map_to_constraint_dim(rhs.0), rhs.1, 1);
            basic.add_constraint(constraint)
        })
    }

    /// Adds `lhs >= rhs`.
    pub fn order_ge(self, lhs: (MapDim, usize), rhs: (MapDim, usize)) -> Map<D, R> {
        self.map_basic(move |basic| {
            basic.order_ge(
                (map_to_basic_dim(lhs.0), lhs.1),
                (map_to_basic_dim(rhs.0), rhs.1),
            )
        })
    }

    /// Adds `lhs > rhs`.
    pub fn order_gt(self, lhs: (MapDim, usize), rhs: (MapDim, usize)) -> Map<D, R> {
        self.map_basic(move |basic| {
            basic.order_gt(
                (map_to_basic_dim(lhs.0), lhs.1),
                (map_to_basic_dim(rhs.0), rhs.1),
            )
        })
    }

    /// Adds `lhs <= rhs`.
    pub fn order_le(self, lhs: (MapDim, usize), rhs: (MapDim, usize)) -> Map<D, R> {
        self.order_ge(rhs, lhs)
    }

    /// Adds `lhs < rhs`.
    pub fn order_lt(self, lhs: (MapDim, usize), rhs: (MapDim, usize)) -> Map<D, R> {
        self.order_gt(rhs, lhs)
    }

    /// Removes constraints involving selected dimensions.
    pub fn drop_constraints_involving(
        self,
        dim: MapDim,
        range: impl RangeBounds<usize> + Clone,
    ) -> Map<D, R> {
        self.map_basic(move |basic| {
            basic.drop_constraints_involving(map_to_basic_dim(dim), range.clone())
        })
    }

    /// Removes constraints not involving selected dimensions.
    pub fn drop_constraints_not_involving(
        self,
        dim: MapDim,
        range: impl RangeBounds<usize> + Clone,
    ) -> Map<D, R> {
        self.map_basic(move |basic| {
            basic.drop_constraints_not_involving(map_to_basic_dim(dim), range.clone())
        })
    }

    /// Appends anonymous parameters.
    pub fn add_params(self, n: usize) -> Map<D, R> {
        let pos = self.dim(MapDim::Param);
        self.insert_params(pos, n)
    }

    /// Appends anonymous domain dimensions.
    pub fn add_domain_dims(self, n: usize) -> Map<D::Weakened, R> {
        let pos = self.dim(MapDim::In);
        self.insert_domain_dims(pos, n)
    }

    /// Appends anonymous range dimensions.
    pub fn add_range_dims(self, n: usize) -> Map<D, R::Weakened> {
        let pos = self.dim(MapDim::Out);
        self.insert_range_dims(pos, n)
    }

    /// Inserts anonymous parameters.
    pub fn insert_params(self, at: usize, n: usize) -> Map<D, R> {
        Map {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| piece.insert_dims(RelationDim::Parameter, at, n));
                    MapSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::Param,
                        at,
                        n,
                    ))
                },
                validate_map,
            ),
        }
    }

    /// Inserts anonymous domain dimensions.
    pub fn insert_domain_dims(self, at: usize, n: usize) -> Map<D::Weakened, R> {
        Map {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| piece.insert_dims(RelationDim::InputOrSet, at, n));
                    MapSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::In,
                        at,
                        n,
                    ))
                },
                validate_map,
            ),
        }
    }

    /// Inserts anonymous range dimensions.
    pub fn insert_range_dims(self, at: usize, n: usize) -> Map<D, R::Weakened> {
        Map {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| piece.insert_dims(RelationDim::Output, at, n));
                    MapSpace::from_valid_space(space.as_space().clone().insert_dims(
                        SpaceDim::Out,
                        at,
                        n,
                    ))
                },
                validate_map,
            ),
        }
    }

    /// Moves dimensions between ordinary coefficient blocks.
    pub fn move_dims(
        self,
        dst: (MapDim, usize),
        src: (MapDim, usize),
        n: usize,
    ) -> Map<D::Weakened, R::Weakened> {
        Map {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| {
                        piece.move_dims(
                            map_relation_dim(dst.0),
                            dst.1,
                            map_relation_dim(src.0),
                            src.1,
                            n,
                        )
                    });
                    MapSpace::from_valid_space(space.as_space().clone().move_dims(
                        (map_space_dim(dst.0), dst.1),
                        (map_space_dim(src.0), src.1),
                        n,
                    ))
                },
                validate_map,
            ),
        }
    }

    /// Reorders parameters to the named model.
    pub fn align_params(self, model: Space) -> Map<D, R> {
        Map {
            handle: self.handle.transaction(
                |space, data| {
                    let plan =
                        ReorderingPlan::for_parameter_alignment(space.as_space().clone(), &model);
                    data.map_pieces(|piece| piece.reorder_params(&plan));
                    MapSpace::from_valid_space(plan.into_target())
                },
                validate_map,
            ),
        }
    }

    /// Negates every range coordinate.
    pub fn neg(self) -> Map<D, R> {
        Map {
            handle: self.handle.transaction(
                |space, data| {
                    data.map_pieces(|piece| {
                        piece.negate_coordinates(
                            RelationDim::Output,
                            0..space.as_space().dim(SpaceDim::Out),
                        )
                    });
                    space.clone()
                },
                validate_map,
            ),
        }
    }

    /// Replaces one ordinary dimension identifier.
    pub fn set_dim_id<'a>(
        self,
        dim: MapDim,
        pos: usize,
        id: impl crate::IntoIdArg<'a>,
    ) -> Map<D, R> {
        let space = MapSpace::from_valid_space(self.space().as_space().clone().set_dim_id(
            map_space_dim(dim),
            pos,
            id,
        ));
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Replaces one ordinary dimension name.
    pub fn set_dim_name<'a>(self, dim: MapDim, pos: usize, name: impl IntoName<'a>) -> Map<D, R> {
        let space = MapSpace::from_valid_space(self.space().as_space().clone().set_dim_name(
            map_space_dim(dim),
            pos,
            name,
        ));
        let (_, payload) = self.handle.into_parts();
        Self::from_parts(space, payload)
    }

    /// Reverses domain and range.
    pub fn reverse(self) -> Map<R, D> {
        let (space, mut payload) = self.handle.into_parts();
        let params = space.as_space().dim(SpaceDim::Param);
        let input = space.as_space().dim(SpaceDim::In);
        let output = space.as_space().dim(SpaceDim::Out);
        let order = (0..params)
            .chain(params + input..params + input + output)
            .chain(params..params + input)
            .collect::<Vec<_>>();
        payload.make_mut().map_pieces(|piece| {
            let divisions = piece.layout().division_count();
            piece.permute_ordinary(
                &order,
                CoefficientLayout::map(params, output, input, divisions),
            )
        });
        Map::from_parts(space.reverse(), payload)
    }

    /// Extracts the existentially projected domain.
    pub fn domain(self) -> Set<D> {
        let (space, mut payload) = self.handle.into_parts();
        payload
            .make_mut()
            .map_pieces(|piece| project_basic_to_domain(space.as_space(), piece));
        Set::from_parts(space.domain(), payload)
    }

    /// Extracts the existentially projected range.
    pub fn range(self) -> Set<R> {
        let (space, mut payload) = self.handle.into_parts();
        payload
            .make_mut()
            .map_pieces(|piece| project_basic_to_range(space.as_space(), piece));
        Set::from_parts(space.range(), payload)
    }

    /// Wraps this relation as a set.
    pub fn wrap(self) -> Set<Pair<D, R>> {
        let (space, mut payload) = self.handle.into_parts();
        let params = space.as_space().dim(SpaceDim::Param);
        let total = space.as_space().dim(SpaceDim::In) + space.as_space().dim(SpaceDim::Out);
        payload.make_mut().map_pieces(|piece| {
            let divisions = piece.layout().division_count();
            piece.reclassify(CoefficientLayout::set(params, total, divisions))
        });
        Set::from_parts(space.wrap(), payload)
    }

    /// Flattens both endpoint tuple identities and nesting.
    pub fn flatten(self) -> Map<Anonymous, Anonymous> {
        self.flatten_domain().flatten_range()
    }

    /// Flattens the domain tuple.
    pub fn flatten_domain(self) -> Map<Anonymous, R> {
        let (space, payload) = self.handle.into_parts();
        Map::from_parts(
            MapSpace::from_valid_space(space.flatten_domain().into_space()),
            payload,
        )
    }

    /// Flattens the range tuple.
    pub fn flatten_range(self) -> Map<D, Anonymous> {
        let (space, payload) = self.handle.into_parts();
        Map::from_parts(
            MapSpace::from_valid_space(space.flatten_range().into_space()),
            payload,
        )
    }

    /// Forms the Cartesian product of two maps.
    pub fn product<D2: TupleSpec, R2: TupleSpec>(
        self,
        other: Map<D2, R2>,
    ) -> Map<Pair<D, D2>, Pair<R, R2>> {
        map_product(self, other)
    }

    /// Products two domains while sharing one range.
    pub fn domain_product<D2: TupleSpec>(self, other: Map<D2, R>) -> Map<Pair<D, D2>, R> {
        map_domain_product(self, other)
    }

    /// Products two ranges while sharing one domain.
    pub fn range_product<R2: TupleSpec>(self, other: Map<D, R2>) -> Map<D, Pair<R, R2>> {
        map_range_product(self, other)
    }

    /// Constructs a map from a set domain.
    pub fn from_domain(domain: Set<D>) -> Map<D, Anonymous> {
        let (space, payload) = domain.handle.into_parts();
        let target = MapSpace::from_domain(space.clone());
        let pieces = payload
            .get()
            .pieces()
            .iter()
            .cloned()
            .map(|payload| {
                BasicMap::<D, Anonymous>::from_domain(BasicSet::from_parts(space.clone(), payload))
                    .handle
                    .into_parts()
                    .1
            })
            .collect();
        Map::new(target, RelationData::from_pieces(pieces, false))
    }

    /// Constructs a map from a set range.
    pub fn from_range(range: Set<R>) -> Map<Anonymous, R> {
        let (space, payload) = range.handle.into_parts();
        let target = MapSpace::from_range(space.clone());
        let pieces = payload
            .get()
            .pieces()
            .iter()
            .cloned()
            .map(|payload| {
                BasicMap::<Anonymous, R>::from_range(BasicSet::from_parts(space.clone(), payload))
                    .handle
                    .into_parts()
                    .1
            })
            .collect();
        Map::new(target, RelationData::from_pieces(pieces, false))
    }

    /// Constructs the Cartesian relation between two sets.
    pub fn from_domain_and_range(domain: Set<D>, range: Set<R>) -> Map<D, R> {
        map_from_domain_and_range(domain, range)
    }

    /// Maps each graph point to its domain coordinate.
    pub fn domain_map(self) -> Map<Pair<D, R>, D> {
        let (space, payload) = self.handle.into_parts();
        let target = MapSpace::from_domain_and_range(space.clone().wrap(), space.clone().domain());
        let pieces = payload
            .get()
            .pieces()
            .iter()
            .cloned()
            .map(|payload| {
                BasicMap::from_parts(space.clone(), payload)
                    .domain_map()
                    .handle
                    .into_parts()
                    .1
            })
            .collect();
        Map::new(target, RelationData::from_pieces(pieces, false))
    }

    /// Maps each graph point to its range coordinate.
    pub fn range_map(self) -> Map<Pair<D, R>, R> {
        let (space, payload) = self.handle.into_parts();
        let target = MapSpace::from_domain_and_range(space.clone().wrap(), space.clone().range());
        let pieces = payload
            .get()
            .pieces()
            .iter()
            .cloned()
            .map(|payload| {
                BasicMap::from_parts(space.clone(), payload)
                    .range_map()
                    .handle
                    .into_parts()
                    .1
            })
            .collect();
        Map::new(target, RelationData::from_pieces(pieces, false))
    }

    /// Applies positive integral floor division to every range coordinate.
    pub fn floor_div(self, divisor: impl IntoVal) -> Map<D, R> {
        let divisor = divisor.into_val(self.ctx());
        assert!(
            divisor.is_integer() && divisor.is_positive(),
            "map floor divisor must be a positive integer"
        );
        let divisor = crate::low_level::vec::integer_from_val(self.ctx(), divisor);
        let (space, mut payload) = self.handle.into_parts();
        payload
            .make_mut()
            .map_pieces(|piece| piece.floor_div_outputs(&divisor));
        Map::from_parts(space, payload)
    }

    pub(crate) fn map_basic(
        self,
        mut operation: impl FnMut(BasicMap<D, R>) -> BasicMap<D, R>,
    ) -> Map<D, R> {
        let (space, payload) = self.handle.into_parts();
        let pieces = payload
            .get()
            .pieces()
            .iter()
            .cloned()
            .map(|payload| operation(BasicMap::from_parts(space.clone(), payload)))
            .map(|basic| basic.handle.into_parts().1)
            .collect();
        Map::new(space, RelationData::from_pieces(pieces, false))
    }

    /// Unions two maps without implicit coalescing or sorting.
    pub fn union(self, other: Map<D, R>) -> Map<D, R> {
        self.union_with(other, false)
    }

    /// Unions two maps while recording the caller's disjointness proof.
    pub fn union_disjoint(self, other: Map<D, R>) -> Map<D, R> {
        self.union_with(other, true)
    }

    fn union_with(self, other: Map<D, R>, disjoint: bool) -> Map<D, R> {
        let left = self.align_params(other.space().as_space().clone());
        let right = other.align_params(left.space().as_space().clone());
        assert!(
            left.ctx().same_context(right.ctx()) && left.space() == right.space(),
            "map union operands have incompatible spaces"
        );
        let (space, left_payload) = left.handle.into_parts();
        let (_, right_payload) = right.handle.into_parts();
        let merged = left_payload
            .get()
            .clone_for_write()
            .union(right_payload.get().clone_for_write(), disjoint);
        Map::new(space, merged)
    }
}

impl<D: TupleSpec, R: TupleSpec> From<BasicMap<D, R>> for Map<D, R> {
    fn from(value: BasicMap<D, R>) -> Self {
        let (space, payload) = value.handle.into_parts();
        let data = if payload.get().plain_is_empty() {
            RelationData::empty()
        } else {
            RelationData::from_pieces(vec![payload], true)
        };
        Map::new(space, data)
    }
}

impl<S: TupleSpec> Map<S, S> {
    /// Constructs strict lexicographic less-than.
    pub fn lex_lt(space: SetSpace<S>) -> Map<S, S> {
        let n = space.as_space().dim(SpaceDim::Set);
        Map::lex_lt_first(MapSpace::from_set(space), n)
    }

    /// Constructs non-strict lexicographic less-than.
    pub fn lex_le(space: SetSpace<S>) -> Map<S, S> {
        let n = space.as_space().dim(SpaceDim::Set);
        Map::lex_le_first(MapSpace::from_set(space), n)
    }

    /// Constructs strict lexicographic greater-than.
    pub fn lex_gt(space: SetSpace<S>) -> Map<S, S> {
        let n = space.as_space().dim(SpaceDim::Set);
        Map::lex_gt_first(MapSpace::from_set(space), n)
    }

    /// Constructs non-strict lexicographic greater-than.
    pub fn lex_ge(space: SetSpace<S>) -> Map<S, S> {
        let n = space.as_space().dim(SpaceDim::Set);
        Map::lex_ge_first(MapSpace::from_set(space), n)
    }
}

impl<R: TupleSpec> Map<Dyn, R> {
    /// Removes the dynamic domain tuple identifier.
    pub fn reset_domain_tuple_id(self) -> Map<Dyn, R> {
        self.replace_tuple_id(SpaceTuple::In, None)
    }

    /// Replaces the dynamic domain tuple identifier.
    pub fn set_domain_tuple_id<'a>(self, id: impl crate::IntoIdArg<'a>) -> Map<Dyn, R> {
        let id = id.into_id_arg().resolve(self.ctx());
        self.replace_tuple_id(SpaceTuple::In, Some(id))
    }

    /// Replaces the dynamic domain tuple name.
    pub fn set_domain_tuple_name<'a>(self, name: impl IntoName<'a>) -> Map<Dyn, R> {
        let id = Id::new(self.ctx(), name);
        self.replace_tuple_id(SpaceTuple::In, Some(id))
    }
}

impl<D: TupleSpec> Map<D, Dyn> {
    /// Removes the dynamic range tuple identifier.
    pub fn reset_range_tuple_id(self) -> Map<D, Dyn> {
        self.replace_tuple_id(SpaceTuple::Out, None)
    }

    /// Replaces the dynamic range tuple identifier.
    pub fn set_range_tuple_id<'a>(self, id: impl crate::IntoIdArg<'a>) -> Map<D, Dyn> {
        let id = id.into_id_arg().resolve(self.ctx());
        self.replace_tuple_id(SpaceTuple::Out, Some(id))
    }

    /// Replaces the dynamic range tuple name.
    pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> Map<D, Dyn> {
        let id = Id::new(self.ctx(), name);
        self.replace_tuple_id(SpaceTuple::Out, Some(id))
    }
}

impl Map<Dyn, Dyn> {
    /// Parses one complete map.
    pub fn parse(ctx: &Context, text: &str) -> Result<Map<Dyn, Dyn>, crate::ParseError> {
        <Self as crate::Parse>::parse(ctx, text)
    }

    /// Replaces payload-bearing identifiers by name-only identifiers.
    pub fn reset_user(self) -> Map<Dyn, Dyn> {
        let (space, payload) = self.handle.into_parts();
        Map::from_parts(
            MapSpace::from_valid_space(space.as_space().clone().reset_user()),
            payload,
        )
    }
}

impl<D: TupleSpec, R: TupleSpec> Map<D, R> {
    fn replace_tuple_id(self, tuple: SpaceTuple, id: Option<Id>) -> Map<D, R> {
        let (space, payload) = self.handle.into_parts();
        let space = match id {
            Some(id) => space.as_space().clone().set_tuple_id(tuple, id),
            None => space.as_space().clone().reset_tuple_id(tuple),
        };
        Map::from_parts(MapSpace::from_valid_space(space), payload)
    }
}

impl<A: TupleSpec, B: TupleSpec, R: TupleSpec> Map<Pair<A, B>, R> {
    /// Selects the first wrapped domain factor.
    pub fn domain_factor_domain(self) -> Map<A, R> {
        let space = self.space().clone();
        let params = space.as_space().dim(SpaceDim::Param);
        let a = space
            .clone()
            .domain_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = space.as_space().dim(SpaceDim::In) - a;
        let output = space.as_space().dim(SpaceDim::Out);
        let order = (0..params)
            .chain(params..params + a)
            .chain(params + a + b..params + a + b + output)
            .chain(params + a..params + a + b)
            .collect::<Vec<_>>();
        transform_map_projection(self, space.domain_factor_domain(), order, b)
    }

    /// Selects the second wrapped domain factor.
    pub fn domain_factor_range(self) -> Map<B, R> {
        let space = self.space().clone();
        let params = space.as_space().dim(SpaceDim::Param);
        let a = space
            .clone()
            .domain_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = space.as_space().dim(SpaceDim::In) - a;
        let output = space.as_space().dim(SpaceDim::Out);
        let order = (0..params)
            .chain(params + a..params + a + b)
            .chain(params + a + b..params + a + b + output)
            .chain(params..params + a)
            .collect::<Vec<_>>();
        transform_map_projection(self, space.domain_factor_range(), order, a)
    }

    /// Reverses two wrapped domain factors.
    pub fn domain_reverse(self) -> Map<Pair<B, A>, R> {
        let space = self.space().clone();
        let params = space.as_space().dim(SpaceDim::Param);
        let a = space
            .clone()
            .domain_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = space.as_space().dim(SpaceDim::In) - a;
        let output = space.as_space().dim(SpaceDim::Out);
        let order = (0..params)
            .chain(params + a..params + a + b)
            .chain(params..params + a)
            .chain(params + a + b..params + a + b + output)
            .collect::<Vec<_>>();
        transform_map_permutation(self, space.domain_reverse(), order)
    }
}

impl<D: TupleSpec, A: TupleSpec, B: TupleSpec> Map<D, Pair<A, B>> {
    /// Selects the first wrapped range factor.
    pub fn range_factor_domain(self) -> Map<D, A> {
        let space = self.space().clone();
        let params = space.as_space().dim(SpaceDim::Param);
        let input = space.as_space().dim(SpaceDim::In);
        let a = space
            .clone()
            .range_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = space.as_space().dim(SpaceDim::Out) - a;
        let order = (0..params + input + a)
            .chain(params + input + a..params + input + a + b)
            .collect::<Vec<_>>();
        transform_map_projection(self, space.range_factor_domain(), order, b)
    }

    /// Selects the second wrapped range factor.
    pub fn range_factor_range(self) -> Map<D, B> {
        let space = self.space().clone();
        let params = space.as_space().dim(SpaceDim::Param);
        let input = space.as_space().dim(SpaceDim::In);
        let a = space
            .clone()
            .range_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = space.as_space().dim(SpaceDim::Out) - a;
        let order = (0..params + input)
            .chain(params + input + a..params + input + a + b)
            .chain(params + input..params + input + a)
            .collect::<Vec<_>>();
        transform_map_projection(self, space.range_factor_range(), order, a)
    }

    /// Reverses two wrapped range factors.
    pub fn range_reverse(self) -> Map<D, Pair<B, A>> {
        let space = self.space().clone();
        let params = space.as_space().dim(SpaceDim::Param);
        let input = space.as_space().dim(SpaceDim::In);
        let a = space
            .clone()
            .range_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = space.as_space().dim(SpaceDim::Out) - a;
        let order = (0..params + input)
            .chain(params + input + a..params + input + a + b)
            .chain(params + input..params + input + a)
            .collect::<Vec<_>>();
        transform_map_permutation(self, space.range_reverse(), order)
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec> Map<Pair<A, B>, C> {
    /// Curries `[A -> B] -> C` into `A -> [B -> C]`.
    pub fn curry(self) -> Map<A, Pair<B, C>> {
        transform_map_reclassification(self, |space| space.curry())
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec> Map<A, Pair<B, C>> {
    /// Uncurries `A -> [B -> C]` into `[A -> B] -> C`.
    pub fn uncurry(self) -> Map<Pair<A, B>, C> {
        transform_map_reclassification(self, |space| space.uncurry())
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec, E: TupleSpec> Map<Pair<A, B>, Pair<C, E>> {
    /// Selects the first factor of both endpoints.
    pub fn factor_domain(self) -> Map<A, C> {
        self.domain_factor_domain().range_factor_domain()
    }

    /// Selects the second factor of both endpoints.
    pub fn factor_range(self) -> Map<B, E> {
        self.domain_factor_range().range_factor_range()
    }

    /// Zips `[A -> B] -> [C -> E]` into `[A -> C] -> [B -> E]`.
    pub fn zip(self) -> Map<Pair<A, C>, Pair<B, E>> {
        let space = self.space().clone();
        let params = space.as_space().dim(SpaceDim::Param);
        let a = space
            .clone()
            .domain_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = space.as_space().dim(SpaceDim::In) - a;
        let c = space
            .clone()
            .range_wrapped_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let e = space.as_space().dim(SpaceDim::Out) - c;
        let order = (0..params)
            .chain(params..params + a)
            .chain(params + a + b..params + a + b + c)
            .chain(params + a..params + a + b)
            .chain(params + a + b + c..params + a + b + c + e)
            .collect::<Vec<_>>();
        transform_map_permutation(self, space.zip(), order)
    }
}

impl<D: TupleSpec, A: TupleSpec, B: TupleSpec, C: TupleSpec> Map<D, Pair<Pair<A, B>, C>> {
    /// Curries a nested relation in the range.
    pub fn range_curry(self) -> Map<D, Pair<A, Pair<B, C>>> {
        transform_map_reclassification(self, |space| space.range_curry())
    }
}

impl<D: TupleSpec, R: TupleSpec> Clone for Map<D, R> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

enum ScalarConstraint {
    Equal,
    Lower,
    Upper,
}

fn basic_map_relation_dim(dim: BasicMapDim) -> RelationDim {
    match dim {
        BasicMapDim::Param => RelationDim::Parameter,
        BasicMapDim::In => RelationDim::InputOrSet,
        BasicMapDim::Out => RelationDim::Output,
        BasicMapDim::Div => RelationDim::Division,
    }
}

fn map_relation_dim(dim: MapDim) -> RelationDim {
    match dim {
        MapDim::Param => RelationDim::Parameter,
        MapDim::In => RelationDim::InputOrSet,
        MapDim::Out => RelationDim::Output,
    }
}

fn basic_map_space_dim(dim: BasicMapDim) -> SpaceDim {
    match dim {
        BasicMapDim::Param => SpaceDim::Param,
        BasicMapDim::In => SpaceDim::In,
        BasicMapDim::Out => SpaceDim::Out,
        BasicMapDim::Div => panic!("local divisions are not ordinary space dimensions"),
    }
}

fn map_space_dim(dim: MapDim) -> SpaceDim {
    match dim {
        MapDim::Param => SpaceDim::Param,
        MapDim::In => SpaceDim::In,
        MapDim::Out => SpaceDim::Out,
    }
}

fn map_to_basic_dim(dim: MapDim) -> BasicMapDim {
    match dim {
        MapDim::Param => BasicMapDim::Param,
        MapDim::In => BasicMapDim::In,
        MapDim::Out => BasicMapDim::Out,
    }
}

fn map_to_constraint_dim(dim: MapDim) -> crate::ConstraintDim {
    match dim {
        MapDim::Param => crate::ConstraintDim::Param,
        MapDim::In => crate::ConstraintDim::In,
        MapDim::Out => crate::ConstraintDim::Out,
    }
}

fn basic_to_constraint_dim(dim: BasicMapDim) -> crate::ConstraintDim {
    match dim {
        BasicMapDim::Param => crate::ConstraintDim::Param,
        BasicMapDim::In => crate::ConstraintDim::In,
        BasicMapDim::Out => crate::ConstraintDim::Out,
        BasicMapDim::Div => crate::ConstraintDim::Div,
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

fn map_product<D: TupleSpec, R: TupleSpec, D2: TupleSpec, R2: TupleSpec>(
    left: Map<D, R>,
    right: Map<D2, R2>,
) -> Map<Pair<D, D2>, Pair<R, R2>> {
    assert!(left.ctx().same_context(right.ctx()));
    let left = left.align_params(right.space().as_space().clone());
    let right = right.align_params(left.space().as_space().clone());
    let target = left.space().clone().product(right.space().clone());
    let mut pieces = Vec::new();
    for left_piece in left.handle.payload().pieces() {
        for right_piece in right.handle.payload().pieces() {
            let piece = BasicMap::from_parts(left.space().clone(), left_piece.clone()).product(
                BasicMap::from_parts(right.space().clone(), right_piece.clone()),
            );
            pieces.push(piece.handle.into_parts().1);
        }
    }
    Map::new(target, RelationData::from_pieces(pieces, false))
}

fn map_domain_product<D: TupleSpec, R: TupleSpec, D2: TupleSpec>(
    left: Map<D, R>,
    right: Map<D2, R>,
) -> Map<Pair<D, D2>, R> {
    assert!(left.ctx().same_context(right.ctx()));
    let left = left.align_params(right.space().as_space().clone());
    let right = right.align_params(left.space().as_space().clone());
    let target = left.space().clone().domain_product(right.space().clone());
    let mut pieces = Vec::new();
    for left_piece in left.handle.payload().pieces() {
        for right_piece in right.handle.payload().pieces() {
            let piece =
                BasicMap::from_parts(left.space().clone(), left_piece.clone()).domain_product(
                    BasicMap::from_parts(right.space().clone(), right_piece.clone()),
                );
            pieces.push(piece.handle.into_parts().1);
        }
    }
    Map::new(target, RelationData::from_pieces(pieces, false))
}

fn map_range_product<D: TupleSpec, R: TupleSpec, R2: TupleSpec>(
    left: Map<D, R>,
    right: Map<D, R2>,
) -> Map<D, Pair<R, R2>> {
    assert!(left.ctx().same_context(right.ctx()));
    let left = left.align_params(right.space().as_space().clone());
    let right = right.align_params(left.space().as_space().clone());
    let target = left.space().clone().range_product(right.space().clone());
    let mut pieces = Vec::new();
    for left_piece in left.handle.payload().pieces() {
        for right_piece in right.handle.payload().pieces() {
            let piece =
                BasicMap::from_parts(left.space().clone(), left_piece.clone()).range_product(
                    BasicMap::from_parts(right.space().clone(), right_piece.clone()),
                );
            pieces.push(piece.handle.into_parts().1);
        }
    }
    Map::new(target, RelationData::from_pieces(pieces, false))
}

fn map_from_domain_and_range<D: TupleSpec, R: TupleSpec>(
    domain: Set<D>,
    range: Set<R>,
) -> Map<D, R> {
    assert!(domain.ctx().same_context(range.ctx()));
    let domain = domain.align_params(range.space().as_space().clone());
    let range = range.align_params(domain.space().as_space().clone());
    let target = MapSpace::from_domain_and_range(domain.space().clone(), range.space().clone());
    let mut pieces = Vec::new();
    for domain_piece in domain.handle.payload().pieces() {
        for range_piece in range.handle.payload().pieces() {
            let piece = BasicMap::from_domain_and_range(
                BasicSet::from_parts(domain.space().clone(), domain_piece.clone()),
                BasicSet::from_parts(range.space().clone(), range_piece.clone()),
            );
            pieces.push(piece.handle.into_parts().1);
        }
    }
    Map::new(target, RelationData::from_pieces(pieces, false))
}

fn transform_map_reclassification<D: TupleSpec, R: TupleSpec, A: TupleSpec, B: TupleSpec>(
    source: Map<D, R>,
    transform: impl FnOnce(MapSpace<D, R>) -> MapSpace<A, B>,
) -> Map<A, B> {
    let (space, mut payload) = source.handle.into_parts();
    let target = transform(space);
    payload.make_mut().map_pieces(|piece| {
        let divisions = piece.layout().division_count();
        piece.reclassify(map_layout(&target, divisions));
    });
    Map::from_parts(target, payload)
}

fn transform_map_permutation<D: TupleSpec, R: TupleSpec, A: TupleSpec, B: TupleSpec>(
    source: Map<D, R>,
    target: MapSpace<A, B>,
    order: Vec<usize>,
) -> Map<A, B> {
    let (_, mut payload) = source.handle.into_parts();
    payload.make_mut().map_pieces(|piece| {
        let divisions = piece.layout().division_count();
        piece.permute_ordinary(&order, map_layout(&target, divisions));
    });
    Map::from_parts(target, payload)
}

fn transform_map_projection<D: TupleSpec, R: TupleSpec, A: TupleSpec, B: TupleSpec>(
    source: Map<D, R>,
    target: MapSpace<A, B>,
    order: Vec<usize>,
    projected: usize,
) -> Map<A, B> {
    let (_, mut payload) = source.handle.into_parts();
    payload.make_mut().map_pieces(|piece| {
        let divisions = piece.layout().division_count() + projected;
        piece.project_ordinary_to_divs(&order, projected, map_layout(&target, divisions));
    });
    Map::from_parts(target, payload)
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

fn basic_plain_is_single_valued(data: &BasicRelationData) -> bool {
    let output = data.layout().output();
    (0..output.len()).all(|pos| output_defining_equality_exists(data, pos))
}

fn output_defining_equality_exists(data: &BasicRelationData, pos: usize) -> bool {
    let output = data.layout().output();
    let column = output.start + pos;
    for row in data.equalities().data().chunks(data.equalities().cols()) {
        if row[column].is_zero()
            || row[column + 1..output.end]
                .iter()
                .any(|coefficient| !coefficient.is_zero())
        {
            continue;
        }
        let involving = row[data.layout().divisions()]
            .iter()
            .enumerate()
            .filter(|(div, coefficient)| {
                !coefficient.is_zero()
                    && division_may_involve_output(
                        data,
                        *div,
                        &mut vec![false; data.layout().division_count()],
                    )
            })
            .collect::<Vec<_>>();
        if involving.is_empty() {
            return true;
        }
        if row[column].cmp_abs(&Integer::one()) != Ordering::Equal || involving.len() != 1 {
            continue;
        }
        let (_, modulus) = involving[0];
        if find_modulo_constraint_pair(data, pos, modulus) {
            return true;
        }
    }
    false
}

fn find_modulo_constraint_pair(data: &BasicRelationData, pos: usize, modulus: &Integer) -> bool {
    let output = data.layout().output();
    let column = output.start + pos;
    let inequality_table = data.inequalities();
    let rows = inequality_table
        .data()
        .chunks(inequality_table.cols())
        .collect::<Vec<_>>();
    for (index, first) in rows.iter().enumerate() {
        if first[column].cmp_abs(&Integer::one()) != Ordering::Equal
            || first[column + 1..output.end]
                .iter()
                .any(|coefficient| !coefficient.is_zero())
            || first[data.layout().divisions()]
                .iter()
                .enumerate()
                .any(|(div, coefficient)| {
                    !coefficient.is_zero()
                        && division_may_involve_output(
                            data,
                            div,
                            &mut vec![false; data.layout().division_count()],
                        )
                })
        {
            continue;
        }
        for second in &rows[index + 1..] {
            if second[column].cmp_abs(&Integer::one()) != Ordering::Equal
                || !first[1..].iter().zip(&second[1..]).all(|(left, right)| {
                    let mut sum = left.clone();
                    sum.add_assign(right);
                    sum.is_zero()
                })
            {
                continue;
            }
            let mut constant_sum = first[0].clone();
            constant_sum.add_assign(&second[0]);
            if constant_sum.cmp_abs(modulus) == Ordering::Less {
                return true;
            }
        }
    }
    false
}

fn division_may_involve_output(data: &BasicRelationData, div: usize, active: &mut [bool]) -> bool {
    let row = data.divisions().row(div);
    if row[0].is_zero() || active[div] {
        return true;
    }
    let output = data.layout().output();
    if row[output.start + 1..output.end + 1]
        .iter()
        .any(|value| !value.is_zero())
    {
        return true;
    }
    active[div] = true;
    let result = row[data.layout().divisions().start + 1..data.layout().divisions().end + 1]
        .iter()
        .enumerate()
        .any(|(dependency, coefficient)| {
            !coefficient.is_zero() && division_may_involve_output(data, dependency, active)
        });
    active[div] = false;
    result
}

fn project_basic_to_domain(space: &Space, data: &mut BasicRelationData) {
    let params = space.dim(SpaceDim::Param);
    let input = space.dim(SpaceDim::In);
    let output = space.dim(SpaceDim::Out);
    let old_divisions = data.layout().division_count();
    let order = (0..params + input + output).collect::<Vec<_>>();
    data.project_ordinary_to_divs(
        &order,
        output,
        CoefficientLayout::set(params, input, old_divisions + output),
    );
}

fn project_basic_to_range(space: &Space, data: &mut BasicRelationData) {
    let params = space.dim(SpaceDim::Param);
    let input = space.dim(SpaceDim::In);
    let output = space.dim(SpaceDim::Out);
    let old_divisions = data.layout().division_count();
    let order = (0..params)
        .chain(params + input..params + input + output)
        .chain(params..params + input)
        .collect::<Vec<_>>();
    data.project_ordinary_to_divs(
        &order,
        input,
        CoefficientLayout::set(params, output, old_divisions + input),
    );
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

fn assert_compatible_map_spaces<D: TupleSpec, R: TupleSpec>(
    left: &MapSpace<D, R>,
    right: &MapSpace<D, R>,
) {
    assert!(
        left.as_space().ctx().same_context(right.as_space().ctx()),
        "maps belong to different Contexts"
    );
    assert!(left == right, "maps have incompatible spaces");
}

pub(crate) fn map_layout<D: TupleSpec, R: TupleSpec>(
    space: &MapSpace<D, R>,
    divisions: usize,
) -> CoefficientLayout {
    CoefficientLayout::map(
        space.as_space().dim(SpaceDim::Param),
        space.as_space().dim(SpaceDim::In),
        space.as_space().dim(SpaceDim::Out),
        divisions,
    )
}

fn validate_basic_map<D: TupleSpec, R: TupleSpec>(
    space: &MapSpace<D, R>,
    data: &BasicRelationData,
) {
    assert_eq!(
        data.layout().parameter_count(),
        space.as_space().dim(SpaceDim::Param)
    );
    assert_eq!(
        data.layout().input_or_set_count(),
        space.as_space().dim(SpaceDim::In)
    );
    assert_eq!(
        data.layout().output_count(),
        space.as_space().dim(SpaceDim::Out)
    );
}

fn validate_map<D: TupleSpec, R: TupleSpec>(space: &MapSpace<D, R>, data: &RelationData) {
    for piece in data.pieces() {
        validate_basic_map(space, piece.get());
    }
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use super::*;
    use crate::BasicSetDim;
    use crate::low_level::{IntMat, MapMatrixOrder};
    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    assert_not_impl_any!(BasicMap<Dyn, Dyn>: Send, Sync, PartialEq);
    assert_not_impl_any!(Map<Dyn, Dyn>: Send, Sync, PartialEq);

    fn assert_same_matrix(left: &IntMat, right: &IntMat) {
        assert_eq!((left.rows(), left.cols()), (right.rows(), right.cols()));
        for row in 0..left.rows() {
            for col in 0..left.cols() {
                assert_eq!(left.element(row, col), right.element(row, col));
            }
        }
    }

    #[test]
    fn map_matrix_reverse_domain_range_and_cow_cycles_preserve_constraints() {
        let context = Context::new();
        let basic = BasicMap::parse(
            &context,
            "[n] -> { A[i] -> B[j] : j = floor((i + n)/2) and i >= 0 }",
        )
        .unwrap();
        let allocations = measure(|| {
            let _ = black_box(basic.clone());
        });
        assert_eq!(allocations.count_total, 0);
        let order = MapMatrixOrder::new(3, 0, 4, 1, 2);
        let equalities = basic.equalities_matrix(order);
        let inequalities = basic.inequalities_matrix(order);
        let rebuilt = BasicMap::from_constraint_matrices(
            basic.space().clone(),
            equalities.clone(),
            inequalities.clone(),
            order,
        );
        assert_same_matrix(&rebuilt.equalities_matrix(order), &equalities);
        assert_same_matrix(&rebuilt.inequalities_matrix(order), &inequalities);

        let shared = basic.clone();
        assert!(basic.handle.same_payload_allocation(&shared.handle));
        let changed = shared.fix(BasicMapDim::Out, 0, 9);
        assert!(!basic.handle.same_payload_allocation(&changed.handle));
        assert_eq!(basic.constraints().len() + 1, changed.constraints().len());

        let reversed = basic.clone().reverse().reverse();
        assert_eq!(basic.to_string(), reversed.to_string());
        let domain = basic.clone().domain();
        let range = basic.range();
        assert_eq!(domain.dim(BasicSetDim::Set), 1);
        assert_eq!(range.dim(BasicSetDim::Set), 1);
        assert_eq!(domain.constraints().len(), 2);
        assert_eq!(range.constraints().len(), 2);
        assert!(Map::parse(&context, &Map::from(reversed).to_string()).is_ok());
    }

    #[test]
    fn functional_flags_products_floor_division_and_parameter_alignment_are_exact() {
        let context = Context::new();
        let identity = Map::parse(&context, "{ A[i] -> A[j] : j = i }").unwrap();
        let allocations = measure(|| {
            let _ = black_box(identity.clone());
        });
        assert_eq!(allocations.count_total, 0);
        assert!(identity.plain_is_single_valued());
        assert!(identity.plain_is_injective());
        assert!(Map::empty(identity.space().clone()).plain_is_single_valued());
        assert!(
            Map::parse(&context, "{ [i] -> [o] : o mod 3 = i and 0 <= o <= 2 }")
                .unwrap()
                .plain_is_single_valued()
        );
        let two_pieces = identity
            .clone()
            .union(Map::parse(&context, "{ A[i] -> A[j] : j = i + 1 }").unwrap());
        assert!(!two_pieces.plain_is_single_valued());
        assert!(!two_pieces.plain_is_injective());

        let divided = identity.clone().floor_div(3);
        let divided_roundtrip = Map::parse(&context, &divided.to_string()).unwrap();
        assert!(divided.plain_is_equal(&divided_roundtrip));

        let product = identity.clone().product(identity.clone());
        assert_eq!(product.dim(MapDim::In), 2);
        assert_eq!(product.dim(MapDim::Out), 2);
        assert!(product.is_product());
        let domain_product = identity.clone().domain_product(identity.clone());
        assert_eq!(domain_product.dim(MapDim::In), 2);
        assert_eq!(domain_product.dim(MapDim::Out), 1);
        let range_product = identity.clone().range_product(identity);
        assert_eq!(range_product.dim(MapDim::In), 1);
        assert_eq!(range_product.dim(MapDim::Out), 2);

        let left = Map::parse(&context, "[n] -> { A[i] -> B[j] : j = i + n }").unwrap();
        let right = Map::parse(&context, "[m] -> { A[i] -> B[j] : j = i + m }").unwrap();
        let union = left.union(right);
        assert_eq!(union.dim(MapDim::Param), 2);
        assert_eq!(union.dim_name(MapDim::Param, 0), Some("m"));
        assert_eq!(union.dim_name(MapDim::Param, 1), Some("n"));
    }

    #[test]
    fn plain_fixed_and_basic_conversion_follow_c_syntactic_rules() {
        let context = Context::new();
        let non_integral =
            BasicMap::parse(&context, "{ [i] -> [o] : 2o = 1 }").expect("valid basic map syntax");
        assert!(
            non_integral
                .plain_fixed_value(BasicMapDim::Out, 0)
                .is_none()
        );

        let empty_basic = BasicMap::empty(non_integral.space().clone());
        let empty: Map = empty_basic.into();
        assert!(empty.handle.payload().pieces().is_empty());
        assert!(empty.plain_is_empty());
        assert!(empty.plain_is_single_valued());
    }
}
