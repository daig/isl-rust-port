use crate::ctx::{CancelScope, Context, Parse, ParseError};
use crate::formula::CompareOp;
use crate::native_relation::RelationData;
use crate::relation::{
    MapCore, SetCore, TupleShape, align_params, assert_same_set_space, format_set,
    format_union_sets, map_space, normalize_range, parse_sets, set_space,
};
use crate::space::{SetDim, SetSpace};
use crate::tuple::{Dyn, Pair, TupleSpec};
use crate::{
    Aff, BasicMap, Id, IntoVal, Map, MultiAff, MultiId, MultiPwAff, MultiVal, PwAff, PwMultiAff,
    Space, SpaceDim, UnionMap, UnionPwMultiAff, Val,
};
use rug::Integer;
use rug::ops::DivRounding;
use std::collections::BTreeSet;
use std::fmt;
use std::hash::{Hash, Hasher};

use std::marker::PhantomData;
use std::ops::{BitAnd, BitOr, RangeBounds, Sub};
use std::rc::Rc;

#[must_use]
pub struct Set<S: TupleSpec = Dyn> {
    ctx: Context,
    pub(crate) core: Rc<SetCore>,
    marker: PhantomData<S>,
}

impl<S: TupleSpec> Clone for Set<S> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            core: self.core.clone(),
            marker: PhantomData,
        }
    }
}

impl<S: TupleSpec> Set<S> {
    pub(crate) fn from_core(ctx: Context, core: SetCore) -> Self {
        Self {
            ctx,
            core: Rc::new(core),
            marker: PhantomData,
        }
    }

    pub(crate) fn from_shared<T: TupleSpec>(other: Set<T>) -> Self {
        Self {
            ctx: other.ctx,
            core: other.core,
            marker: PhantomData,
        }
    }

    pub fn empty(space: SetSpace<S>) -> Self {
        Self::from_space(space, false)
    }

    pub fn universe(space: SetSpace<S>) -> Self {
        Self::from_space(space, true)
    }

    fn from_space(space: SetSpace<S>, universe: bool) -> Self {
        let raw = space.into_space();
        let ctx = raw.ctx().clone();
        let params = (0..raw.dim(crate::SpaceDim::Param))
            .map(|index| {
                raw.dim_name(crate::SpaceDim::Param, index)
                    .map(ToOwned::to_owned)
                    .unwrap_or_else(|| format!("p{index}"))
            })
            .collect();
        let tuple = TupleShape::Flat {
            name: raw
                .tuple_name(crate::SpaceTuple::Set)
                .map(ToOwned::to_owned),
            arity: raw.dim(crate::SpaceDim::Set),
        };
        let relation = if universe {
            RelationData::universe(raw)
        } else {
            RelationData::empty(raw)
        };
        Self::from_core(
            ctx,
            SetCore {
                params,
                tuple,
                relation,
            },
        )
    }

    fn native_with_params(&self, params: &[String]) -> RelationData {
        self.core.relation.clone().align_parameters(
            &self.core.params,
            params,
            set_space(&self.ctx, params, &self.core.tuple),
        )
    }

    fn native(&self) -> RelationData {
        self.core.relation.clone()
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn space(&self) -> Space {
        set_space(&self.ctx, &self.core.params, &self.core.tuple)
    }

    pub fn dim(&self, dim: SetDim) -> usize {
        match dim {
            SetDim::Param => self.core.params.len(),
            SetDim::Set => self.core.tuple.arity(),
        }
    }

    pub fn total_dim(&self) -> usize {
        self.core.params.len() + self.core.tuple.arity()
    }
    pub fn has_equal_space(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self.core.params == other.core.params && self.core.tuple == other.core.tuple
    }

    pub fn stable_hash(&self) -> u64 {
        let mut state = std::collections::hash_map::DefaultHasher::new();
        self.to_string().hash(&mut state);
        state.finish()
    }

    pub fn erase(self) -> Set<Dyn> {
        Set::from_shared(self)
    }

    pub fn assume_role<R: 'static>(self) -> Set<crate::Role<R>> {
        Set::from_shared(self)
    }

    pub fn widen_roles(self) -> Set<S::Weakened> {
        Set::from_shared(self)
    }
    pub fn tuple_dim(&self) -> usize {
        self.core.tuple.arity()
    }

    pub fn is_wrapping(&self) -> bool {
        matches!(self.core.tuple, TupleShape::Pair(_, _))
    }

    pub fn flatten(mut self) -> Set<S::Weakened> {
        let arity = self.core.tuple.arity();
        Rc::make_mut(&mut self.core).tuple = TupleShape::Flat { name: None, arity };
        Set::from_shared(self)
    }

    pub fn is_singleton(&self) -> bool {
        self.sample_point()
            .is_some_and(|point| self.is_equal(&point.to_set()))
    }

    pub fn involves_locals(&self) -> bool {
        self.core.relation.involves_locals()
    }
    pub fn is_bounded(&self) -> bool {
        (0..self.tuple_dim()).all(|position| {
            self.core
                .relation
                .coordinate_is_bounded(self.core.params.len() + position)
        })
    }

    pub fn dim_has_lower_bound(&self, position: usize) -> bool {
        assert!(
            position < self.tuple_dim(),
            "set dimension position out of bounds"
        );
        self.core
            .relation
            .coordinate_has_bound(self.core.params.len() + position, true)
    }

    pub fn dim_has_upper_bound(&self, position: usize) -> bool {
        assert!(
            position < self.tuple_dim(),
            "set dimension position out of bounds"
        );
        self.core
            .relation
            .coordinate_has_bound(self.core.params.len() + position, false)
    }

    pub fn dim_is_bounded(&self, position: usize) -> bool {
        self.dim_has_lower_bound(position) && self.dim_has_upper_bound(position)
    }

    pub fn is_box(&self) -> bool {
        self.simple_fixed_box_hull()
            .map(|bounds| {
                let mut box_set = Set::from_core(
                    self.ctx.clone(),
                    SetCore {
                        params: self.core.params.clone(),
                        tuple: self.core.tuple.clone(),
                        relation: RelationData::universe(self.space()),
                    },
                );
                for (position, (offset, size)) in bounds.offset.iter().zip(&bounds.size).enumerate()
                {
                    box_set = box_set
                        .lower_bound(SetDim::Set, position, offset.clone())
                        .upper_bound(
                            SetDim::Set,
                            position,
                            offset.clone().add(size.clone()).sub(Val::one(&self.ctx)),
                        );
                }
                self.is_equal(&box_set)
            })
            .unwrap_or(false)
    }

    pub fn from_basic_set(set: BasicSet<S>) -> Self {
        set.to_set()
    }

    pub fn from_point(point: Point<S>) -> Self {
        point.to_set()
    }

    pub fn union(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert_same_set_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        let relation = self
            .native_with_params(&params)
            .union(other.native_with_params(&params));
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = relation;
        self
    }

    pub fn intersect(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert_same_set_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        let relation = self
            .native_with_params(&params)
            .intersect(other.native_with_params(&params));
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = relation;
        self
    }

    pub fn subtract(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert_same_set_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        let relation = self
            .native_with_params(&params)
            .subtract(other.native_with_params(&params));
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = relation;
        self
    }

    pub fn complement(mut self) -> Self {
        let relation = self.core.relation.clone().complement();
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        assert_same_set_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        self.native_with_params(&params)
            .is_subset(&other.native_with_params(&params))
    }

    pub fn is_strict_subset(&self, other: &Self) -> bool {
        self.is_subset(other) && !other.is_subset(self)
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        assert_same_set_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        self.native_with_params(&params)
            .is_equal(&other.native_with_params(&params))
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        assert_same_set_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        self.native_with_params(&params)
            .is_disjoint(&other.native_with_params(&params))
    }

    pub fn is_empty(&self) -> bool {
        self.native().is_empty()
    }

    pub fn is_universe(&self) -> bool {
        let native = self.native();
        native.is_equal(&RelationData::universe(native.space().clone()))
    }

    pub fn coalesce(mut self) -> Self {
        let relation = self.core.relation.clone().coalesce();
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn detect_equalities(mut self) -> Self {
        let relation = self.core.relation.clone().detect_equalities();
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn remove_redundancies(mut self) -> Self {
        let relation = self.core.relation.clone().remove_redundancies();
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }
    pub fn union_disjoint(self, other: Self) -> Self {
        assert!(self.is_disjoint(&other), "union_disjoint operands overlap");
        self.union(other)
    }

    pub fn compute_divs(mut self) -> Self {
        let relation = self.core.relation.clone().compute_divisions();
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn gist(mut self, context: &Self) -> Self {
        self.ctx.assert_same(&context.ctx);
        assert_same_set_space(&self.core, &context.core);
        let params = align_params(&self.core.params, &context.core.params);
        let relation = self
            .native_with_params(&params)
            .gist(&context.native_with_params(&params));
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = relation;
        self
    }
    pub fn intersect_params(self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        assert_eq!(
            params.tuple_dim(),
            0,
            "parameter context must have a zero-dimensional tuple"
        );
        let aligned = align_params(&self.core.params, &params.core.params);
        let space = set_space(&self.ctx, &aligned, &self.core.tuple);
        let left = self.native_with_params(&aligned);
        let parameter_space = set_space(
            &self.ctx,
            &aligned,
            &TupleShape::Flat {
                name: None,
                arity: 0,
            },
        );
        let parameter_relation = params
            .core
            .relation
            .clone()
            .align_parameters(&params.core.params, &aligned, parameter_space)
            .remap_visible(space, &(0..aligned.len()).collect::<Vec<_>>());
        let mut result = self;
        let core = Rc::make_mut(&mut result.core);
        core.params = aligned;
        core.relation = left.intersect(parameter_relation);
        result
    }

    pub fn gist_params(self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        assert_eq!(
            params.tuple_dim(),
            0,
            "parameter context must have a zero-dimensional tuple"
        );
        let aligned = align_params(&self.core.params, &params.core.params);
        let space = set_space(&self.ctx, &aligned, &self.core.tuple);
        let left = self.native_with_params(&aligned);
        let parameter_space = set_space(
            &self.ctx,
            &aligned,
            &TupleShape::Flat {
                name: None,
                arity: 0,
            },
        );
        let parameter_relation = params
            .core
            .relation
            .clone()
            .align_parameters(&params.core.params, &aligned, parameter_space)
            .remap_visible(space, &(0..aligned.len()).collect::<Vec<_>>());
        let mut result = self;
        let core = Rc::make_mut(&mut result.core);
        core.params = aligned;
        core.relation = left.gist(&parameter_relation);
        result
    }

    pub fn project_out_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let range = normalize_range(range, self.core.params.len());
        let relation =
            self.core
                .relation
                .clone()
                .project_out(SpaceDim::Param, range.start, range.len());
        let core = Rc::make_mut(&mut self.core);
        core.params.drain(range);
        core.relation = relation;
        self
    }
    pub fn project_out_all_params(self) -> Self {
        self.project_out_params(..)
    }

    pub fn project_out_param_id(self, id: &Id) -> Self {
        self.ctx.assert_same(id.ctx());
        let position = self
            .core
            .params
            .iter()
            .position(|name| name == id.name())
            .unwrap_or_else(|| panic!("unknown parameter id {}", id.name()));
        self.project_out_params(position..=position)
    }

    pub fn project_out_param_ids(self, ids: impl IntoIterator<Item = Id>) -> Self {
        let names = ids
            .into_iter()
            .map(|id| {
                self.ctx.assert_same(id.ctx());
                id.name().to_owned()
            })
            .collect::<BTreeSet<_>>();
        let mut positions = self
            .core
            .params
            .iter()
            .enumerate()
            .filter_map(|(position, name)| names.contains(name).then_some(position))
            .collect::<Vec<_>>();
        assert_eq!(
            positions.len(),
            names.len(),
            "at least one parameter id is absent"
        );
        positions.sort_unstable_by(|left, right| right.cmp(left));
        positions.into_iter().fold(self, |set, position| {
            set.project_out_params(position..=position)
        })
    }

    pub fn drop_unused_params(mut self) -> Self {
        let mut unused = (0..self.core.params.len())
            .filter(|&position| !self.core.relation.involves_dims(position, 1))
            .collect::<Vec<_>>();
        unused.reverse();
        for position in unused {
            self = self.project_out_params(position..=position);
        }
        self
    }

    pub fn project_out_set(mut self, range: impl RangeBounds<usize>) -> Set<S::Weakened> {
        let range = normalize_range(range, self.core.tuple.arity());
        let relation =
            self.core
                .relation
                .clone()
                .project_out(SpaceDim::Set, range.start, range.len());
        let core = Rc::make_mut(&mut self.core);
        core.relation = relation;
        core.tuple = core.tuple.remove_flat_dims(range);
        Set::from_shared(self)
    }
    pub fn add_set_dims(mut self, count: usize) -> Set<S::Weakened> {
        if count != 0 {
            let position = self.tuple_dim();
            let relation = self
                .core
                .relation
                .clone()
                .insert_dims(SpaceDim::Set, position, count);
            let core = Rc::make_mut(&mut self.core);
            core.relation = relation;
            core.tuple = TupleShape::Flat {
                name: None,
                arity: position + count,
            };
        }
        Set::from_shared(self)
    }

    pub fn insert_set_dims(mut self, position: usize, count: usize) -> Set<S::Weakened> {
        assert!(
            position <= self.tuple_dim(),
            "set dimension position out of bounds"
        );
        if count != 0 {
            let relation = self
                .core
                .relation
                .clone()
                .insert_dims(SpaceDim::Set, position, count);
            let core = Rc::make_mut(&mut self.core);
            core.relation = relation;
            core.tuple = TupleShape::Flat {
                name: None,
                arity: core.tuple.arity() + count,
            };
        }
        Set::from_shared(self)
    }

    pub fn eliminate(mut self, dim: SetDim, range: impl RangeBounds<usize>) -> Self {
        let (dim, range) = match dim {
            SetDim::Param => (
                SpaceDim::Param,
                normalize_range(range, self.core.params.len()),
            ),
            SetDim::Set => (SpaceDim::Set, normalize_range(range, self.tuple_dim())),
        };
        let relation = self
            .core
            .relation
            .clone()
            .eliminate_dims(dim, range.start, range.len());
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
        match dim {
            SetDim::Param => {
                let range = normalize_range(range, self.core.params.len());
                self.core.relation.involves_dims(range.start, range.len())
            }
            SetDim::Set => {
                let range = normalize_range(range, self.tuple_dim());
                self.core
                    .relation
                    .involves_dims(self.core.params.len() + range.start, range.len())
            }
        }
    }

    pub fn params(self) -> Set<Dyn> {
        let relation = self
            .core
            .relation
            .clone()
            .project_out(SpaceDim::Set, 0, self.tuple_dim());
        Set::from_core(
            self.ctx,
            SetCore {
                params: self.core.params.clone(),
                tuple: TupleShape::Flat {
                    name: None,
                    arity: 0,
                },
                relation,
            },
        )
    }

    pub fn fix(mut self, dim: SetDim, position: usize, value: impl IntoVal) -> Self {
        let integer = value
            .into_val(&self.ctx)
            .as_integer()
            .unwrap_or_else(|| panic!("set dimensions can only be fixed to integers"));
        let variable = match dim {
            SetDim::Param => {
                assert!(
                    position < self.core.params.len(),
                    "parameter position out of bounds"
                );
                position
            }
            SetDim::Set => {
                assert!(
                    position < self.core.tuple.arity(),
                    "set dimension position out of bounds"
                );
                self.core.params.len() + position
            }
        };
        let mut equality = vec![Integer::from(0); 1 + self.core.relation.space().total_dim()];
        equality[0] = -integer;
        equality[1 + variable] = Integer::from(1);
        let relation = self.core.relation.clone().add_equality(equality);
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }
    pub fn equate(
        mut self,
        left_dim: SetDim,
        left_position: usize,
        right_dim: SetDim,
        right_position: usize,
    ) -> Self {
        let variable = |dim, position| match dim {
            SetDim::Param => {
                assert!(
                    position < self.core.params.len(),
                    "parameter position out of bounds"
                );
                position
            }
            SetDim::Set => {
                assert!(
                    position < self.tuple_dim(),
                    "set dimension position out of bounds"
                );
                self.core.params.len() + position
            }
        };
        let mut equality = vec![Integer::from(0); 1 + self.core.relation.space().total_dim()];
        equality[1 + variable(left_dim, left_position)] = Integer::from(1);
        equality[1 + variable(right_dim, right_position)] -= 1;
        let relation = self.core.relation.clone().add_equality(equality);
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn lower_bound(mut self, dim: SetDim, position: usize, value: impl IntoVal) -> Self {
        self.add_bound(dim, position, value.into_val(&self.ctx), CompareOp::Ge);
        self
    }

    pub fn upper_bound(mut self, dim: SetDim, position: usize, value: impl IntoVal) -> Self {
        self.add_bound(dim, position, value.into_val(&self.ctx), CompareOp::Le);
        self
    }
    pub fn lower_bound_multi_val(mut self, lower: &MultiVal<S>) -> Self {
        self.ctx.assert_same(lower.ctx());
        assert_eq!(
            self.tuple_dim(),
            lower.len(),
            "bound arity does not match set tuple"
        );
        for (position, value) in lower.iter().enumerate() {
            self = self.lower_bound(SetDim::Set, position, value.clone());
        }
        self
    }

    pub fn upper_bound_multi_val(mut self, upper: &MultiVal<S>) -> Self {
        self.ctx.assert_same(upper.ctx());
        assert_eq!(
            self.tuple_dim(),
            upper.len(),
            "bound arity does not match set tuple"
        );
        for (position, value) in upper.iter().enumerate() {
            self = self.upper_bound(SetDim::Set, position, value.clone());
        }
        self
    }

    fn add_bound(&mut self, dim: SetDim, position: usize, value: Val, op: CompareOp) {
        let integer = value
            .as_integer()
            .unwrap_or_else(|| panic!("set bounds must be integers"));
        let variable = match dim {
            SetDim::Param => {
                assert!(
                    position < self.core.params.len(),
                    "parameter position out of bounds"
                );
                position
            }
            SetDim::Set => {
                assert!(
                    position < self.core.tuple.arity(),
                    "set dimension position out of bounds"
                );
                self.core.params.len() + position
            }
        };
        let mut inequality = vec![Integer::from(0); 1 + self.core.relation.space().total_dim()];
        match op {
            CompareOp::Ge => {
                inequality[0] = -integer;
                inequality[1 + variable] = Integer::from(1);
            }
            CompareOp::Le => {
                inequality[0] = integer;
                inequality[1 + variable] = Integer::from(-1);
            }
            _ => unreachable!("set bound requires an inequality"),
        }
        let relation = self.core.relation.clone().add_inequality(inequality);
        Rc::make_mut(&mut self.core).relation = relation;
    }

    pub fn lexmin(mut self) -> Self {
        let positions = (0..self.core.tuple.arity())
            .map(|position| self.core.params.len() + position)
            .collect::<Vec<_>>();
        let relation =
            self.core
                .relation
                .clone()
                .lex_extreme(&positions, self.core.params.len(), true);
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }
    pub fn min_val(&self, objective: &Aff<S>) -> Val {
        objective
            .clone()
            .to_pw_aff()
            .intersect_domain(self.clone())
            .min_val()
    }

    pub fn max_val(&self, objective: &Aff<S>) -> Val {
        objective
            .clone()
            .to_pw_aff()
            .intersect_domain(self.clone())
            .max_val()
    }

    pub fn dim_min_val(&self, position: usize) -> Val {
        assert!(
            position < self.core.tuple.arity(),
            "set dimension position out of bounds"
        );
        let local = crate::LocalSpace::new(self.space());
        self.min_val(&Aff::var_on_domain(local, crate::AffCoeffDim::In, position))
    }

    pub fn dim_max_val(&self, position: usize) -> Val {
        assert!(
            position < self.core.tuple.arity(),
            "set dimension position out of bounds"
        );
        let local = crate::LocalSpace::new(self.space());
        self.max_val(&Aff::var_on_domain(local, crate::AffCoeffDim::In, position))
    }

    pub fn lexmax(mut self) -> Self {
        let positions = (0..self.core.tuple.arity())
            .map(|position| self.core.params.len() + position)
            .collect::<Vec<_>>();
        let relation =
            self.core
                .relation
                .clone()
                .lex_extreme(&positions, self.core.params.len(), false);
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn sample_point(&self) -> Option<Point<S>> {
        let values = self.native().sample()?;
        let parameter_count = self.core.params.len();
        Some(Point {
            ctx: self.ctx.clone(),
            parameter_names: self.core.params.clone(),
            tuple: self.core.tuple.clone(),
            parameters: values[..parameter_count]
                .iter()
                .cloned()
                .map(|value| Val::from_integer(&self.ctx, value))
                .collect(),
            coordinates: values[parameter_count..]
                .iter()
                .cloned()
                .map(|value| Val::from_integer(&self.ctx, value))
                .collect(),
            marker: PhantomData,
        })
    }

    pub fn count(&self) -> Val {
        Val::from_integer(&self.ctx, self.native().count_points())
    }

    pub fn count_val(&self) -> Val {
        self.count()
    }

    pub fn points<'scope>(&self, scope: &'scope CancelScope<'scope>) -> PointIter<'scope, S> {
        let (relation, parameter_values, ranges) = finite_enumeration(&self.core)
            .expect("points() requires a bounded set with fixed parameters");
        let next_coordinates = ranges
            .iter()
            .all(|(lower, upper)| lower <= upper)
            .then(|| ranges.iter().map(|(lower, _)| lower.clone()).collect());
        let parameters = parameter_values
            .into_iter()
            .map(|value| Val::from_integer(&self.ctx, value))
            .collect();
        PointIter {
            parameter_names: self.core.params.clone(),
            parameters,
            tuple: self.core.tuple.clone(),
            ctx: self.ctx.clone(),
            relation,
            ranges,
            next_coordinates,
            scope,
            marker: PhantomData,
        }
    }
    pub fn try_for_each_point<'scope, E>(
        &self,
        scope: &'scope CancelScope<'scope>,
        mut visit: impl FnMut(Point<S>) -> Result<(), E>,
    ) -> Result<(), E> {
        for point in self.points(scope) {
            visit(point)?;
        }
        Ok(())
    }

    pub fn simple_fixed_box_hull(&self) -> Option<FixedBox<S>> {
        let (_, _, ranges) = finite_enumeration(&self.core)?;
        Some(FixedBox {
            ctx: self.ctx.clone(),
            params: self.core.params.clone(),
            tuple: self.core.tuple.clone(),
            offset: ranges
                .iter()
                .map(|(lower, _)| Val::from_integer(&self.ctx, lower.clone()))
                .collect(),
            size: ranges
                .iter()
                .map(|(lower, upper)| Val::from_integer(&self.ctx, upper.clone() - lower + 1))
                .collect(),
            marker: PhantomData,
        })
    }
    pub fn lattice_tile(&self) -> Option<FixedBox<S>> {
        let strides = (0..self.tuple_dim())
            .map(|position| self.stride(position))
            .collect::<Vec<_>>();
        Some(FixedBox {
            ctx: self.ctx.clone(),
            params: self.core.params.clone(),
            tuple: self.core.tuple.clone(),
            offset: strides.iter().map(|stride| stride.offset.clone()).collect(),
            size: strides.into_iter().map(|stride| stride.stride).collect(),
            marker: PhantomData,
        })
    }

    pub fn sample(&self) -> BasicSet<S> {
        let relation = self.core.relation.sample().map_or_else(
            || RelationData::empty(self.space()),
            |values| {
                let mut relation = RelationData::universe(self.space());
                for (position, value) in values.into_iter().enumerate() {
                    let mut equality =
                        vec![Integer::from(0); 1 + self.core.relation.space().total_dim()];
                    equality[0] = -value;
                    equality[1 + position] = Integer::from(1);
                    relation = relation.add_equality(equality);
                }
                relation
            },
        );
        let mut core = (*self.core).clone();
        core.relation = relation;
        BasicSet(Set::from_core(self.ctx.clone(), core))
    }

    pub fn fixed_values(&self) -> Option<MultiVal<S>> {
        let dimensions = self.core.relation.space().total_dim();
        let values = (0..self.tuple_dim())
            .map(|position| {
                let mut objective = vec![Integer::from(0); 1 + dimensions];
                objective[1 + self.core.params.len() + position] = Integer::from(1);
                match (
                    self.core.relation.optimize_integer_affine(&objective, true),
                    self.core
                        .relation
                        .optimize_integer_affine(&objective, false),
                ) {
                    (
                        crate::native_relation::AffineOptimum::Optimal(lower),
                        crate::native_relation::AffineOptimum::Optimal(upper),
                    ) if lower == upper && lower.denom() == &1 => {
                        Some(Val::from_integer(&self.ctx, lower.numer().clone()))
                    }
                    _ => None,
                }
            })
            .collect::<Option<Vec<_>>>()?;
        Some(MultiVal::from_values(&self.ctx, values))
    }

    pub fn stride(&self, position: usize) -> StrideInfo {
        assert!(
            position < self.tuple_dim(),
            "set dimension position out of bounds"
        );
        let (offset, stride) = self
            .native()
            .coordinate_stride(self.core.params.len() + position);
        StrideInfo {
            offset: Val::from_integer(&self.ctx, offset),
            stride: Val::from_integer(&self.ctx, stride),
        }
    }

    pub fn affine_hull(self) -> BasicSet<S> {
        let mut core = (*self.core).clone();
        core.relation = RelationData::from_basic(core.relation.affine_hull());
        BasicSet(Set::from_core(self.ctx, core))
    }

    pub fn simple_hull(self) -> BasicSet<S> {
        let mut core = (*self.core).clone();
        core.relation = RelationData::from_basic(core.relation.simple_hull());
        BasicSet(Set::from_core(self.ctx, core))
    }

    pub fn convex_hull(self) -> BasicSet<S> {
        if let Some(hull) = self.core.relation.convex_hull_polyhedra() {
            let mut core = (*self.core).clone();
            core.relation = RelationData::from_basic(hull);
            return BasicSet(Set::from_core(self.ctx, core));
        }
        self.simple_hull()
    }

    pub fn polyhedral_hull(self) -> BasicSet<S> {
        self.convex_hull()
    }

    pub fn flat_product<T: TupleSpec>(
        self,
        other: Set<T>,
    ) -> Set<<Pair<S, T> as TupleSpec>::Weakened> {
        self.product(other).flatten()
    }

    pub fn neg(mut self) -> Self {
        let params = self.core.params.len();
        let dimensions = self.tuple_dim();
        let lifted_space = Space::set(&self.ctx, params, 2 * dimensions);
        let mut visible_map = (0..params).collect::<Vec<_>>();
        visible_map.extend((0..dimensions).map(|position| params + dimensions + position));
        let mut relation = self
            .core
            .relation
            .clone()
            .remap_visible(lifted_space, &visible_map);
        for position in 0..dimensions {
            let mut equality = vec![Integer::from(0); 1 + params + 2 * dimensions];
            equality[1 + params + position] = Integer::from(1);
            equality[1 + params + dimensions + position] = Integer::from(1);
            relation = relation.add_equality(equality);
        }
        relation = relation.project_out(SpaceDim::Set, dimensions, dimensions);
        let target_space =
            crate::relation::set_space(&self.ctx, &self.core.params, &self.core.tuple);
        Rc::make_mut(&mut self.core).relation = relation.reset_space(target_space);
        self
    }

    pub fn sum(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert_same_set_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        let dimensions = self.tuple_dim();
        let parameter_count = params.len();
        let lifted_space = Space::set(&self.ctx, parameter_count, 3 * dimensions);
        let mut left_map = self
            .core
            .params
            .iter()
            .map(|name| {
                params
                    .iter()
                    .position(|parameter| parameter == name)
                    .unwrap()
            })
            .collect::<Vec<_>>();
        left_map.extend((0..dimensions).map(|position| parameter_count + dimensions + position));
        let mut right_map = other
            .core
            .params
            .iter()
            .map(|name| {
                params
                    .iter()
                    .position(|parameter| parameter == name)
                    .unwrap()
            })
            .collect::<Vec<_>>();
        right_map
            .extend((0..dimensions).map(|position| parameter_count + 2 * dimensions + position));
        let mut relation = self
            .core
            .relation
            .clone()
            .remap_visible(lifted_space.clone(), &left_map)
            .intersect(
                other
                    .core
                    .relation
                    .clone()
                    .remap_visible(lifted_space, &right_map),
            );
        for position in 0..dimensions {
            let mut equality = vec![Integer::from(0); 1 + parameter_count + 3 * dimensions];
            equality[1 + parameter_count + position] = Integer::from(1);
            equality[1 + parameter_count + dimensions + position] = Integer::from(-1);
            equality[1 + parameter_count + 2 * dimensions + position] = Integer::from(-1);
            relation = relation.add_equality(equality);
        }
        relation = relation.project_out(SpaceDim::Set, dimensions, 2 * dimensions);
        let target_space = crate::relation::set_space(&self.ctx, &params, &self.core.tuple);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = relation.reset_space(target_space);
        self
    }

    pub fn product<T: TupleSpec>(self, other: Set<T>) -> Set<Pair<S, T>> {
        self.ctx.assert_same(&other.ctx);
        let params = align_params(&self.core.params, &other.core.params);
        let left_space = crate::relation::set_space(&self.ctx, &params, &self.core.tuple);
        let right_space = crate::relation::set_space(&self.ctx, &params, &other.core.tuple);
        let relation = self
            .core
            .relation
            .clone()
            .align_parameters(&self.core.params, &params, left_space)
            .product(other.core.relation.clone().align_parameters(
                &other.core.params,
                &params,
                right_space,
            ));
        let tuple = TupleShape::pair(self.core.tuple.clone(), other.core.tuple.clone());
        let space = crate::relation::set_space(&self.ctx, &params, &tuple);
        Set::from_core(
            self.ctx,
            SetCore {
                params,
                tuple,
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn bind<T: TupleSpec>(self, tuple: MultiId<T>) -> Set<Dyn> {
        self.ctx.assert_same(tuple.ctx());
        assert_eq!(
            self.tuple_dim(),
            tuple.len(),
            "binding tuple arity does not match set"
        );
        let names = tuple
            .iter()
            .map(|id| {
                id.expect("binding tuple ids must be present")
                    .name()
                    .to_owned()
            })
            .collect::<Vec<_>>();
        let mut params = self
            .core
            .params
            .iter()
            .filter(|parameter| !names.contains(parameter))
            .cloned()
            .collect::<Vec<_>>();
        params.extend(names.iter().cloned());
        let target_tuple = TupleShape::Flat {
            name: None,
            arity: 0,
        };
        let target_space = crate::relation::set_space(&self.ctx, &params, &target_tuple);
        let mut visible_map = self
            .core
            .params
            .iter()
            .map(|name| {
                params
                    .iter()
                    .position(|parameter| parameter == name)
                    .unwrap()
            })
            .collect::<Vec<_>>();
        visible_map.extend(names.iter().map(|name| {
            params
                .iter()
                .position(|parameter| parameter == name)
                .unwrap()
        }));
        Set::from_core(
            self.ctx,
            SetCore {
                params,
                tuple: target_tuple,
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(target_space, &visible_map),
            },
        )
    }

    pub fn unbind_params<T: TupleSpec>(self, tuple: MultiId<T>) -> Set<T> {
        self.ctx.assert_same(tuple.ctx());
        assert_eq!(
            self.tuple_dim(),
            0,
            "unbind_params requires a parameter domain"
        );
        let names = tuple
            .iter()
            .map(|id| {
                id.expect("unbinding tuple ids must be present")
                    .name()
                    .to_owned()
            })
            .collect::<Vec<_>>();
        let params = self
            .core
            .params
            .iter()
            .filter(|parameter| !names.contains(parameter))
            .cloned()
            .collect::<Vec<_>>();
        let target_tuple = TupleShape::Flat {
            name: None,
            arity: names.len(),
        };
        let target_space = crate::relation::set_space(&self.ctx, &params, &target_tuple);
        let visible_map = self
            .core
            .params
            .iter()
            .map(|name| {
                params
                    .iter()
                    .position(|parameter| parameter == name)
                    .unwrap_or_else(|| {
                        params.len() + names.iter().position(|bound| bound == name).unwrap()
                    })
            })
            .collect::<Vec<_>>();
        Set::from_core(
            self.ctx,
            SetCore {
                params,
                tuple: target_tuple,
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(target_space, &visible_map),
            },
        )
    }

    pub fn unbind_params_insert_domain<D: TupleSpec>(self, domain: MultiId<D>) -> Map<D, S> {
        self.ctx.assert_same(domain.ctx());
        let names = domain
            .iter()
            .map(|id| {
                id.expect("unbinding domain ids must be present")
                    .name()
                    .to_owned()
            })
            .collect::<Vec<_>>();
        let params = self
            .core
            .params
            .iter()
            .filter(|parameter| !names.contains(parameter))
            .cloned()
            .collect::<Vec<_>>();
        let domain = TupleShape::Flat {
            name: None,
            arity: names.len(),
        };
        let space = map_space(&self.ctx, &params, &domain, &self.core.tuple);
        let mut visible_map = self
            .core
            .params
            .iter()
            .map(|name| {
                params
                    .iter()
                    .position(|parameter| parameter == name)
                    .unwrap_or_else(|| {
                        params.len() + names.iter().position(|bound| bound == name).unwrap()
                    })
            })
            .collect::<Vec<_>>();
        visible_map
            .extend((0..self.tuple_dim()).map(|position| params.len() + names.len() + position));
        Map::from_core(
            self.ctx,
            crate::relation::MapCore {
                params,
                domain,
                range: self.core.tuple.clone(),
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }

    pub fn pw_aff_on_domain_val(self, value: impl IntoVal) -> PwAff<S> {
        let affine = Aff::constant_on_domain(crate::LocalSpace::new(self.space()), value);
        affine.to_pw_aff().intersect_domain(self)
    }

    pub fn param_pw_aff_on_domain_id(self, id: &Id) -> PwAff<S> {
        self.ctx.assert_same(id.ctx());
        let position = self
            .core
            .params
            .iter()
            .position(|name| name == id.name())
            .unwrap_or_else(|| panic!("unknown parameter id {}", id.name()));
        let affine = Aff::var_on_domain(
            crate::LocalSpace::new(self.space()),
            crate::AffCoeffDim::Param,
            position,
        );
        affine.to_pw_aff().intersect_domain(self)
    }

    pub fn indicator_function(self) -> PwAff<S> {
        let space = self.space();
        let outside = self.clone().complement();
        let one = Aff::constant_on_domain(crate::LocalSpace::new(space.clone()), 1)
            .to_pw_aff()
            .intersect_domain(self);
        let zero = Aff::constant_on_domain(crate::LocalSpace::new(space), 0)
            .to_pw_aff()
            .intersect_domain(outside);
        one.union_add(zero)
    }

    pub fn pw_multi_aff_on_domain_multi_val<R: TupleSpec>(
        self,
        values: MultiVal<R>,
    ) -> PwMultiAff<S, R> {
        self.ctx.assert_same(values.ctx());
        let local_space = crate::LocalSpace::new(self.space());
        let expressions = values
            .iter()
            .cloned()
            .map(|value| Aff::constant_on_domain(local_space.clone(), value))
            .collect::<Vec<_>>();
        MultiAff::from_aff_list(expressions)
            .to_pw_multi_aff()
            .intersect_domain(self)
    }

    pub fn as_pw_multi_aff(self) -> Option<PwMultiAff<Dyn, S>> {
        let domain = TupleShape::Flat {
            name: None,
            arity: 0,
        };
        let space = map_space(&self.ctx, &self.core.params, &domain, &self.core.tuple);
        let map = Map::<Dyn, S>::from_core(
            self.ctx.clone(),
            MapCore {
                params: self.core.params.clone(),
                domain,
                range: self.core.tuple.clone(),
                relation: self.core.relation.clone().reset_space(space),
            },
        );
        map.as_pw_multi_aff()
    }

    pub fn lexmin_pw_multi_aff(self) -> Option<PwMultiAff<Dyn, S>> {
        self.lexmin().as_pw_multi_aff()
    }

    pub fn lexmax_pw_multi_aff(self) -> Option<PwMultiAff<Dyn, S>> {
        self.lexmax().as_pw_multi_aff()
    }

    pub fn min_multi_pw_aff(self) -> Option<MultiPwAff<Dyn, S>> {
        parametric_coordinate_extrema(&self, true)
    }

    pub fn max_multi_pw_aff(self) -> Option<MultiPwAff<Dyn, S>> {
        parametric_coordinate_extrema(&self, false)
    }

    pub fn preimage_multi_aff<D: TupleSpec>(self, transform: MultiAff<D, S>) -> Set<D> {
        transform.as_map().intersect_range(self).domain()
    }

    pub fn preimage_pw_multi_aff<D: TupleSpec>(self, transform: PwMultiAff<D, S>) -> Set<D> {
        transform.as_map().intersect_range(self).domain()
    }

    pub fn preimage_multi_pw_aff<D: TupleSpec>(self, transform: MultiPwAff<D, S>) -> Set<D> {
        transform.as_map().intersect_range(self).domain()
    }

    pub fn lower_bound_multi_pw_aff<D: TupleSpec>(self, lower: MultiPwAff<D, S>) -> Self {
        self.bound_multi_pw_aff(lower, CompareOp::Ge)
    }

    pub fn upper_bound_multi_pw_aff<D: TupleSpec>(self, upper: MultiPwAff<D, S>) -> Self {
        self.bound_multi_pw_aff(upper, CompareOp::Le)
    }

    fn bound_multi_pw_aff<D: TupleSpec>(
        mut self,
        bound: MultiPwAff<D, S>,
        operation: CompareOp,
    ) -> Self {
        let graph = bound.as_map();
        assert_eq!(
            graph.core.domain.arity(),
            0,
            "set bounds must only depend on parameters"
        );
        assert_eq!(
            graph.core.range, self.core.tuple,
            "bound range does not match set tuple"
        );
        let params = align_params(&self.core.params, &graph.core.params);
        let dimensions = self.tuple_dim();
        let temporary_tuple = TupleShape::Flat {
            name: None,
            arity: 2 * dimensions,
        };
        let temporary_space = set_space(&self.ctx, &params, &temporary_tuple);
        let self_space = set_space(&self.ctx, &params, &self.core.tuple);
        let mut set_map =
            self.core
                .relation
                .clone()
                .align_parameters(&self.core.params, &params, self_space);
        let mut set_visible = (0..params.len()).collect::<Vec<_>>();
        set_visible.extend((0..dimensions).map(|position| params.len() + position));
        set_map = set_map.remap_visible(temporary_space.clone(), &set_visible);
        let graph_space = map_space(&self.ctx, &params, &graph.core.domain, &graph.core.range);
        let graph_relation =
            graph
                .core
                .relation
                .clone()
                .align_parameters(&graph.core.params, &params, graph_space);
        let mut graph_visible = (0..params.len()).collect::<Vec<_>>();
        graph_visible.extend((0..dimensions).map(|position| params.len() + dimensions + position));
        let mut relation =
            set_map.intersect(graph_relation.remap_visible(temporary_space, &graph_visible));
        for position in 0..dimensions {
            let mut inequality = vec![Integer::from(0); 1 + params.len() + 2 * dimensions];
            let set_position = 1 + params.len() + position;
            let bound_position = set_position + dimensions;
            match operation {
                CompareOp::Ge => {
                    inequality[set_position] = Integer::from(1);
                    inequality[bound_position] = Integer::from(-1);
                }
                CompareOp::Le => {
                    inequality[set_position] = Integer::from(-1);
                    inequality[bound_position] = Integer::from(1);
                }
                _ => unreachable!("set bounds require an ordering comparison"),
            }
            relation = relation.add_inequality(inequality);
        }
        relation = relation.project_out(SpaceDim::Set, dimensions, dimensions);
        let target_space = set_space(&self.ctx, &params, &self.core.tuple);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = relation.reset_space(target_space);
        self
    }

    pub fn apply<T: TupleSpec>(self, map: Map<S, T>) -> Set<T> {
        map.intersect_domain(self).range()
    }

    pub fn identity(self) -> Map<S, S> {
        let parameters = self.core.params.len();
        let dimensions = self.tuple_dim();
        let space = map_space(
            &self.ctx,
            &self.core.params,
            &self.core.tuple,
            &self.core.tuple,
        );
        let mut visible_map = (0..parameters).collect::<Vec<_>>();
        visible_map.extend((0..dimensions).map(|position| parameters + position));
        let mut relation = self
            .core
            .relation
            .clone()
            .remap_visible(space, &visible_map);
        for position in 0..dimensions {
            let mut equality = vec![Integer::from(0); 1 + parameters + 2 * dimensions];
            equality[1 + parameters + position] = Integer::from(1);
            equality[1 + parameters + dimensions + position] = Integer::from(-1);
            relation = relation.add_equality(equality);
        }
        Map::from_core(
            self.ctx,
            crate::relation::MapCore {
                params: self.core.params.clone(),
                domain: self.core.tuple.clone(),
                range: self.core.tuple.clone(),
                relation,
            },
        )
    }

    pub fn translation(self) -> Map<S, S> {
        let parameters = self.core.params.len();
        let dimensions = self.tuple_dim();
        let lifted_space = Space::map(&self.ctx, parameters, dimensions, 2 * dimensions);
        let mut visible_map = (0..parameters).collect::<Vec<_>>();
        visible_map.extend((0..dimensions).map(|position| parameters + 2 * dimensions + position));
        let mut relation = self
            .core
            .relation
            .clone()
            .remap_visible(lifted_space, &visible_map);
        for position in 0..dimensions {
            let mut equality = vec![Integer::from(0); 1 + parameters + 3 * dimensions];
            equality[1 + parameters + position] = Integer::from(1);
            equality[1 + parameters + dimensions + position] = Integer::from(-1);
            equality[1 + parameters + 2 * dimensions + position] = Integer::from(1);
            relation = relation.add_equality(equality);
        }
        relation = relation.project_out(SpaceDim::Out, dimensions, dimensions);
        let space = map_space(
            &self.ctx,
            &self.core.params,
            &self.core.tuple,
            &self.core.tuple,
        );
        Map::from_core(
            self.ctx,
            crate::relation::MapCore {
                params: self.core.params.clone(),
                domain: self.core.tuple.clone(),
                range: self.core.tuple.clone(),
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn insert_domain<T: TupleSpec>(self, domain: SetSpace<T>) -> Map<T, S> {
        let raw = domain.into_space();
        self.ctx.assert_same(raw.ctx());
        assert_eq!(
            raw.dim(crate::SpaceDim::Param),
            self.core.params.len(),
            "parameter spaces do not match"
        );
        for (position, expected) in self.core.params.iter().enumerate() {
            let actual = raw
                .dim_name(crate::SpaceDim::Param, position)
                .map(ToOwned::to_owned)
                .unwrap_or_else(|| format!("p{position}"));
            assert_eq!(actual, *expected, "parameter spaces do not match");
        }
        let domain = TupleShape::Flat {
            name: raw
                .tuple_name(crate::SpaceTuple::Set)
                .map(ToOwned::to_owned),
            arity: raw.dim(crate::SpaceDim::Set),
        };
        let space = map_space(&self.ctx, &self.core.params, &domain, &self.core.tuple);
        let mut visible_map = (0..self.core.params.len()).collect::<Vec<_>>();
        visible_map.extend(
            (0..self.tuple_dim())
                .map(|position| self.core.params.len() + domain.arity() + position),
        );
        Map::from_core(
            self.ctx,
            crate::relation::MapCore {
                params: self.core.params.clone(),
                domain,
                range: self.core.tuple.clone(),
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }

    pub fn into_union(self) -> UnionSet<S> {
        UnionSet {
            ctx: self.ctx,
            cores: Rc::new(vec![(*self.core).clone()]),
            marker: PhantomData,
        }
    }
}
fn parametric_coordinate_extrema<S: TupleSpec>(
    set: &Set<S>,
    minimum: bool,
) -> Option<MultiPwAff<Dyn, S>> {
    if set.tuple_dim() == 0 {
        return Some(MultiPwAff::from_pw_multi_aff(
            set.clone().as_pw_multi_aff()?,
        ));
    }
    let mut components = Vec::with_capacity(set.tuple_dim());
    for selected in 0..set.tuple_dim() {
        let mut relation = set.core.relation.clone();
        for position in (0..set.tuple_dim()).rev() {
            if position != selected {
                relation = relation.project_out(SpaceDim::Set, position, 1);
            }
        }
        let tuple = TupleShape::Flat {
            name: None,
            arity: 1,
        };
        let space = set_space(&set.ctx, &set.core.params, &tuple);
        let coordinate = Set::<Dyn>::from_core(
            set.ctx.clone(),
            SetCore {
                params: set.core.params.clone(),
                tuple,
                relation: relation.reset_space(space),
            },
        );
        let extreme = if minimum {
            coordinate.lexmin()
        } else {
            coordinate.lexmax()
        };
        components.push(extreme.as_pw_multi_aff()?.at(0));
    }
    Some(MultiPwAff::from_pw_aff_components(
        &set.ctx,
        set.core.tuple.clone(),
        components,
    ))
}

fn finite_enumeration(
    core: &SetCore,
) -> Option<(RelationData, Vec<Integer>, Vec<(Integer, Integer)>)> {
    let dimensions = core.relation.space().total_dim();
    let mut bounds = Vec::with_capacity(dimensions);
    for position in 0..dimensions {
        let mut objective = vec![Integer::from(0); 1 + dimensions];
        objective[1 + position] = Integer::from(1);
        let lower = match core.relation.optimize_integer_affine(&objective, true) {
            crate::native_relation::AffineOptimum::Optimal(value) => {
                value.numer().clone().div_ceil(value.denom().clone())
            }
            crate::native_relation::AffineOptimum::Empty => Integer::from(1),
            crate::native_relation::AffineOptimum::Unbounded => return None,
        };
        let upper = match core.relation.optimize_integer_affine(&objective, false) {
            crate::native_relation::AffineOptimum::Optimal(value) => {
                value.numer().clone().div_floor(value.denom().clone())
            }
            crate::native_relation::AffineOptimum::Empty => Integer::from(0),
            crate::native_relation::AffineOptimum::Unbounded => return None,
        };
        bounds.push((lower, upper));
    }
    let parameter_values = bounds[..core.params.len()]
        .iter()
        .map(|(lower, upper)| (lower == upper).then(|| lower.clone()))
        .collect::<Option<Vec<_>>>()?;
    Some((
        core.relation.clone(),
        parameter_values,
        bounds[core.params.len()..].to_vec(),
    ))
}

impl<S: TupleSpec> Set<S> {
    pub fn basic_sets(&self) -> impl ExactSizeIterator<Item = BasicSet<S>> + '_ {
        self.core.relation.parts().iter().cloned().map(|part| {
            BasicSet(Set::from_core(
                self.ctx.clone(),
                SetCore {
                    params: self.core.params.clone(),
                    tuple: self.core.tuple.clone(),
                    relation: RelationData::from_basic(part),
                },
            ))
        })
    }
}

impl Set<Dyn> {
    pub fn try_exact<T: crate::TupleSchema>(
        self,
    ) -> Result<Set<crate::Exact<T>>, crate::TupleCheckError<Self>> {
        let space = self.space();
        if T::matches(&space, crate::SpaceTuple::Set) {
            Ok(Set::from_shared(self))
        } else {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(std::any::type_name::<T>()),
                actual_name: space
                    .tuple_name(crate::SpaceTuple::Set)
                    .map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(crate::SpaceTuple::Set),
            })
        }
    }
}

impl<R: 'static> Set<crate::Role<R>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<Set<crate::Fixed<R, N>>, crate::TupleCheckError<Self>> {
        let space = self.space();
        if space.tuple_dim(crate::SpaceTuple::Set) == N {
            Ok(Set::from_shared(self))
        } else {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(N),
                actual_name: space
                    .tuple_name(crate::SpaceTuple::Set)
                    .map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(crate::SpaceTuple::Set),
            })
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Set<Pair<D, R>> {
    pub fn unwrap(self) -> Map<D, R> {
        let core = Rc::unwrap_or_clone(self.core);
        let (domain, range) = match core.tuple {
            TupleShape::Pair(domain, range) => (*domain, *range),
            TupleShape::Flat { .. } => {
                unreachable!("Pair tuple specification must have a nested runtime tuple")
            }
        };
        let space = map_space(&self.ctx, &core.params, &domain, &range);
        Map::from_core(
            self.ctx,
            crate::relation::MapCore {
                params: core.params,
                domain,
                range,
                relation: core.relation.reset_space(space),
            },
        )
    }
}
impl<D: TupleSpec, R: TupleSpec> Set<Pair<D, R>> {
    pub fn wrapped_reverse(self) -> Set<Pair<R, D>> {
        self.unwrap().reverse().wrap()
    }
}

impl<S: TupleSpec> Parse for Set<S> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let sets = parse_sets(ctx, crate::formula::parse_document(source)?)?;
        if sets.len() != 1 {
            return Err(ParseError::new(0, "expected one homogeneous set space"));
        }
        let set = Set::from_core(ctx.clone(), sets.into_iter().next().unwrap());
        if !S::matches(&set.space(), crate::SpaceTuple::Set) {
            return Err(ParseError::new(
                0,
                format!("set tuple does not match {:?}", S::expectation()),
            ));
        }
        Ok(set)
    }
}

impl<S: TupleSpec> fmt::Display for Set<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_set(&self.core))
    }
}

impl<S: TupleSpec> fmt::Debug for Set<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_set(&self.core))
    }
}

impl<S: TupleSpec> BitOr for Set<S> {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl<S: TupleSpec> BitAnd for Set<S> {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self::Output {
        self.intersect(rhs)
    }
}

impl<S: TupleSpec> Sub for Set<S> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        self.subtract(rhs)
    }
}

#[must_use]
pub struct BasicSet<S: TupleSpec = Dyn>(pub(crate) Set<S>);

impl<S: TupleSpec> Clone for BasicSet<S> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<S: TupleSpec> BasicSet<S> {
    pub fn empty(space: SetSpace<S>) -> Self {
        Self(Set::empty(space))
    }

    pub fn universe(space: SetSpace<S>) -> Self {
        Self(Set::universe(space))
    }
    pub fn from_point(point: Point<S>) -> Self {
        Self(point.to_set())
    }

    pub fn to_set(self) -> Set<S> {
        self.0
    }

    pub fn ctx(&self) -> &Context {
        self.0.ctx()
    }

    pub fn space(&self) -> Space {
        self.0.space()
    }
    pub fn dim(&self, dim: SetDim) -> usize {
        self.0.dim(dim)
    }

    pub fn total_dim(&self) -> usize {
        self.0.total_dim()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.0.is_equal(&other.0)
    }
    pub fn is_subset(&self, other: &Self) -> bool {
        self.0.is_subset(&other.0)
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.0.is_disjoint(&other.0)
    }

    pub fn is_universe(&self) -> bool {
        self.0.is_universe()
    }

    pub fn is_bounded(&self) -> bool {
        self.0.is_bounded()
    }

    pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
        self.0.involves_dims(dim, range)
    }

    pub fn intersect(self, other: Self) -> Self {
        Self(self.0.intersect(other.0))
    }
    pub fn affine_hull(self) -> Self {
        self.0.affine_hull()
    }

    pub fn apply<T: TupleSpec>(self, map: BasicMap<S, T>) -> BasicSet<T> {
        BasicSet(self.0.apply(map.to_map()))
    }

    pub fn dim_max_val(&self, position: usize) -> Val {
        self.0.dim_max_val(position)
    }
    pub fn dim_min_val(&self, position: usize) -> Val {
        self.0.dim_min_val(position)
    }

    pub fn lower_bound(self, dim: SetDim, position: usize, value: impl IntoVal) -> Self {
        Self(self.0.lower_bound(dim, position, value))
    }

    pub fn upper_bound(self, dim: SetDim, position: usize, value: impl IntoVal) -> Self {
        Self(self.0.upper_bound(dim, position, value))
    }

    pub fn fix(self, dim: SetDim, position: usize, value: impl IntoVal) -> Self {
        Self(self.0.fix(dim, position, value))
    }

    pub fn flatten(self) -> BasicSet<S::Weakened> {
        BasicSet(self.0.flatten())
    }

    pub fn gist(self, context: Self) -> Self {
        Self(self.0.gist(&context.0))
    }

    pub fn intersect_params(self, params: BasicSet<Dyn>) -> Self {
        Self(self.0.intersect_params(params.to_set()))
    }

    pub fn is_wrapping(&self) -> bool {
        self.0.is_wrapping()
    }

    pub fn params(self) -> BasicSet<Dyn> {
        BasicSet(self.0.params())
    }

    pub fn sample(&self) -> Self {
        self.0.sample()
    }

    pub fn sample_point(&self) -> Option<Point<S>> {
        self.0.sample_point()
    }

    pub fn detect_equalities(self) -> Self {
        Self(self.0.detect_equalities())
    }
    pub fn compute_divs(self) -> Self {
        Self(self.0.compute_divs())
    }

    pub fn drop_unused_params(self) -> Self {
        Self(self.0.drop_unused_params())
    }

    pub fn remove_redundancies(self) -> Self {
        Self(self.0.remove_redundancies())
    }

    pub fn eliminate(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self {
        Self(self.0.eliminate(dim, range))
    }

    pub fn project_out_set(self, range: impl RangeBounds<usize>) -> BasicSet<S::Weakened> {
        BasicSet(self.0.project_out_set(range))
    }

    pub fn neg(self) -> Self {
        Self(self.0.neg())
    }

    pub fn flat_product<T: TupleSpec>(
        self,
        other: BasicSet<T>,
    ) -> BasicSet<<Pair<S, T> as TupleSpec>::Weakened> {
        BasicSet(self.0.flat_product(other.0))
    }

    pub fn add_constraint(mut self, constraint: crate::low_level::Constraint) -> Self {
        self.ctx().assert_same(constraint.ctx());
        assert_eq!(
            constraint.local_space().space(),
            &self.space(),
            "constraint local space does not match basic set space"
        );
        let (equality, row, divs) = constraint.into_native_row();
        let core = Rc::make_mut(&mut self.0.core);
        core.relation = core.relation.clone().add_constraint(equality, row, &divs);
        self
    }

    pub fn erase(self) -> BasicSet<Dyn> {
        BasicSet(self.0.erase())
    }

    pub fn assume_role<R: 'static>(self) -> BasicSet<crate::Role<R>> {
        BasicSet(self.0.assume_role())
    }

    pub fn widen_roles(self) -> BasicSet<S::Weakened> {
        BasicSet(self.0.widen_roles())
    }
}

impl BasicSet<Dyn> {
    pub fn try_exact<T: crate::TupleSchema>(
        self,
    ) -> Result<BasicSet<crate::Exact<T>>, crate::TupleCheckError<Self>> {
        match self.0.try_exact::<T>() {
            Ok(set) => Ok(BasicSet(set)),
            Err(error) => Err(crate::TupleCheckError {
                value: BasicSet(error.value),
                expected: error.expected,
                actual_name: error.actual_name,
                actual_arity: error.actual_arity,
            }),
        }
    }
}

impl<R: 'static> BasicSet<crate::Role<R>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<BasicSet<crate::Fixed<R, N>>, crate::TupleCheckError<Self>> {
        match self.0.try_fix_arity::<N>() {
            Ok(set) => Ok(BasicSet(set)),
            Err(error) => Err(crate::TupleCheckError {
                value: BasicSet(error.value),
                expected: error.expected,
                actual_name: error.actual_name,
                actual_arity: error.actual_arity,
            }),
        }
    }
}

impl<S: TupleSpec> Parse for BasicSet<S> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        Set::parse(ctx, source).map(Self)
    }
}

impl<S: TupleSpec> fmt::Display for BasicSet<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

impl<S: TupleSpec> fmt::Debug for BasicSet<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

#[must_use]
pub struct UnionSet<S: TupleSpec = Dyn> {
    pub(crate) ctx: Context,
    pub(crate) cores: Rc<Vec<SetCore>>,
    pub(crate) marker: PhantomData<S>,
}

impl<S: TupleSpec> Clone for UnionSet<S> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            cores: self.cores.clone(),
            marker: PhantomData,
        }
    }
}

impl<S: TupleSpec> UnionSet<S> {
    pub fn empty_in(ctx: &Context) -> Self {
        Self {
            ctx: ctx.clone(),
            cores: Rc::new(Vec::new()),
            marker: PhantomData,
        }
    }
    pub fn from_basic_set(set: BasicSet<S>) -> Self {
        set.to_set().into_union()
    }

    pub fn from_point(point: Point<S>) -> Self {
        point.to_set().into_union()
    }

    pub fn from_set(set: Set<S>) -> Self {
        set.into_union()
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }
    pub fn space(&self) -> Space {
        let params = self
            .cores
            .first()
            .map(|core| core.params.as_slice())
            .unwrap_or(&[]);
        params.iter().enumerate().fold(
            Space::params(&self.ctx, params.len()),
            |space, (position, name)| {
                space.set_dim_id(
                    crate::SpaceDim::Param,
                    position,
                    Id::new(&self.ctx, name.clone()),
                )
            },
        )
    }
    pub fn dim(&self, dim: SetDim) -> usize {
        match dim {
            SetDim::Param => self.cores.first().map_or(0, |core| core.params.len()),
            SetDim::Set => {
                let mut arities = self.cores.iter().map(|core| core.tuple.arity());
                let arity = arities.next().unwrap_or(0);
                assert!(
                    arities.all(|candidate| candidate == arity),
                    "set dimension is ambiguous across heterogeneous union spaces"
                );
                arity
            }
        }
    }

    pub fn contains(&self, space: SetSpace<S>) -> bool {
        self.ctx.assert_same(space.as_space().ctx());
        let probe = Set::empty(space);
        self.cores
            .iter()
            .any(|core| core.params == probe.core.params && core.tuple == probe.core.tuple)
    }

    pub fn stable_hash(&self) -> u64 {
        let mut state = std::collections::hash_map::DefaultHasher::new();
        self.to_string().hash(&mut state);
        state.finish()
    }

    pub fn isa_set(&self) -> bool {
        self.cores.len() == 1
    }

    pub fn as_set(self) -> Option<Set<S>> {
        (self.cores.len() == 1).then(|| {
            Set::from_core(
                self.ctx,
                self.cores.first().expect("checked one core").clone(),
            )
        })
    }

    pub fn extract_set(&self, space: SetSpace<S>) -> Set<S> {
        let empty = Set::empty(space);
        self.cores
            .iter()
            .find(|core| core.tuple == empty.core.tuple && core.params == empty.core.params)
            .cloned()
            .map(|core| Set::from_core(self.ctx.clone(), core))
            .unwrap_or(empty)
    }

    pub fn erase(self) -> UnionSet<Dyn> {
        UnionSet {
            ctx: self.ctx,
            cores: self.cores,
            marker: PhantomData,
        }
    }

    pub fn assume_role<R: 'static>(self) -> UnionSet<crate::Role<R>> {
        UnionSet {
            ctx: self.ctx,
            cores: self.cores,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> UnionSet<S::Weakened> {
        UnionSet {
            ctx: self.ctx,
            cores: self.cores,
            marker: PhantomData,
        }
    }
    pub fn universe(mut self) -> Self {
        for core in Rc::make_mut(&mut self.cores) {
            core.relation = RelationData::universe(core.relation.space().clone());
        }
        self
    }

    pub fn compute_divs(mut self) -> Self {
        for core in Rc::make_mut(&mut self.cores) {
            core.relation = core.relation.clone().compute_divisions();
        }
        self
    }

    pub fn detect_equalities(mut self) -> Self {
        for core in Rc::make_mut(&mut self.cores) {
            core.relation = core.relation.clone().detect_equalities();
        }
        self
    }

    pub fn drop_unused_params(mut self) -> Self {
        for core in Rc::make_mut(&mut self.cores) {
            for position in (0..core.params.len()).rev() {
                if !core.relation.involves_dims(position, 1) {
                    core.params.remove(position);
                    core.relation = core
                        .relation
                        .clone()
                        .project_out(SpaceDim::Param, position, 1);
                }
            }
        }
        self
    }

    pub fn project_out_all_params(mut self) -> Self {
        for core in Rc::make_mut(&mut self.cores) {
            let count = core.params.len();
            core.params.clear();
            core.relation = core.relation.clone().project_out(SpaceDim::Param, 0, count);
        }
        self
    }
    pub fn project_out_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let parameter_count = self.cores.first().map_or(0, |core| core.params.len());
        let range = normalize_range(range, parameter_count);
        for core in Rc::make_mut(&mut self.cores) {
            assert_eq!(
                core.params.len(),
                parameter_count,
                "union-set parameter spaces are not aligned"
            );
            core.params.drain(range.clone());
            core.relation =
                core.relation
                    .clone()
                    .project_out(SpaceDim::Param, range.start, range.len());
        }
        self
    }

    pub fn affine_hull(mut self) -> Self {
        let cores = self
            .cores
            .iter()
            .cloned()
            .map(|core| {
                Rc::unwrap_or_clone(
                    Set::<S>::from_core(self.ctx.clone(), core)
                        .affine_hull()
                        .0
                        .core,
                )
            })
            .collect();
        self.cores = Rc::new(cores);
        self
    }

    pub fn polyhedral_hull(mut self) -> Self {
        let cores = self
            .cores
            .iter()
            .cloned()
            .map(|core| {
                Rc::unwrap_or_clone(
                    Set::<S>::from_core(self.ctx.clone(), core)
                        .polyhedral_hull()
                        .0
                        .core,
                )
            })
            .collect();
        self.cores = Rc::new(cores);
        self
    }

    pub fn add_set(self, set: Set<S>) -> Self {
        self.union(set.into_union())
    }

    pub fn union(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        let cores = Rc::make_mut(&mut self.cores);
        for incoming in other.cores.iter() {
            if let Some(existing) = cores.iter_mut().find(|core| core.tuple == incoming.tuple) {
                let params = align_params(&existing.params, &incoming.params);
                let space = set_space(&self.ctx, &params, &existing.tuple);
                let left = existing.relation.clone().align_parameters(
                    &existing.params,
                    &params,
                    space.clone(),
                );
                let right =
                    incoming
                        .relation
                        .clone()
                        .align_parameters(&incoming.params, &params, space);
                existing.params = params;
                existing.relation = left.union(right);
            } else {
                cores.push(incoming.clone());
            }
        }
        self
    }

    pub fn intersect(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        let mut result = Vec::new();
        for left in self.cores.iter() {
            for right in other.cores.iter().filter(|right| right.tuple == left.tuple) {
                let params = align_params(&left.params, &right.params);
                let space = set_space(&self.ctx, &params, &left.tuple);
                result.push(SetCore {
                    params: params.clone(),
                    tuple: left.tuple.clone(),
                    relation: left
                        .relation
                        .clone()
                        .align_parameters(&left.params, &params, space.clone())
                        .intersect(right.relation.clone().align_parameters(
                            &right.params,
                            &params,
                            space,
                        )),
                });
            }
        }
        self.cores = Rc::new(result);
        self
    }
    pub fn intersect_params(mut self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        assert_eq!(
            params.tuple_dim(),
            0,
            "parameter context must have a zero-dimensional tuple"
        );
        for core in Rc::make_mut(&mut self.cores) {
            let aligned = align_params(&core.params, &params.core.params);
            let space = set_space(&self.ctx, &aligned, &core.tuple);
            let relation =
                core.relation
                    .clone()
                    .align_parameters(&core.params, &aligned, space.clone());
            let context = params
                .core
                .relation
                .clone()
                .align_parameters(
                    &params.core.params,
                    &aligned,
                    Space::params(&self.ctx, aligned.len()),
                )
                .remap_visible(space, &(0..aligned.len()).collect::<Vec<_>>());
            core.params = aligned;
            core.relation = relation.intersect(context);
        }
        self
    }

    pub fn gist_params(mut self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        assert_eq!(
            params.tuple_dim(),
            0,
            "parameter context must have a zero-dimensional tuple"
        );
        for core in Rc::make_mut(&mut self.cores) {
            let aligned = align_params(&core.params, &params.core.params);
            let space = set_space(&self.ctx, &aligned, &core.tuple);
            let context = params
                .core
                .relation
                .clone()
                .align_parameters(
                    &params.core.params,
                    &aligned,
                    Space::params(&self.ctx, aligned.len()),
                )
                .remap_visible(space.clone(), &(0..aligned.len()).collect::<Vec<_>>());
            core.relation = core
                .relation
                .clone()
                .align_parameters(&core.params, &aligned, space)
                .gist(&context);
            core.params = aligned;
        }
        self
    }

    pub fn gist(mut self, context: &Self) -> Self {
        self.ctx.assert_same(&context.ctx);
        for core in Rc::make_mut(&mut self.cores) {
            if let Some(other) = context.cores.iter().find(|other| other.tuple == core.tuple) {
                let params = align_params(&core.params, &other.params);
                let space = set_space(&self.ctx, &params, &core.tuple);
                core.relation =
                    core.relation
                        .clone()
                        .align_parameters(&core.params, &params, space.clone())
                        .gist(&other.relation.clone().align_parameters(
                            &other.params,
                            &params,
                            space,
                        ));
                core.params = params;
            }
        }
        self
    }

    pub fn subtract(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        let mut result = Vec::new();
        for left in self.cores.iter() {
            let mut params = left.params.clone();
            for right in other.cores.iter().filter(|right| right.tuple == left.tuple) {
                params = align_params(&params, &right.params);
            }
            let space = set_space(&self.ctx, &params, &left.tuple);
            let mut relation =
                left.relation
                    .clone()
                    .align_parameters(&left.params, &params, space.clone());
            for right in other.cores.iter().filter(|right| right.tuple == left.tuple) {
                relation = relation.subtract(right.relation.clone().align_parameters(
                    &right.params,
                    &params,
                    space.clone(),
                ));
            }
            result.push(SetCore {
                params,
                tuple: left.tuple.clone(),
                relation,
            });
        }
        self.cores = Rc::new(result);
        self
    }

    pub fn is_empty(&self) -> bool {
        self.cores.iter().all(|core| core.relation.is_empty())
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self.is_subset(other) && other.is_subset(self)
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        self.cores.iter().all(|left| {
            let mut params = left.params.clone();
            for right in other.cores.iter().filter(|right| right.tuple == left.tuple) {
                params = align_params(&params, &right.params);
            }
            let space = set_space(&self.ctx, &params, &left.tuple);
            let right = other
                .cores
                .iter()
                .filter(|right| right.tuple == left.tuple)
                .map(|right| {
                    right
                        .relation
                        .clone()
                        .align_parameters(&right.params, &params, space.clone())
                })
                .fold(RelationData::empty(space.clone()), RelationData::union);
            left.relation
                .clone()
                .align_parameters(&left.params, &params, space)
                .is_subset(&right)
        })
    }
    pub fn is_strict_subset(&self, other: &Self) -> bool {
        self.is_subset(other) && !other.is_subset(self)
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.clone().intersect(other.clone()).is_empty()
    }

    pub fn lexmin(mut self) -> Self {
        let cores = self
            .cores
            .iter()
            .cloned()
            .map(|core| (*Set::<S>::from_core(self.ctx.clone(), core).lexmin().core).clone())
            .collect();
        self.cores = Rc::new(cores);
        self
    }

    pub fn lexmax(mut self) -> Self {
        let cores = self
            .cores
            .iter()
            .cloned()
            .map(|core| (*Set::<S>::from_core(self.ctx.clone(), core).lexmax().core).clone())
            .collect();
        self.cores = Rc::new(cores);
        self
    }

    pub fn product<T: TupleSpec>(self, other: UnionSet<T>) -> UnionSet<Pair<S, T>> {
        self.ctx.assert_same(&other.ctx);
        let mut result: Option<UnionSet<Pair<S, T>>> = None;
        for left in self.cores.iter() {
            for right in other.cores.iter() {
                let product = Set::<S>::from_core(self.ctx.clone(), left.clone())
                    .product(Set::<T>::from_core(self.ctx.clone(), right.clone()))
                    .into_union();
                result = Some(match result {
                    Some(existing) => existing.union(product),
                    None => product,
                });
            }
        }
        result.unwrap_or_else(|| UnionSet {
            ctx: self.ctx,
            cores: Rc::new(Vec::new()),
            marker: PhantomData,
        })
    }

    pub fn coalesce(mut self) -> Self {
        let mut cores = Vec::<SetCore>::new();
        for mut core in self.cores.iter().cloned() {
            core.relation = core.relation.coalesce();
            if core.relation.is_empty() {
                continue;
            }
            if let Some(existing) = cores
                .iter_mut()
                .find(|existing| existing.tuple == core.tuple)
            {
                let params = align_params(&existing.params, &core.params);
                let space = set_space(&self.ctx, &params, &core.tuple);
                existing.relation = existing
                    .relation
                    .clone()
                    .align_parameters(&existing.params, &params, space.clone())
                    .union(core.relation.align_parameters(&core.params, &params, space))
                    .coalesce();
                existing.params = params;
            } else {
                cores.push(core);
            }
        }
        self.cores = Rc::new(cores);
        self
    }
    pub fn remove_redundancies(self) -> Self {
        self.coalesce()
    }

    pub fn simple_hull(self) -> Option<BasicSet<S>> {
        self.as_set().map(Set::simple_hull)
    }

    pub fn apply<T: TupleSpec>(self, map: UnionMap<S, T>) -> UnionSet<T> {
        map.intersect_domain(self).range()
    }

    pub fn identity(self) -> UnionMap<S, S> {
        let cores = self
            .cores
            .iter()
            .cloned()
            .map(|core| {
                Rc::unwrap_or_clone(Set::<S>::from_core(self.ctx.clone(), core).identity().core)
            })
            .collect();
        UnionMap::from_cores(self.ctx, cores)
    }

    pub fn preimage_multi_aff<D: TupleSpec>(self, transform: MultiAff<D, S>) -> UnionSet<D> {
        let graph = Map::<D, S>::parse(&self.ctx, &transform.to_string())
            .expect("a native MultiAff display must parse as its graph")
            .into_union();
        graph.intersect_range(self).domain()
    }

    pub fn preimage_pw_multi_aff<D: TupleSpec>(self, transform: PwMultiAff<D, S>) -> UnionSet<D> {
        let graph = Map::<D, S>::parse(&self.ctx, &transform.to_string())
            .expect("a native PwMultiAff display must parse as its graph")
            .into_union();
        graph.intersect_range(self).domain()
    }

    pub fn preimage_union_pw_multi_aff<D: TupleSpec>(
        self,
        transform: UnionPwMultiAff<D, S>,
    ) -> UnionSet<D> {
        let graph = UnionMap::<D, S>::parse(&self.ctx, &transform.to_string())
            .expect("a native UnionPwMultiAff display must parse as its graph");
        graph.intersect_range(self).domain()
    }

    pub fn sample_point(&self) -> Option<Point<S>> {
        self.iter().find_map(|set| set.sample_point())
    }

    pub fn try_for_each_point<'scope, E>(
        &self,
        scope: &'scope CancelScope<'scope>,
        mut visit: impl FnMut(Point<S>) -> Result<(), E>,
    ) -> Result<(), E> {
        for set in self.iter() {
            set.try_for_each_point(scope, &mut visit)?;
        }
        Ok(())
    }

    pub fn params(&self) -> Set<Dyn> {
        self.iter()
            .map(Set::params)
            .reduce(Set::union)
            .unwrap_or_else(|| {
                let tuple = TupleShape::Flat {
                    name: None,
                    arity: 0,
                };
                let space = set_space(&self.ctx, &[], &tuple);
                Set::from_core(
                    self.ctx.clone(),
                    SetCore {
                        params: Vec::new(),
                        tuple,
                        relation: RelationData::empty(space),
                    },
                )
            })
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Set<S>> + '_ {
        self.cores
            .iter()
            .cloned()
            .map(|core| Set::from_core(self.ctx.clone(), core))
    }
    pub fn sets(&self) -> impl ExactSizeIterator<Item = Set<S>> + '_ {
        self.iter()
    }
}

impl<D: TupleSpec, R: TupleSpec> UnionSet<Pair<D, R>> {
    pub fn unwrap(self) -> UnionMap<D, R> {
        let cores = self
            .cores
            .iter()
            .cloned()
            .map(|core| {
                Rc::unwrap_or_clone(
                    Set::<Pair<D, R>>::from_core(self.ctx.clone(), core)
                        .unwrap()
                        .core,
                )
            })
            .collect();
        UnionMap::from_cores(self.ctx, cores)
    }
}

impl UnionSet<Dyn> {
    pub fn try_exact<T: crate::TupleSchema>(
        self,
    ) -> Result<UnionSet<crate::Exact<T>>, crate::TupleCheckError<Self>> {
        let mismatch = self.cores.iter().find_map(|core| {
            let space = set_space(&self.ctx, &core.params, &core.tuple);
            (!T::matches(&space, crate::SpaceTuple::Set)).then(|| {
                (
                    space
                        .tuple_name(crate::SpaceTuple::Set)
                        .map(ToOwned::to_owned),
                    space.tuple_dim(crate::SpaceTuple::Set),
                )
            })
        });
        if let Some((actual_name, actual_arity)) = mismatch {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(std::any::type_name::<T>()),
                actual_name,
                actual_arity,
            })
        } else {
            Ok(UnionSet {
                ctx: self.ctx,
                cores: self.cores,
                marker: PhantomData,
            })
        }
    }
}

impl<R: 'static> UnionSet<crate::Role<R>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<UnionSet<crate::Fixed<R, N>>, crate::TupleCheckError<Self>> {
        let mismatch = self.cores.iter().find_map(|core| {
            let space = set_space(&self.ctx, &core.params, &core.tuple);
            (space.tuple_dim(crate::SpaceTuple::Set) != N).then(|| {
                (
                    space
                        .tuple_name(crate::SpaceTuple::Set)
                        .map(ToOwned::to_owned),
                    space.tuple_dim(crate::SpaceTuple::Set),
                )
            })
        });
        if let Some((actual_name, actual_arity)) = mismatch {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(N),
                actual_name,
                actual_arity,
            })
        } else {
            Ok(UnionSet {
                ctx: self.ctx,
                cores: self.cores,
                marker: PhantomData,
            })
        }
    }
}

impl<S: TupleSpec> Parse for UnionSet<S> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let cores = parse_sets(ctx, crate::formula::parse_document(source)?)?;
        if cores.iter().any(|core| {
            !S::matches(
                &set_space(ctx, &core.params, &core.tuple),
                crate::SpaceTuple::Set,
            )
        }) {
            return Err(ParseError::new(
                0,
                format!("union set tuple does not match {:?}", S::expectation()),
            ));
        }
        Ok(Self {
            ctx: ctx.clone(),
            cores: Rc::new(cores),
            marker: PhantomData,
        })
    }
}

impl<S: TupleSpec> fmt::Display for UnionSet<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_union_sets(&self.cores))
    }
}

impl<S: TupleSpec> fmt::Debug for UnionSet<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_union_sets(&self.cores))
    }
}

impl<S: TupleSpec> BitOr for UnionSet<S> {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl<S: TupleSpec> BitAnd for UnionSet<S> {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self::Output {
        self.intersect(rhs)
    }
}

impl<S: TupleSpec> Sub for UnionSet<S> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        self.subtract(rhs)
    }
}

#[derive(Debug)]
#[must_use]
pub struct Point<S: TupleSpec = Dyn> {
    ctx: Context,
    parameter_names: Vec<String>,
    parameters: Vec<Val>,
    coordinates: Vec<Val>,
    tuple: TupleShape,
    marker: PhantomData<S>,
}
impl<S: TupleSpec> Clone for Point<S> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            parameter_names: self.parameter_names.clone(),
            parameters: self.parameters.clone(),
            coordinates: self.coordinates.clone(),
            tuple: self.tuple.clone(),
            marker: PhantomData,
        }
    }
}

impl<S: TupleSpec> Point<S> {
    pub fn zero(space: SetSpace<S>) -> Self {
        let raw = space.into_space();
        let ctx = raw.ctx().clone();
        let parameter_names = (0..raw.dim(crate::SpaceDim::Param))
            .map(|position| {
                raw.dim_name(crate::SpaceDim::Param, position)
                    .map(ToOwned::to_owned)
                    .unwrap_or_else(|| format!("p{position}"))
            })
            .collect::<Vec<_>>();
        let parameters = (0..parameter_names.len())
            .map(|_| Val::zero(&ctx))
            .collect();
        let coordinates = (0..raw.dim(crate::SpaceDim::Set))
            .map(|_| Val::zero(&ctx))
            .collect();
        Self {
            ctx,
            parameter_names,
            parameters,
            coordinates,
            tuple: TupleShape::Flat {
                name: raw
                    .tuple_name(crate::SpaceTuple::Set)
                    .map(ToOwned::to_owned),
                arity: raw.dim(crate::SpaceDim::Set),
            },
            marker: PhantomData,
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }
    pub fn space(&self) -> Space {
        set_space(&self.ctx, &self.parameter_names, &self.tuple)
    }

    pub fn multi_val(&self) -> MultiVal<S> {
        MultiVal::from_values(&self.ctx, self.coordinates.iter().cloned())
    }
    pub fn parameter(&self, position: usize) -> &Val {
        &self.parameters[position]
    }

    pub fn parameters(&self) -> impl ExactSizeIterator<Item = &Val> {
        self.parameters.iter()
    }

    pub fn coordinate(&self, position: usize) -> &Val {
        &self.coordinates[position]
    }

    pub fn coordinates(&self) -> impl ExactSizeIterator<Item = &Val> {
        self.coordinates.iter()
    }
    pub fn set_coordinate(mut self, dim: SetDim, position: usize, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        match dim {
            SetDim::Param => {
                let slot = self
                    .parameters
                    .get_mut(position)
                    .expect("parameter position out of bounds");
                *slot = value;
            }
            SetDim::Set => {
                let slot = self
                    .coordinates
                    .get_mut(position)
                    .expect("set position out of bounds");
                *slot = value;
            }
        }
        self
    }

    pub fn add_ui(self, dim: SetDim, position: usize, value: u64) -> Self {
        let current = match dim {
            SetDim::Param => self.parameter(position),
            SetDim::Set => self.coordinate(position),
        }
        .clone();
        let ctx = self.ctx.clone();
        self.set_coordinate(dim, position, current.add(value.into_val(&ctx)))
    }

    pub fn sub_ui(self, dim: SetDim, position: usize, value: u64) -> Self {
        let current = match dim {
            SetDim::Param => self.parameter(position),
            SetDim::Set => self.coordinate(position),
        }
        .clone();
        let ctx = self.ctx.clone();
        self.set_coordinate(dim, position, current.sub(value.into_val(&ctx)))
    }

    pub fn to_set(self) -> Set<S> {
        let space = set_space(&self.ctx, &self.parameter_names, &self.tuple);
        let mut relation = RelationData::universe(space);
        let values = self
            .parameters
            .iter()
            .chain(&self.coordinates)
            .map(|value| {
                value
                    .as_integer()
                    .expect("point coordinates must be finite integers")
            })
            .collect::<Vec<_>>();
        for (position, value) in values.into_iter().enumerate() {
            let mut equality =
                vec![Integer::from(0); 1 + self.parameter_names.len() + self.tuple.arity()];
            equality[0] = -value;
            equality[1 + position] = Integer::from(1);
            relation = relation.add_equality(equality);
        }
        Set::from_core(
            self.ctx,
            SetCore {
                params: self.parameter_names,
                tuple: self.tuple,
                relation,
            },
        )
    }
}
impl<S: TupleSpec> fmt::Display for Point<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.clone().to_set().fmt(formatter)
    }
}

pub struct PointIter<'scope, S: TupleSpec = Dyn> {
    ctx: Context,
    parameter_names: Vec<String>,
    parameters: Vec<Val>,
    tuple: TupleShape,
    relation: RelationData,
    ranges: Vec<(Integer, Integer)>,
    next_coordinates: Option<Vec<Integer>>,
    scope: &'scope CancelScope<'scope>,
    marker: PhantomData<S>,
}

impl<S: TupleSpec> PointIter<'_, S> {
    fn advance(&self, coordinates: &mut [Integer]) -> bool {
        for position in (0..coordinates.len()).rev() {
            if coordinates[position] < self.ranges[position].1 {
                coordinates[position] += 1;
                for (index, coordinate) in coordinates.iter_mut().enumerate().skip(position + 1) {
                    *coordinate = self.ranges[index].0.clone();
                }
                return true;
            }
        }
        false
    }
}

impl<'scope, S: TupleSpec> Iterator for PointIter<'scope, S> {
    type Item = Point<S>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(coordinates) = self.next_coordinates.take() {
            let mut following = coordinates.clone();
            if self.advance(&mut following) {
                self.next_coordinates = Some(following);
            }
            self.ctx.tick(1);
            self.scope.check();
            let values = self
                .parameters
                .iter()
                .map(|value| {
                    value
                        .as_integer()
                        .expect("point parameters must be finite integers")
                })
                .chain(coordinates.iter().cloned())
                .collect::<Vec<_>>();
            let mut candidate = self.relation.clone();
            for (position, value) in values.into_iter().enumerate() {
                let mut equality = vec![Integer::from(0); 1 + candidate.space().total_dim()];
                equality[0] = -value;
                equality[1 + position] = Integer::from(1);
                candidate = candidate.add_equality(equality);
            }
            if !candidate.is_empty() {
                return Some(Point {
                    ctx: self.ctx.clone(),
                    parameter_names: self.parameter_names.clone(),
                    parameters: self.parameters.clone(),
                    tuple: self.tuple.clone(),
                    coordinates: coordinates
                        .into_iter()
                        .map(|value| Val::from_integer(&self.ctx, value))
                        .collect(),
                    marker: PhantomData,
                });
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, None)
    }
}

#[derive(Clone, Debug)]
#[must_use]
pub struct FixedBox<S: TupleSpec = Dyn> {
    ctx: Context,
    params: Vec<String>,
    tuple: TupleShape,
    pub offset: Vec<Val>,
    pub size: Vec<Val>,
    marker: PhantomData<S>,
}

impl<S: TupleSpec> FixedBox<S> {
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn space(&self) -> Space {
        set_space(&self.ctx, &self.params, &self.tuple)
    }

    pub fn is_valid(&self) -> bool {
        self.offset.len() == self.size.len() && self.offset.iter().all(|value| !value.is_nan())
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self.params == other.params
            && self.tuple == other.tuple
            && self.offset == other.offset
            && self.size == other.size
    }
}

impl<S: TupleSpec> Parse for FixedBox<S> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        fn field_vector<'a>(source: &'a str, field: &str) -> Result<&'a str, ParseError> {
            let start = source
                .find(field)
                .ok_or_else(|| ParseError::new(0, format!("missing {field} field")))?;
            let line = source[start + field.len()..]
                .lines()
                .next()
                .unwrap_or_default();
            let open = line
                .rfind('[')
                .ok_or_else(|| ParseError::new(start, format!("missing '[' in {field}")))?;
            let close = line[open..]
                .find(']')
                .map(|position| open + position)
                .ok_or_else(|| ParseError::new(start, format!("missing ']' in {field}")))?;
            Ok(&line[open..=close])
        }

        let offset = MultiVal::<S>::parse(ctx, field_vector(source, "offset:")?)?;
        let size = MultiVal::<S>::parse(ctx, field_vector(source, "size:")?)?;
        if offset.len() != size.len() {
            return Err(ParseError::new(
                0,
                "fixed-box offset and size arities differ",
            ));
        }
        let arity = offset.len();
        Ok(Self {
            ctx: ctx.clone(),
            params: Vec::new(),
            tuple: TupleShape::Flat { name: None, arity },
            offset: offset.iter().cloned().collect(),
            size: size.iter().cloned().collect(),
            marker: PhantomData,
        })
    }
}

impl<S: TupleSpec> fmt::Display for FixedBox<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            formatter,
            "offset: [{}]",
            self.offset
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )?;
        write!(
            formatter,
            "size: [{}]",
            self.size
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

#[derive(Clone, Debug)]
#[must_use]
pub struct StrideInfo {
    pub offset: Val,
    pub stride: Val,
}
impl StrideInfo {
    pub fn ctx(&self) -> &Context {
        self.offset.ctx()
    }
}
