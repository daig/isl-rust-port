use crate::basic_map::BasicMapData;
use crate::ctx::{Context, Parse, ParseError};
use crate::formula::CompareOp;
use crate::native_relation::RelationData;
use crate::relation::{
    MapCore, SetCore, TupleShape, align_params, assert_same_map_space, format_map,
    format_union_maps, map_space, normalize_range, parse_maps,
};
use crate::tuple::{Anonymous, Dyn, Pair, TupleSpec};
use crate::{
    BasicSet, FixedBox, Id, MapDim, MapSpace, MultiAff, MultiId, MultiPwAff, MultiUnionPwAff,
    PwMultiAff, Set, Space, SpaceDim, UnionPwMultiAff, UnionSet, Val,
};
use rug::Integer;
use std::collections::{BTreeSet, BinaryHeap};
use std::fmt;
use std::marker::PhantomData;
use std::ops::{BitAnd, BitOr, RangeBounds, Sub};
use std::rc::Rc;

#[must_use]
pub struct Map<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    ctx: Context,
    pub(crate) core: Rc<MapCore>,
    marker: PhantomData<(D, R)>,
}

impl<D: TupleSpec, R: TupleSpec> Clone for Map<D, R> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            core: self.core.clone(),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Map<D, R> {
    pub(crate) fn from_core(ctx: Context, core: MapCore) -> Self {
        Self {
            ctx,
            core: Rc::new(core),
            marker: PhantomData,
        }
    }

    pub(crate) fn from_shared<D2: TupleSpec, R2: TupleSpec>(other: Map<D2, R2>) -> Self {
        Self {
            ctx: other.ctx,
            core: other.core,
            marker: PhantomData,
        }
    }

    pub fn empty(space: MapSpace<D, R>) -> Self {
        Self::from_space(space, false)
    }

    pub fn universe(space: MapSpace<D, R>) -> Self {
        Self::from_space(space, true)
    }

    fn from_space(space: MapSpace<D, R>, universe: bool) -> Self {
        let raw = space.into_space();
        let ctx = raw.ctx().clone();
        let params = (0..raw.dim(crate::SpaceDim::Param))
            .map(|index| {
                raw.dim_name(crate::SpaceDim::Param, index)
                    .map(ToOwned::to_owned)
                    .unwrap_or_else(|| format!("p{index}"))
            })
            .collect();
        let domain = TupleShape::Flat {
            name: raw.tuple_name(crate::SpaceTuple::In).map(ToOwned::to_owned),
            arity: raw.dim(crate::SpaceDim::In),
        };
        let range = TupleShape::Flat {
            name: raw
                .tuple_name(crate::SpaceTuple::Out)
                .map(ToOwned::to_owned),
            arity: raw.dim(crate::SpaceDim::Out),
        };
        let relation = if universe {
            RelationData::universe(raw)
        } else {
            RelationData::empty(raw)
        };
        Self::from_core(
            ctx,
            MapCore {
                params,
                domain,
                range,
                relation,
            },
        )
    }

    fn native_with_params(&self, params: &[String]) -> RelationData {
        self.core.relation.clone().align_parameters(
            &self.core.params,
            params,
            map_space(&self.ctx, params, &self.core.domain, &self.core.range),
        )
    }

    fn native(&self) -> RelationData {
        self.core.relation.clone()
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn space(&self) -> Space {
        map_space(
            &self.ctx,
            &self.core.params,
            &self.core.domain,
            &self.core.range,
        )
    }

    pub fn dim(&self, dim: MapDim) -> usize {
        match dim {
            MapDim::Param => self.core.params.len(),
            MapDim::In => self.core.domain.arity(),
            MapDim::Out => self.core.range.arity(),
        }
    }

    pub fn total_dim(&self) -> usize {
        self.core.params.len() + self.core.domain.arity() + self.core.range.arity()
    }

    pub fn domain_tuple_dim(&self) -> usize {
        self.core.domain.arity()
    }

    pub fn range_tuple_dim(&self) -> usize {
        self.core.range.arity()
    }

    pub fn domain_tuple_id(&self) -> Option<Id> {
        self.core
            .domain
            .tuple_name()
            .map(|name| Id::new(&self.ctx, name))
    }

    pub fn range_tuple_id(&self) -> Option<Id> {
        self.core
            .range
            .tuple_name()
            .map(|name| Id::new(&self.ctx, name))
    }

    pub fn has_domain_tuple_id(&self) -> bool {
        self.core.domain.tuple_name().is_some()
    }

    pub fn has_range_tuple_id(&self) -> bool {
        self.core.range.tuple_name().is_some()
    }

    pub fn set_domain_tuple_id(mut self, id: Id) -> Self {
        self.ctx.assert_same(id.ctx());
        let core = Rc::make_mut(&mut self.core);
        core.domain = renamed_flat_tuple(&core.domain, Some(id.name().to_owned()));
        self
    }

    pub fn set_range_tuple_id(mut self, id: Id) -> Self {
        self.ctx.assert_same(id.ctx());
        let core = Rc::make_mut(&mut self.core);
        core.range = renamed_flat_tuple(&core.range, Some(id.name().to_owned()));
        self
    }

    pub fn reset_domain_tuple_id(mut self) -> Self {
        let core = Rc::make_mut(&mut self.core);
        core.domain = renamed_flat_tuple(&core.domain, None);
        self
    }

    pub fn reset_range_tuple_id(mut self) -> Self {
        let core = Rc::make_mut(&mut self.core);
        core.range = renamed_flat_tuple(&core.range, None);
        self
    }

    pub fn erase(self) -> Map<Dyn, Dyn> {
        Map::from_shared(self)
    }

    pub fn widen_roles(self) -> Map<D::Weakened, R::Weakened> {
        Map::from_shared(self)
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(self) -> Map<crate::Role<D2>, crate::Role<R2>> {
        Map::from_shared(self)
    }

    pub fn union(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert_same_map_space(&self.core, &other.core);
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
        assert_same_map_space(&self.core, &other.core);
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
        assert_same_map_space(&self.core, &other.core);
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
        assert_same_map_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        self.native_with_params(&params)
            .is_subset(&other.native_with_params(&params))
    }

    pub fn is_strict_subset(&self, other: &Self) -> bool {
        self.is_subset(other) && !other.is_subset(self)
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        assert_same_map_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        self.native_with_params(&params)
            .is_equal(&other.native_with_params(&params))
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        assert_same_map_space(&self.core, &other.core);
        let params = align_params(&self.core.params, &other.core.params);
        self.native_with_params(&params)
            .is_disjoint(&other.native_with_params(&params))
    }

    pub fn is_empty(&self) -> bool {
        self.native().is_empty()
    }

    pub fn is_single_valued(&self) -> bool {
        self.core.relation.is_single_valued()
    }

    pub fn is_injective(&self) -> bool {
        map_is_single_valued(&self.clone().reverse().core)
    }

    pub fn is_bijective(&self) -> bool {
        self.is_single_valued() && self.is_injective()
    }

    pub fn n_basic_maps(&self) -> usize {
        self.native().parts().len()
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

    pub fn compute_divs(mut self) -> Self {
        let relation = self.core.relation.clone().compute_divisions();
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn gist(mut self, context: &Self) -> Self {
        self.ctx.assert_same(&context.ctx);
        assert_same_map_space(&self.core, &context.core);
        let params = align_params(&self.core.params, &context.core.params);
        let relation = self
            .native_with_params(&params)
            .gist(&context.native_with_params(&params));
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = relation;
        self
    }

    pub fn gist_domain(self, context: &Set<D>) -> Self {
        let context_map = self.clone().intersect_domain(context.clone());
        self.gist(&context_map)
    }

    pub fn gist_params(self, context: &Set<Dyn>) -> Self {
        self.clone().intersect_params(context.clone()).gist(&self)
    }

    pub fn intersect_params(self, context: Set<Dyn>) -> Self {
        self.ctx.assert_same(context.ctx());
        assert_eq!(
            context.core.tuple.arity(),
            0,
            "parameter set must be zero-dimensional"
        );
        let aligned = align_params(&self.core.params, &context.core.params);
        let space = map_space(&self.ctx, &aligned, &self.core.domain, &self.core.range);
        let left = self.native_with_params(&aligned);
        let parameter_space = crate::relation::set_space(
            &self.ctx,
            &aligned,
            &TupleShape::Flat {
                name: None,
                arity: 0,
            },
        );
        let parameter_relation = context
            .core
            .relation
            .clone()
            .align_parameters(&context.core.params, &aligned, parameter_space)
            .remap_visible(space, &(0..aligned.len()).collect::<Vec<_>>());
        let mut result = self;
        let core = Rc::make_mut(&mut result.core);
        core.params = aligned;
        core.relation = left.intersect(parameter_relation);
        result
    }

    pub fn params(&self) -> Set<Dyn> {
        let relation = self.core.relation.clone().domain().project_out(
            SpaceDim::Set,
            0,
            self.core.domain.arity(),
        );
        Set::from_core(
            self.ctx.clone(),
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

    pub fn domain(self) -> Set<D> {
        Set::from_core(
            self.ctx,
            SetCore {
                params: self.core.params.clone(),
                tuple: self.core.domain.clone(),
                relation: self.core.relation.clone().domain(),
            },
        )
    }

    pub fn range(self) -> Set<R> {
        Set::from_core(
            self.ctx,
            SetCore {
                params: self.core.params.clone(),
                tuple: self.core.range.clone(),
                relation: self.core.relation.clone().range(),
            },
        )
    }

    pub fn reverse(self) -> Map<R, D> {
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: self.core.range.clone(),
                range: self.core.domain.clone(),
                relation: self.core.relation.clone().reverse(),
            },
        )
    }

    pub fn apply_range<X: TupleSpec>(self, other: Map<R, X>) -> Map<D, X> {
        self.ctx.assert_same(&other.ctx);
        assert!(
            self.core.range == other.core.domain,
            "composition tuple spaces do not match"
        );
        let params = align_params(&self.core.params, &other.core.params);
        let relation = self
            .native_with_params(&params)
            .apply_range(other.native_with_params(&params));
        Map::from_core(
            self.ctx,
            MapCore {
                params,
                domain: self.core.domain.clone(),
                range: other.core.range.clone(),
                relation,
            },
        )
    }

    pub fn apply_domain<X: TupleSpec>(self, other: Map<D, X>) -> Map<X, R> {
        other.reverse().apply_range(self)
    }

    pub fn intersect_domain(mut self, domain: Set<D>) -> Self {
        self.ctx.assert_same(domain.ctx());
        assert!(
            self.core.domain == domain.core.tuple,
            "domain tuple spaces do not match"
        );
        let params = align_params(&self.core.params, &domain.core.params);
        let space = map_space(&self.ctx, &params, &self.core.domain, &self.core.range);
        let map = self.native_with_params(&params);
        let domain_space = crate::relation::set_space(&self.ctx, &params, &domain.core.tuple);
        let mut visible_map = (0..params.len()).collect::<Vec<_>>();
        visible_map.extend((0..domain.core.tuple.arity()).map(|position| params.len() + position));
        let domain = domain
            .core
            .relation
            .clone()
            .align_parameters(&domain.core.params, &params, domain_space)
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = map.intersect(domain);
        self
    }

    pub fn intersect_range(mut self, range: Set<R>) -> Self {
        self.ctx.assert_same(range.ctx());
        assert!(
            self.core.range == range.core.tuple,
            "range tuple spaces do not match"
        );
        let params = align_params(&self.core.params, &range.core.params);
        let space = map_space(&self.ctx, &params, &self.core.domain, &self.core.range);
        let map = self.native_with_params(&params);
        let range_space = crate::relation::set_space(&self.ctx, &params, &range.core.tuple);
        let mut visible_map = (0..params.len()).collect::<Vec<_>>();
        visible_map.extend(
            (0..range.core.tuple.arity())
                .map(|position| params.len() + self.core.domain.arity() + position),
        );
        let range = range
            .core
            .relation
            .clone()
            .align_parameters(&range.core.params, &params, range_space)
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = map.intersect(range);
        self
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
            .position(|parameter| parameter == id.name())
            .expect("parameter identifier is not present in map space");
        self.project_out_params(position..=position)
    }

    pub fn project_out_param_ids(self, ids: &[Id]) -> Self {
        let names = ids.iter().map(Id::name).collect::<BTreeSet<_>>();
        for id in ids {
            self.ctx.assert_same(id.ctx());
        }
        let mut result = self;
        for position in (0..result.core.params.len()).rev() {
            if names.contains(result.core.params[position].as_str()) {
                result = result.project_out_params(position..=position);
            }
        }
        result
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

    pub fn flatten(self) -> Map<Dyn, Dyn> {
        let domain = flattened_tuple(&self.core.domain);
        let range = flattened_tuple(&self.core.range);
        let space = map_space(&self.ctx, &self.core.params, &domain, &range);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain,
                range,
                relation: self.core.relation.clone().reset_space(space),
            },
        )
    }

    pub fn flatten_domain(self) -> Map<Dyn, R> {
        let domain = flattened_tuple(&self.core.domain);
        let space = map_space(&self.ctx, &self.core.params, &domain, &self.core.range);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain,
                range: self.core.range.clone(),
                relation: self.core.relation.clone().reset_space(space),
            },
        )
    }

    pub fn flatten_range(self) -> Map<D, Dyn> {
        let range = flattened_tuple(&self.core.range);
        let space = map_space(&self.ctx, &self.core.params, &self.core.domain, &range);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: self.core.domain.clone(),
                range,
                relation: self.core.relation.clone().reset_space(space),
            },
        )
    }

    pub fn project_out_domain(mut self, range: impl RangeBounds<usize>) -> Map<D::Weakened, R> {
        let range = normalize_range(range, self.core.domain.arity());
        let relation =
            self.core
                .relation
                .clone()
                .project_out(SpaceDim::In, range.start, range.len());
        let core = Rc::make_mut(&mut self.core);
        core.relation = relation;
        core.domain = core.domain.remove_flat_dims(range);
        Map::from_shared(self)
    }

    pub fn project_out_range(mut self, range: impl RangeBounds<usize>) -> Map<D, R::Weakened> {
        let range = normalize_range(range, self.core.range.arity());
        let relation =
            self.core
                .relation
                .clone()
                .project_out(SpaceDim::Out, range.start, range.len());
        let core = Rc::make_mut(&mut self.core);
        core.relation = relation;
        core.range = core.range.remove_flat_dims(range);
        Map::from_shared(self)
    }

    pub fn move_dims(
        self,
        dst_type: MapDim,
        dst_pos: usize,
        src_type: MapDim,
        src_pos: usize,
        count: usize,
    ) -> Map<Dyn, Dyn> {
        #[derive(Clone, Copy)]
        enum Dimension {
            In(usize),
            Out(usize),
        }

        assert!(
            matches!(src_type, MapDim::In | MapDim::Out)
                && matches!(dst_type, MapDim::In | MapDim::Out),
            "moving parameter dimensions is not supported"
        );
        let mut domain = (0..self.core.domain.arity())
            .map(Dimension::In)
            .collect::<Vec<_>>();
        let mut range = (0..self.core.range.arity())
            .map(Dimension::Out)
            .collect::<Vec<_>>();
        let source = match src_type {
            MapDim::In => &mut domain,
            MapDim::Out => &mut range,
            MapDim::Param => unreachable!(),
        };
        assert!(src_pos <= source.len() && count <= source.len() - src_pos);
        let moved = source.drain(src_pos..src_pos + count).collect::<Vec<_>>();
        let destination = match dst_type {
            MapDim::In => &mut domain,
            MapDim::Out => &mut range,
            MapDim::Param => unreachable!(),
        };
        assert!(dst_pos <= destination.len());
        destination.splice(dst_pos..dst_pos, moved);

        let params = self.core.params.len();
        let target_domain = resized_flat_tuple(&self.core.domain, domain.len());
        let target_range = resized_flat_tuple(&self.core.range, range.len());
        let target_space = map_space(&self.ctx, &self.core.params, &target_domain, &target_range);
        let mut visible_map = (0..params).collect::<Vec<_>>();
        for old in 0..self.core.domain.arity() {
            let target = domain
                .iter()
                .position(|dimension| matches!(dimension, Dimension::In(value) if *value == old))
                .map(|position| params + position)
                .or_else(|| {
                    range
                        .iter()
                        .position(
                            |dimension| matches!(dimension, Dimension::In(value) if *value == old),
                        )
                        .map(|position| params + domain.len() + position)
                })
                .expect("moved input dimension disappeared");
            visible_map.push(target);
        }
        for old in 0..self.core.range.arity() {
            let target = domain
                .iter()
                .position(|dimension| matches!(dimension, Dimension::Out(value) if *value == old))
                .map(|position| params + position)
                .or_else(|| {
                    range
                        .iter()
                        .position(
                            |dimension| matches!(dimension, Dimension::Out(value) if *value == old),
                        )
                        .map(|position| params + domain.len() + position)
                })
                .expect("moved output dimension disappeared");
            visible_map.push(target);
        }
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: target_domain,
                range: target_range,
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(target_space, &visible_map),
            },
        )
    }

    pub fn product<D2: TupleSpec, R2: TupleSpec>(
        self,
        other: Map<D2, R2>,
    ) -> Map<Pair<D, D2>, Pair<R, R2>> {
        self.ctx.assert_same(&other.ctx);
        let params = align_params(&self.core.params, &other.core.params);
        let relation = self
            .native_with_params(&params)
            .product(other.native_with_params(&params));
        Map::from_core(
            self.ctx,
            MapCore {
                params,
                domain: TupleShape::pair(self.core.domain.clone(), other.core.domain.clone()),
                range: TupleShape::pair(self.core.range.clone(), other.core.range.clone()),
                relation,
            },
        )
    }

    pub fn domain_product<D2: TupleSpec>(self, other: Map<D2, R>) -> Map<Pair<D, D2>, R> {
        self.ctx.assert_same(&other.ctx);
        assert!(
            self.core.range == other.core.range,
            "range tuple spaces do not match"
        );
        let params = align_params(&self.core.params, &other.core.params);
        let domain = TupleShape::pair(self.core.domain.clone(), other.core.domain.clone());
        let range = self.core.range.clone();
        let space = map_space(&self.ctx, &params, &domain, &range);
        let left_domain = self.core.domain.arity();
        let right_domain = other.core.domain.arity();
        let output = self.core.range.arity();
        let mut left_map = (0..params.len() + left_domain).collect::<Vec<_>>();
        left_map.extend(
            (0..output).map(|position| params.len() + left_domain + right_domain + position),
        );
        let mut right_map = (0..params.len()).collect::<Vec<_>>();
        right_map.extend((0..right_domain).map(|position| params.len() + left_domain + position));
        right_map.extend(
            (0..output).map(|position| params.len() + left_domain + right_domain + position),
        );
        let relation = self
            .native_with_params(&params)
            .remap_visible(space.clone(), &left_map)
            .intersect(
                other
                    .native_with_params(&params)
                    .remap_visible(space, &right_map),
            );
        Map::from_core(
            self.ctx,
            MapCore {
                params,
                domain,
                range,
                relation,
            },
        )
    }

    pub fn range_product<R2: TupleSpec>(self, other: Map<D, R2>) -> Map<D, Pair<R, R2>> {
        self.ctx.assert_same(&other.ctx);
        assert!(
            self.core.domain == other.core.domain,
            "domain tuple spaces do not match"
        );
        let params = align_params(&self.core.params, &other.core.params);
        let domain = self.core.domain.clone();
        let range = TupleShape::pair(self.core.range.clone(), other.core.range.clone());
        let space = map_space(&self.ctx, &params, &domain, &range);
        let inputs = self.core.domain.arity();
        let left_range = self.core.range.arity();
        let right_range = other.core.range.arity();
        let left_map = (0..params.len() + inputs + left_range).collect::<Vec<_>>();
        let mut right_map = (0..params.len() + inputs).collect::<Vec<_>>();
        right_map
            .extend((0..right_range).map(|position| params.len() + inputs + left_range + position));
        let relation = self
            .native_with_params(&params)
            .remap_visible(space.clone(), &left_map)
            .intersect(
                other
                    .native_with_params(&params)
                    .remap_visible(space, &right_map),
            );
        Map::from_core(
            self.ctx,
            MapCore {
                params,
                domain,
                range,
                relation,
            },
        )
    }

    pub fn bind_domain(self, tuple: &MultiId<D>) -> Set<R> {
        self.ctx.assert_same(tuple.ctx());
        assert_eq!(
            tuple.len(),
            self.core.domain.arity(),
            "domain binding arity mismatch"
        );
        let names = (0..tuple.len())
            .map(|index| {
                tuple
                    .at(index)
                    .expect("domain bindings require named identifiers")
                    .name()
                    .to_owned()
            })
            .collect::<Vec<_>>();
        let params = align_params(&self.core.params, &names);
        let space = crate::relation::set_space(&self.ctx, &params, &self.core.range);
        let mut visible_map = self
            .core
            .params
            .iter()
            .map(|name| {
                params
                    .iter()
                    .position(|parameter| parameter == name)
                    .expect("bound result dropped a parameter")
            })
            .collect::<Vec<_>>();
        visible_map.extend(names.iter().map(|name| {
            params
                .iter()
                .position(|parameter| parameter == name)
                .expect("domain binding is not a result parameter")
        }));
        visible_map.extend((0..self.core.range.arity()).map(|position| params.len() + position));
        Set::from_core(
            self.ctx,
            SetCore {
                params,
                tuple: self.core.range.clone(),
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }

    pub fn bind_range(self, tuple: &MultiId<R>) -> Set<D> {
        self.ctx.assert_same(tuple.ctx());
        assert_eq!(
            tuple.len(),
            self.core.range.arity(),
            "range binding arity mismatch"
        );
        let names = (0..tuple.len())
            .map(|index| {
                tuple
                    .at(index)
                    .expect("range bindings require named identifiers")
                    .name()
                    .to_owned()
            })
            .collect::<Vec<_>>();
        let params = align_params(&self.core.params, &names);
        let space = crate::relation::set_space(&self.ctx, &params, &self.core.domain);
        let mut visible_map = self
            .core
            .params
            .iter()
            .map(|name| {
                params
                    .iter()
                    .position(|parameter| parameter == name)
                    .expect("bound result dropped a parameter")
            })
            .collect::<Vec<_>>();
        visible_map.extend((0..self.core.domain.arity()).map(|position| params.len() + position));
        visible_map.extend(names.iter().map(|name| {
            params
                .iter()
                .position(|parameter| parameter == name)
                .expect("range binding is not a result parameter")
        }));
        Set::from_core(
            self.ctx,
            SetCore {
                params,
                tuple: self.core.domain.clone(),
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }

    pub fn wrap(self) -> Set<Pair<D, R>> {
        let tuple = TupleShape::pair(self.core.domain.clone(), self.core.range.clone());
        let space = crate::relation::set_space(&self.ctx, &self.core.params, &tuple);
        Set::from_core(
            self.ctx,
            SetCore {
                params: self.core.params.clone(),
                tuple,
                relation: self.core.relation.clone().reset_space(space),
            },
        )
    }

    pub fn deltas(self) -> Set<Anonymous> {
        assert!(
            self.core.domain.arity() == self.core.range.arity(),
            "deltas requires equal domain and range arity"
        );
        let dimensions = self.core.domain.arity();
        let params = self.core.params.len();
        let lifted_space = Space::set(&self.ctx, params, 3 * dimensions);
        let visible_map = (0..params + 2 * dimensions).collect::<Vec<_>>();
        let mut relation = self
            .core
            .relation
            .clone()
            .remap_visible(lifted_space, &visible_map);
        for position in 0..dimensions {
            let mut equality = vec![Integer::from(0); 1 + params + 3 * dimensions];
            equality[1 + params + position] = Integer::from(1);
            equality[1 + params + dimensions + position] = Integer::from(-1);
            equality[1 + params + 2 * dimensions + position] = Integer::from(1);
            relation = relation.add_equality(equality);
        }
        relation = relation.project_out(SpaceDim::Set, 0, 2 * dimensions);
        let tuple = TupleShape::Flat {
            name: None,
            arity: dimensions,
        };
        let space = crate::relation::set_space(&self.ctx, &self.core.params, &tuple);
        Set::from_core(
            self.ctx,
            SetCore {
                params: self.core.params.clone(),
                tuple,
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn affine_hull(self) -> BasicMap<D, R> {
        BasicMap(self.wrap().affine_hull().to_set().unwrap())
    }

    pub fn convex_hull(self) -> BasicMap<D, R> {
        BasicMap(self.wrap().convex_hull().to_set().unwrap())
    }

    pub fn polyhedral_hull(self) -> BasicMap<D, R> {
        self.convex_hull()
    }

    pub fn unshifted_simple_hull(self) -> BasicMap<D, R> {
        self.convex_hull()
    }

    pub fn range_simple_fixed_box_hull(&self) -> Option<FixedBox<R>> {
        self.clone().range().simple_fixed_box_hull()
    }

    pub fn range_lattice_tile(&self) -> Option<FixedBox<R>> {
        self.range_simple_fixed_box_hull()
    }

    pub fn get_range_lattice_tile(&self) -> Option<FixedBox<R>> {
        self.range_lattice_tile()
    }

    pub fn sample(&self) -> Option<BasicMap<D, R>> {
        let values = self.core.relation.sample()?;
        let mut relation = RelationData::universe(self.space());
        for (position, value) in values.into_iter().enumerate() {
            let mut equality = vec![Integer::from(0); 1 + self.core.relation.space().total_dim()];
            equality[0] = -value;
            equality[1 + position] = Integer::from(1);
            relation = relation.add_equality(equality);
        }
        Some(BasicMap(Map::from_core(
            self.ctx.clone(),
            MapCore {
                params: self.core.params.clone(),
                domain: self.core.domain.clone(),
                range: self.core.range.clone(),
                relation,
            },
        )))
    }

    pub fn as_pw_multi_aff(self) -> Option<PwMultiAff<D, R>> {
        if !self.is_single_valued() {
            return None;
        }
        PwMultiAff::from_map_graph(self)
    }

    pub fn eq_at_multi_pw_aff(self, value: MultiPwAff<D, R>) -> Self {
        self.intersect(affine_graph(&value))
    }

    pub fn lex_le_at_multi_pw_aff(self, value: MultiPwAff<D, R>) -> Set<D> {
        compare_map_to_graph(self, affine_graph(&value), CompareOp::Le, true)
    }

    pub fn lex_lt_at_multi_pw_aff(self, value: MultiPwAff<D, R>) -> Set<D> {
        compare_map_to_graph(self, affine_graph(&value), CompareOp::Lt, true)
    }

    pub fn lex_ge_at_multi_pw_aff(self, value: MultiPwAff<D, R>) -> Set<D> {
        compare_map_to_graph(self, affine_graph(&value), CompareOp::Ge, true)
    }

    pub fn lex_gt_at_multi_pw_aff(self, value: MultiPwAff<D, R>) -> Set<D> {
        compare_map_to_graph(self, affine_graph(&value), CompareOp::Gt, true)
    }

    pub fn lower_bound_multi_pw_aff(self, lower: MultiPwAff<D, R>) -> Self {
        bound_map_by_graph(self, affine_graph(&lower), CompareOp::Ge)
    }

    pub fn upper_bound_multi_pw_aff(self, upper: MultiPwAff<D, R>) -> Self {
        bound_map_by_graph(self, affine_graph(&upper), CompareOp::Le)
    }

    pub fn lexmin_pw_multi_aff(self) -> Option<PwMultiAff<D, R>> {
        self.lexmin().as_pw_multi_aff()
    }

    pub fn lexmax_pw_multi_aff(self) -> Option<PwMultiAff<D, R>> {
        self.lexmax().as_pw_multi_aff()
    }

    pub fn min_multi_pw_aff(self) -> Option<MultiPwAff<D, R>> {
        self.lexmin_pw_multi_aff()
            .map(MultiPwAff::from_pw_multi_aff)
    }

    pub fn max_multi_pw_aff(self) -> Option<MultiPwAff<D, R>> {
        self.lexmax_pw_multi_aff()
            .map(MultiPwAff::from_pw_multi_aff)
    }

    pub fn preimage_domain_multi_aff<X: TupleSpec>(self, transform: MultiAff<X, D>) -> Map<X, R> {
        affine_graph(&transform).apply_range(self)
    }

    pub fn preimage_domain_pw_multi_aff<X: TupleSpec>(
        self,
        transform: PwMultiAff<X, D>,
    ) -> Map<X, R> {
        affine_graph(&transform).apply_range(self)
    }

    pub fn preimage_domain_multi_pw_aff<X: TupleSpec>(
        self,
        transform: MultiPwAff<X, D>,
    ) -> Map<X, R> {
        affine_graph(&transform).apply_range(self)
    }

    pub fn preimage_range_multi_aff<X: TupleSpec>(self, transform: MultiAff<X, R>) -> Map<D, X> {
        self.apply_range(affine_graph(&transform).reverse())
    }

    pub fn preimage_range_pw_multi_aff<X: TupleSpec>(
        self,
        transform: PwMultiAff<X, R>,
    ) -> Map<D, X> {
        self.apply_range(affine_graph(&transform).reverse())
    }

    pub fn lexmin(mut self) -> Self {
        let positions = (0..self.core.range.arity())
            .map(|position| self.core.params.len() + self.core.domain.arity() + position)
            .collect::<Vec<_>>();
        let relation = self.core.relation.clone().lex_extreme(
            &positions,
            self.core.params.len() + self.core.domain.arity(),
            true,
        );
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn lexmax(mut self) -> Self {
        let positions = (0..self.core.range.arity())
            .map(|position| self.core.params.len() + self.core.domain.arity() + position)
            .collect::<Vec<_>>();
        let relation = self.core.relation.clone().lex_extreme(
            &positions,
            self.core.params.len() + self.core.domain.arity(),
            false,
        );
        Rc::make_mut(&mut self.core).relation = relation;
        self
    }

    pub fn transitive_closure(mut self) -> (Self, bool) {
        assert!(
            self.core.domain == self.core.range,
            "transitive closure requires equal domain and range tuple spaces"
        );
        let successor = Map::<R, R>::from_core(self.ctx.clone(), self.core.as_ref().clone());
        let composed = self.clone().apply_range(successor);
        if composed.is_subset(&self) {
            return (self, true);
        }
        if let Some(delta) = universal_translation(&self.core) {
            let relation = translation_relation(&self.core, &delta, true);
            Rc::make_mut(&mut self.core).relation = relation;
            return (self, true);
        }
        if let Some(deltas) = universal_translation_union(&self.core) {
            let relation = translation_semigroup_relation(&self.core, &deltas);
            Rc::make_mut(&mut self.core).relation = relation;
            return (self, true);
        }
        if let Some(points) = finite_map_points(&self.core) {
            let relation = finite_transitive_closure(&self.core, &points);
            Rc::make_mut(&mut self.core).relation = relation;
            return (self, true);
        }
        (self.union(composed), false)
    }

    pub fn reflexive_transitive_closure(self) -> (Self, bool) {
        let identity = self.identity_like();
        let (closure, exact) = self.transitive_closure();
        (identity.union(closure), exact)
    }

    fn identity_like(&self) -> Self {
        let mut relation = RelationData::universe(self.space());
        let parameters = self.core.params.len();
        let dimensions = self.core.domain.arity();
        for position in 0..dimensions {
            let mut equality = vec![Integer::from(0); 1 + relation.space().total_dim()];
            equality[1 + parameters + position] = Integer::from(1);
            equality[1 + parameters + dimensions + position] = Integer::from(-1);
            relation = relation.add_equality(equality);
        }
        Map::from_core(
            self.ctx.clone(),
            MapCore {
                params: self.core.params.clone(),
                domain: self.core.domain.clone(),
                range: self.core.range.clone(),
                relation,
            },
        )
    }

    pub fn domain_map(self) -> Map<Pair<D, R>, D> {
        let parameters = self.core.params.len();
        let inputs = self.core.domain.arity();
        let outputs = self.core.range.arity();
        let domain = TupleShape::pair(self.core.domain.clone(), self.core.range.clone());
        let range = self.core.domain.clone();
        let space = map_space(&self.ctx, &self.core.params, &domain, &range);
        let visible_map = (0..parameters + inputs + outputs).collect::<Vec<_>>();
        let mut relation = self
            .core
            .relation
            .clone()
            .remap_visible(space, &visible_map);
        for position in 0..inputs {
            let mut equality = vec![Integer::from(0); 1 + relation.space().total_dim()];
            equality[1 + parameters + position] = Integer::from(1);
            equality[1 + parameters + inputs + outputs + position] = Integer::from(-1);
            relation = relation.add_equality(equality);
        }
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain,
                range,
                relation,
            },
        )
    }

    pub fn range_map(self) -> Map<Pair<D, R>, R> {
        let parameters = self.core.params.len();
        let inputs = self.core.domain.arity();
        let outputs = self.core.range.arity();
        let domain = TupleShape::pair(self.core.domain.clone(), self.core.range.clone());
        let range = self.core.range.clone();
        let space = map_space(&self.ctx, &self.core.params, &domain, &range);
        let visible_map = (0..parameters + inputs + outputs).collect::<Vec<_>>();
        let mut relation = self
            .core
            .relation
            .clone()
            .remap_visible(space, &visible_map);
        for position in 0..outputs {
            let mut equality = vec![Integer::from(0); 1 + relation.space().total_dim()];
            equality[1 + parameters + inputs + position] = Integer::from(1);
            equality[1 + parameters + inputs + outputs + position] = Integer::from(-1);
            relation = relation.add_equality(equality);
        }
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain,
                range,
                relation,
            },
        )
    }

    pub fn from_basic_map(value: BasicMap<D, R>) -> Self {
        value.to_map()
    }

    pub fn to_union_map(self) -> UnionMap<D, R> {
        self.into_union()
    }

    pub fn into_union(self) -> UnionMap<D, R> {
        UnionMap {
            ctx: self.ctx,
            cores: Rc::new(vec![(*self.core).clone()]),
            marker: PhantomData,
        }
    }
}

impl<A: TupleSpec, B: TupleSpec, R: TupleSpec> Map<Pair<A, B>, R> {
    pub fn domain_factor_domain(self) -> Map<A, R> {
        let (left, right) = pair_parts(&self.core.domain);
        let relation =
            self.core
                .relation
                .clone()
                .project_out(SpaceDim::In, left.arity(), right.arity());
        let space = map_space(&self.ctx, &self.core.params, left, &self.core.range);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: left.clone(),
                range: self.core.range.clone(),
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn domain_factor_range(self) -> Map<B, R> {
        let (left, right) = pair_parts(&self.core.domain);
        let relation = self
            .core
            .relation
            .clone()
            .project_out(SpaceDim::In, 0, left.arity());
        let space = map_space(&self.ctx, &self.core.params, right, &self.core.range);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: right.clone(),
                range: self.core.range.clone(),
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn intersect_domain_factor_domain(mut self, factor: Set<A>) -> Self {
        self.ctx.assert_same(factor.ctx());
        let params = align_params(&self.core.params, &factor.core.params);
        let space = map_space(&self.ctx, &params, &self.core.domain, &self.core.range);
        let map = self.native_with_params(&params);
        let factor_space = crate::relation::set_space(&self.ctx, &params, &factor.core.tuple);
        let mut visible_map = (0..params.len()).collect::<Vec<_>>();
        visible_map.extend((0..factor.core.tuple.arity()).map(|position| params.len() + position));
        let factor = factor
            .core
            .relation
            .clone()
            .align_parameters(&factor.core.params, &params, factor_space)
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = map.intersect(factor);
        self
    }

    pub fn intersect_domain_factor_range(mut self, factor: Set<B>) -> Self {
        self.ctx.assert_same(factor.ctx());
        let (left, _) = pair_parts(&self.core.domain);
        let params = align_params(&self.core.params, &factor.core.params);
        let space = map_space(&self.ctx, &params, &self.core.domain, &self.core.range);
        let map = self.native_with_params(&params);
        let factor_space = crate::relation::set_space(&self.ctx, &params, &factor.core.tuple);
        let mut visible_map = (0..params.len()).collect::<Vec<_>>();
        visible_map.extend(
            (0..factor.core.tuple.arity()).map(|position| params.len() + left.arity() + position),
        );
        let factor = factor
            .core
            .relation
            .clone()
            .align_parameters(&factor.core.params, &params, factor_space)
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = map.intersect(factor);
        self
    }

    pub fn intersect_domain_wrapped_domain(mut self, wrapped: Map<A, B>) -> Self {
        self.ctx.assert_same(wrapped.ctx());
        let (left, right) = pair_parts(&self.core.domain);
        assert_eq!(
            left, &wrapped.core.domain,
            "wrapped domain factor does not match"
        );
        assert_eq!(
            right, &wrapped.core.range,
            "wrapped range factor does not match"
        );
        let params = align_params(&self.core.params, &wrapped.core.params);
        let space = map_space(&self.ctx, &params, &self.core.domain, &self.core.range);
        let map = self.native_with_params(&params);
        let mut visible_map = wrapped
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
        visible_map.extend((0..left.arity()).map(|position| params.len() + position));
        visible_map
            .extend((0..right.arity()).map(|position| params.len() + left.arity() + position));
        let wrapped = wrapped
            .core
            .relation
            .clone()
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = map.intersect(wrapped);
        self
    }

    pub fn domain_reverse(self) -> Map<Pair<B, A>, R> {
        let (left, right) = pair_parts(&self.core.domain);
        let parameters = self.core.params.len();
        let domain = TupleShape::pair(right.clone(), left.clone());
        let space = map_space(&self.ctx, &self.core.params, &domain, &self.core.range);
        let mut visible_map = (0..parameters).collect::<Vec<_>>();
        visible_map.extend((0..left.arity()).map(|position| parameters + right.arity() + position));
        visible_map.extend((0..right.arity()).map(|position| parameters + position));
        visible_map.extend(
            (0..self.core.range.arity())
                .map(|position| parameters + left.arity() + right.arity() + position),
        );
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain,
                range: self.core.range.clone(),
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }

    pub fn curry(self) -> Map<A, Pair<B, R>> {
        let (left, right) = pair_parts(&self.core.domain);
        let range = TupleShape::pair(right.clone(), self.core.range.clone());
        let space = map_space(&self.ctx, &self.core.params, left, &range);
        let visible_map = (0..self.core.relation.space().total_dim()).collect::<Vec<_>>();
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: left.clone(),
                range,
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }
}

impl<D: TupleSpec, A: TupleSpec, B: TupleSpec> Map<D, Pair<A, B>> {
    pub fn range_factor_domain(self) -> Map<D, A> {
        let (left, right) = pair_parts(&self.core.range);
        let relation =
            self.core
                .relation
                .clone()
                .project_out(SpaceDim::Out, left.arity(), right.arity());
        let space = map_space(&self.ctx, &self.core.params, &self.core.domain, left);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: self.core.domain.clone(),
                range: left.clone(),
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn range_factor_range(self) -> Map<D, B> {
        let (left, right) = pair_parts(&self.core.range);
        let relation = self
            .core
            .relation
            .clone()
            .project_out(SpaceDim::Out, 0, left.arity());
        let space = map_space(&self.ctx, &self.core.params, &self.core.domain, right);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: self.core.domain.clone(),
                range: right.clone(),
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn intersect_range_factor_domain(mut self, factor: Set<A>) -> Self {
        self.ctx.assert_same(factor.ctx());
        let params = align_params(&self.core.params, &factor.core.params);
        let space = map_space(&self.ctx, &params, &self.core.domain, &self.core.range);
        let map = self.native_with_params(&params);
        let factor_space = crate::relation::set_space(&self.ctx, &params, &factor.core.tuple);
        let mut visible_map = (0..params.len()).collect::<Vec<_>>();
        visible_map.extend(
            (0..factor.core.tuple.arity())
                .map(|position| params.len() + self.core.domain.arity() + position),
        );
        let factor = factor
            .core
            .relation
            .clone()
            .align_parameters(&factor.core.params, &params, factor_space)
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = map.intersect(factor);
        self
    }

    pub fn intersect_range_factor_range(mut self, factor: Set<B>) -> Self {
        self.ctx.assert_same(factor.ctx());
        let (left, _) = pair_parts(&self.core.range);
        let params = align_params(&self.core.params, &factor.core.params);
        let space = map_space(&self.ctx, &params, &self.core.domain, &self.core.range);
        let map = self.native_with_params(&params);
        let factor_space = crate::relation::set_space(&self.ctx, &params, &factor.core.tuple);
        let mut visible_map = (0..params.len()).collect::<Vec<_>>();
        visible_map.extend(
            (0..factor.core.tuple.arity())
                .map(|position| params.len() + self.core.domain.arity() + left.arity() + position),
        );
        let factor = factor
            .core
            .relation
            .clone()
            .align_parameters(&factor.core.params, &params, factor_space)
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = map.intersect(factor);
        self
    }

    pub fn intersect_range_wrapped_domain(mut self, wrapped: Map<A, B>) -> Self {
        self.ctx.assert_same(wrapped.ctx());
        let (left, right) = pair_parts(&self.core.range);
        assert_eq!(
            left, &wrapped.core.domain,
            "wrapped domain factor does not match"
        );
        assert_eq!(
            right, &wrapped.core.range,
            "wrapped range factor does not match"
        );
        let params = align_params(&self.core.params, &wrapped.core.params);
        let space = map_space(&self.ctx, &params, &self.core.domain, &self.core.range);
        let map = self.native_with_params(&params);
        let mut visible_map = wrapped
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
        visible_map.extend(
            (0..left.arity()).map(|position| params.len() + self.core.domain.arity() + position),
        );
        visible_map.extend(
            (0..right.arity())
                .map(|position| params.len() + self.core.domain.arity() + left.arity() + position),
        );
        let wrapped = wrapped
            .core
            .relation
            .clone()
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.relation = map.intersect(wrapped);
        self
    }

    pub fn range_reverse(self) -> Map<D, Pair<B, A>> {
        let (left, right) = pair_parts(&self.core.range);
        let parameters = self.core.params.len();
        let inputs = self.core.domain.arity();
        let range = TupleShape::pair(right.clone(), left.clone());
        let space = map_space(&self.ctx, &self.core.params, &self.core.domain, &range);
        let mut visible_map = (0..parameters + inputs).collect::<Vec<_>>();
        visible_map.extend(
            (0..left.arity()).map(|position| parameters + inputs + right.arity() + position),
        );
        visible_map.extend((0..right.arity()).map(|position| parameters + inputs + position));
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: self.core.domain.clone(),
                range,
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }

    pub fn uncurry(self) -> Map<Pair<D, A>, B> {
        let (left, right) = pair_parts(&self.core.range);
        let domain = TupleShape::pair(self.core.domain.clone(), left.clone());
        let space = map_space(&self.ctx, &self.core.params, &domain, right);
        let visible_map = (0..self.core.relation.space().total_dim()).collect::<Vec<_>>();
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain,
                range: right.clone(),
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec, D: TupleSpec> Map<Pair<A, B>, Pair<C, D>> {
    pub fn factor_domain(self) -> Map<A, C> {
        let (domain_left, domain_right) = pair_parts(&self.core.domain);
        let (range_left, range_right) = pair_parts(&self.core.range);
        let relation = self
            .core
            .relation
            .clone()
            .project_out(SpaceDim::Out, range_left.arity(), range_right.arity())
            .project_out(SpaceDim::In, domain_left.arity(), domain_right.arity());
        let space = map_space(&self.ctx, &self.core.params, domain_left, range_left);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: domain_left.clone(),
                range: range_left.clone(),
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn factor_range(self) -> Map<B, D> {
        let (domain_left, domain_right) = pair_parts(&self.core.domain);
        let (range_left, range_right) = pair_parts(&self.core.range);
        let relation = self
            .core
            .relation
            .clone()
            .project_out(SpaceDim::Out, 0, range_left.arity())
            .project_out(SpaceDim::In, 0, domain_left.arity());
        let space = map_space(&self.ctx, &self.core.params, domain_right, range_right);
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain: domain_right.clone(),
                range: range_right.clone(),
                relation: relation.reset_space(space),
            },
        )
    }

    pub fn zip(self) -> Map<Pair<A, C>, Pair<B, D>> {
        let (domain_left, domain_right) = pair_parts(&self.core.domain);
        let (range_left, range_right) = pair_parts(&self.core.range);
        let parameters = self.core.params.len();
        let domain = TupleShape::pair(domain_left.clone(), range_left.clone());
        let range = TupleShape::pair(domain_right.clone(), range_right.clone());
        let space = map_space(&self.ctx, &self.core.params, &domain, &range);
        let mut visible_map = (0..parameters).collect::<Vec<_>>();
        visible_map.extend((0..domain_left.arity()).map(|position| parameters + position));
        visible_map.extend(
            (0..domain_right.arity())
                .map(|position| parameters + domain_left.arity() + range_left.arity() + position),
        );
        visible_map.extend(
            (0..range_left.arity()).map(|position| parameters + domain_left.arity() + position),
        );
        visible_map.extend((0..range_right.arity()).map(|position| {
            parameters + domain_left.arity() + range_left.arity() + domain_right.arity() + position
        }));
        Map::from_core(
            self.ctx,
            MapCore {
                params: self.core.params.clone(),
                domain,
                range,
                relation: self
                    .core
                    .relation
                    .clone()
                    .remap_visible(space, &visible_map),
            },
        )
    }
}

impl<S: TupleSpec> Map<S, S> {
    pub fn power(self, exponent: usize) -> Self {
        if exponent == 0 {
            return self.identity_like();
        }
        let factor = self.clone();
        let mut result = self;
        for _ in 1..exponent {
            result = result.apply_range(factor.clone());
        }
        result
    }

    pub fn fixed_power_val(self, exponent: &Val) -> Self {
        self.ctx.assert_same(exponent.ctx());
        let integer = exponent
            .as_integer()
            .expect("fixed map power requires a finite integer exponent");
        let exponent = usize::try_from(integer)
            .expect("fixed map power requires a nonnegative exponent that fits usize");
        self.power(exponent)
    }
}

trait AffineGraph<D: TupleSpec, R: TupleSpec> {
    fn graph(&self) -> Map<D, R>;
}

impl<D: TupleSpec, R: TupleSpec> AffineGraph<D, R> for MultiAff<D, R> {
    fn graph(&self) -> Map<D, R> {
        self.as_map()
    }
}

impl<D: TupleSpec, R: TupleSpec> AffineGraph<D, R> for PwMultiAff<D, R> {
    fn graph(&self) -> Map<D, R> {
        self.as_map()
    }
}

impl<D: TupleSpec, R: TupleSpec> AffineGraph<D, R> for MultiPwAff<D, R> {
    fn graph(&self) -> Map<D, R> {
        self.as_map()
    }
}

fn affine_graph<D: TupleSpec, R: TupleSpec>(value: &impl AffineGraph<D, R>) -> Map<D, R> {
    value.graph()
}

fn paired_graph_relation(map: &MapCore, graph: &MapCore) -> (Vec<String>, Space, RelationData) {
    let ctx = map.relation.space().ctx();
    let params = align_params(&map.params, &graph.params);
    let inputs = map.domain.arity();
    let outputs = map.range.arity();
    let range = TupleShape::Flat {
        name: None,
        arity: 2 * outputs,
    };
    let space = map_space(ctx, &params, &map.domain, &range);
    let aligned_map_space = map_space(ctx, &params, &map.domain, &map.range);
    let graph_space = map_space(ctx, &params, &graph.domain, &graph.range);
    let map_relation =
        map.relation
            .clone()
            .align_parameters(&map.params, &params, aligned_map_space);
    let graph_relation =
        graph
            .relation
            .clone()
            .align_parameters(&graph.params, &params, graph_space);
    let map_visible = (0..params.len() + inputs + outputs).collect::<Vec<_>>();
    let mut graph_visible = (0..params.len() + inputs).collect::<Vec<_>>();
    graph_visible.extend((0..outputs).map(|position| params.len() + inputs + outputs + position));
    (
        params,
        space.clone(),
        map_relation
            .remap_visible(space.clone(), &map_visible)
            .intersect(graph_relation.remap_visible(space, &graph_visible)),
    )
}

fn add_output_comparison(
    relation: RelationData,
    left: usize,
    right: usize,
    operation: CompareOp,
) -> RelationData {
    let mut row = vec![Integer::from(0); 1 + relation.space().total_dim()];
    match operation {
        CompareOp::Eq => {
            row[1 + left] = Integer::from(1);
            row[1 + right] = Integer::from(-1);
            relation.add_equality(row)
        }
        CompareOp::Ne => {
            let less = add_output_comparison(relation.clone(), left, right, CompareOp::Lt);
            less.union(add_output_comparison(relation, left, right, CompareOp::Gt))
        }
        CompareOp::Ge | CompareOp::Gt => {
            row[1 + left] = Integer::from(1);
            row[1 + right] = Integer::from(-1);
            if operation == CompareOp::Gt {
                row[0] = Integer::from(-1);
            }
            relation.add_inequality(row)
        }
        CompareOp::Le | CompareOp::Lt => {
            row[1 + left] = Integer::from(-1);
            row[1 + right] = Integer::from(1);
            if operation == CompareOp::Lt {
                row[0] = Integer::from(-1);
            }
            relation.add_inequality(row)
        }
    }
}

fn bound_map_by_graph<D: TupleSpec, R: TupleSpec>(
    mut map: Map<D, R>,
    graph: Map<D, R>,
    operation: CompareOp,
) -> Map<D, R> {
    map.ctx.assert_same(&graph.ctx);
    assert_same_map_space(&map.core, &graph.core);
    let (params, _, mut relation) = paired_graph_relation(&map.core, &graph.core);
    let inputs = map.core.domain.arity();
    let outputs = map.core.range.arity();
    for position in 0..outputs {
        let left = params.len() + inputs + position;
        let right = left + outputs;
        relation = add_output_comparison(relation, left, right, operation);
    }
    relation = relation.project_out(SpaceDim::Out, outputs, outputs);
    let target_space = map_space(&map.ctx, &params, &map.core.domain, &map.core.range);
    let core = Rc::make_mut(&mut map.core);
    core.params = params;
    core.relation = relation.reset_space(target_space);
    map
}

fn compare_map_to_graph<D: TupleSpec, R: TupleSpec>(
    map: Map<D, R>,
    graph: Map<D, R>,
    operation: CompareOp,
    lexicographic: bool,
) -> Set<D> {
    map.ctx.assert_same(&graph.ctx);
    assert_same_map_space(&map.core, &graph.core);
    let (params, _, relation) = paired_graph_relation(&map.core, &graph.core);
    let inputs = map.core.domain.arity();
    let outputs = map.core.range.arity();
    let compared = if lexicographic {
        let strict = match operation {
            CompareOp::Le | CompareOp::Lt => CompareOp::Lt,
            CompareOp::Ge | CompareOp::Gt => CompareOp::Gt,
            _ => operation,
        };
        let inclusive = matches!(operation, CompareOp::Le | CompareOp::Ge);
        (0..outputs)
            .map(|position| {
                let mut branch = relation.clone();
                for previous in 0..position {
                    let left = params.len() + inputs + previous;
                    branch = add_output_comparison(branch, left, left + outputs, CompareOp::Eq);
                }
                let left = params.len() + inputs + position;
                add_output_comparison(
                    branch,
                    left,
                    left + outputs,
                    if inclusive && position + 1 == outputs {
                        operation
                    } else {
                        strict
                    },
                )
            })
            .reduce(RelationData::union)
            .unwrap_or_else(|| RelationData::empty(relation.space().clone()))
    } else {
        (0..outputs).fold(relation, |relation, position| {
            let left = params.len() + inputs + position;
            add_output_comparison(relation, left, left + outputs, operation)
        })
    };
    let relation = compared.domain();
    let target_space = crate::relation::set_space(&map.ctx, &params, &map.core.domain);
    Set::from_core(
        map.ctx,
        SetCore {
            params,
            tuple: map.core.domain.clone(),
            relation: relation.reset_space(target_space),
        },
    )
}

fn pair_parts(tuple: &TupleShape) -> (&TupleShape, &TupleShape) {
    let TupleShape::Pair(left, right) = tuple else {
        panic!("operation requires a nested pair tuple")
    };
    (left, right)
}

fn map_core_matches_space(core: &MapCore, space: &Space) -> bool {
    core.params.len() == space.dim(crate::SpaceDim::Param)
        && core.params.iter().enumerate().all(|(index, name)| {
            space.dim_name(crate::SpaceDim::Param, index) == Some(name.as_str())
        })
        && core.domain.arity() == space.tuple_dim(crate::SpaceTuple::In)
        && core.range.arity() == space.tuple_dim(crate::SpaceTuple::Out)
        && core.domain.tuple_name() == space.tuple_name(crate::SpaceTuple::In)
        && core.range.tuple_name() == space.tuple_name(crate::SpaceTuple::Out)
}

fn flattened_tuple(tuple: &TupleShape) -> TupleShape {
    TupleShape::Flat {
        name: None,
        arity: tuple.arity(),
    }
}

fn renamed_flat_tuple(tuple: &TupleShape, name: Option<String>) -> TupleShape {
    match tuple {
        TupleShape::Flat { arity, .. } => TupleShape::Flat {
            name,
            arity: *arity,
        },
        TupleShape::Pair(_, _) => {
            panic!("nested tuples do not support an outer tuple identifier")
        }
    }
}

fn map_is_single_valued(core: &MapCore) -> bool {
    let (params, _, relation) = paired_graph_relation(core, core);
    let inputs = core.domain.arity();
    let outputs = core.range.arity();
    (0..outputs)
        .map(|position| {
            let left = params.len() + inputs + position;
            add_output_comparison(relation.clone(), left, left + outputs, CompareOp::Ne)
        })
        .reduce(RelationData::union)
        .is_none_or(|unequal| unequal.is_empty())
}

fn resized_flat_tuple(tuple: &TupleShape, arity: usize) -> TupleShape {
    match tuple {
        TupleShape::Flat { .. } => TupleShape::Flat { name: None, arity },
        TupleShape::Pair(_, _) => {
            panic!("moving dimensions of a nested tuple requires explicit unwrapping")
        }
    }
}

fn tuple_matches_space(tuple: &TupleShape, space: &Space, space_tuple: crate::SpaceTuple) -> bool {
    tuple.arity() == space.tuple_dim(space_tuple)
        && tuple.tuple_name() == space.tuple_name(space_tuple)
}

fn finite_map_points(core: &MapCore) -> Option<Vec<(Vec<Integer>, Vec<Integer>)>> {
    if !core.params.is_empty() {
        return None;
    }
    let inputs = core.domain.arity();
    let mut points = core
        .relation
        .finite_points()?
        .into_iter()
        .map(|point| (point[..inputs].to_vec(), point[inputs..].to_vec()))
        .collect::<Vec<_>>();
    points.sort();
    points.dedup();
    Some(points)
}

fn universal_translation(core: &MapCore) -> Option<Vec<Integer>> {
    if !core.params.is_empty() || core.domain.arity() != core.range.arity() {
        return None;
    }
    let sample = core.relation.sample()?;
    let inputs = core.domain.arity();
    let delta = (0..inputs)
        .map(|position| sample[inputs + position].clone() - &sample[position])
        .collect::<Vec<_>>();
    core.relation
        .is_equal(&translation_relation(core, &delta, false))
        .then_some(delta)
}

fn universal_translation_union(core: &MapCore) -> Option<Vec<Vec<Integer>>> {
    if !core.params.is_empty()
        || core.domain.arity() != core.range.arity()
        || core.relation.parts().is_empty()
    {
        return None;
    }
    let inputs = core.domain.arity();
    let mut deltas = Vec::new();
    for part in core.relation.parts() {
        let relation = RelationData::from_basic(part.clone());
        let sample = relation.sample()?;
        let delta = (0..inputs)
            .map(|position| sample[inputs + position].clone() - &sample[position])
            .collect::<Vec<_>>();
        if !relation.is_equal(&translation_relation(core, &delta, false)) {
            return None;
        }
        if !deltas.contains(&delta) {
            deltas.push(delta);
        }
    }
    Some(deltas)
}

fn translation_semigroup_relation(core: &MapCore, deltas: &[Vec<Integer>]) -> RelationData {
    if let Some(relation) = one_dimensional_translation_semigroup(core, deltas) {
        return relation;
    }
    let dimensions = core.domain.arity();
    let temporary_space = core
        .relation
        .space()
        .clone()
        .add_dims(SpaceDim::Out, deltas.len());
    let mut base = BasicMapData::universe(temporary_space);
    let multiplier_offset = 2 * dimensions;
    let row_len = 1 + 2 * dimensions + deltas.len();

    let mut nonempty = vec![Integer::from(0); row_len];
    nonempty[0] = Integer::from(-1);
    for delta in 0..deltas.len() {
        nonempty[1 + multiplier_offset + delta] = Integer::from(1);
        let mut nonnegative = vec![Integer::from(0); row_len];
        nonnegative[1 + multiplier_offset + delta] = Integer::from(1);
        base.add_inequality(crate::int::IntVec::from_values(nonnegative));
    }
    base.add_inequality(crate::int::IntVec::from_values(nonempty));

    for position in 0..dimensions {
        let mut equality = vec![Integer::from(0); row_len];
        equality[1 + position] = Integer::from(-1);
        equality[1 + dimensions + position] = Integer::from(1);
        for (delta, values) in deltas.iter().enumerate() {
            equality[1 + multiplier_offset + delta] = -values[position].clone();
        }
        base.add_equality(crate::int::IntVec::from_values(equality));
    }
    RelationData::from_basic(base)
        .project_out(SpaceDim::Out, dimensions, deltas.len())
        .compute_divisions()
        .reset_space(core.relation.space().clone())
}
fn one_dimensional_translation_semigroup(
    core: &MapCore,
    deltas: &[Vec<Integer>],
) -> Option<RelationData> {
    if core.domain.arity() != 1 || deltas.iter().any(|delta| delta.len() != 1) {
        return None;
    }
    let values = deltas
        .iter()
        .map(|delta| delta[0].clone())
        .collect::<Vec<_>>();
    let has_zero = values.iter().any(|value| value == &0);
    let nonzero = values
        .iter()
        .filter(|value| *value != &0)
        .cloned()
        .collect::<Vec<_>>();
    if nonzero.is_empty() {
        return Some(translation_relation(core, &[Integer::from(0)], false));
    }
    let mut gcd = Integer::from(0);
    for value in &nonzero {
        gcd.gcd_mut(&value.clone().abs());
    }
    let has_positive = nonzero.iter().any(|value| value > &0);
    let has_negative = nonzero.iter().any(|value| value < &0);
    if has_positive && has_negative {
        return Some(translation_progression_relation(
            core,
            Integer::from(0),
            gcd,
            1,
            false,
        ));
    }

    let direction = if has_positive { 1 } else { -1 };
    let generators = nonzero
        .iter()
        .map(|value| value.clone().abs() / &gcd)
        .collect::<Vec<_>>();
    let modulus = generators.iter().min()?.to_usize()?;
    if modulus == 0 {
        return None;
    }
    let mut distances = vec![None::<Integer>; modulus];
    distances[0] = Some(Integer::from(0));
    let mut pending = BinaryHeap::new();
    pending.push(std::cmp::Reverse((Integer::from(0), 0usize)));
    while let Some(std::cmp::Reverse((distance, residue))) = pending.pop() {
        if distances[residue].as_ref() != Some(&distance) {
            continue;
        }
        for generator in &generators {
            let next_distance = distance.clone() + generator;
            let next_residue = (next_distance.clone() % Integer::from(modulus)).to_usize()?;
            if distances[next_residue]
                .as_ref()
                .is_none_or(|current| next_distance < *current)
            {
                distances[next_residue] = Some(next_distance.clone());
                pending.push(std::cmp::Reverse((next_distance, next_residue)));
            }
        }
    }

    let step = Integer::from(modulus) * &gcd;
    distances
        .into_iter()
        .enumerate()
        .map(|(residue, distance)| {
            let mut start = distance?;
            if residue == 0 && !has_zero {
                start = Integer::from(modulus);
            }
            start *= &gcd;
            Some(translation_progression_relation(
                core,
                start,
                step.clone(),
                direction,
                true,
            ))
        })
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .reduce(RelationData::union)
}

fn translation_progression_relation(
    core: &MapCore,
    start: Integer,
    step: Integer,
    direction: i32,
    nonnegative: bool,
) -> RelationData {
    let mut base = BasicMapData::universe(core.relation.space().clone());
    let direction = Integer::from(direction);
    let definition = crate::int::IntVec::from_values(vec![
        step.clone(),
        -start.clone(),
        -direction.clone(),
        direction.clone(),
    ]);
    base.add_division_with_constraints(definition);
    let mut equality = vec![Integer::from(0); 4];
    equality[0] = -start;
    equality[1] = -direction.clone();
    equality[2] = direction;
    equality[3] = -step;
    base.add_equality(crate::int::IntVec::from_values(equality));
    if nonnegative {
        base.add_inequality(crate::int::IntVec::from_values(vec![
            Integer::from(0),
            Integer::from(0),
            Integer::from(0),
            Integer::from(1),
        ]));
    }
    RelationData::from_basic(base)
}

fn translation_relation(core: &MapCore, delta: &[Integer], closure: bool) -> RelationData {
    let parameters = core.params.len();
    let dimensions = core.domain.arity();
    if !closure {
        let mut base = BasicMapData::universe(core.relation.space().clone());
        for (position, value) in delta.iter().enumerate() {
            let mut equality = vec![Integer::from(0); 1 + core.relation.space().total_dim()];
            equality[0] = -value.clone();
            equality[1 + parameters + position] = Integer::from(-1);
            equality[1 + parameters + dimensions + position] = Integer::from(1);
            base.add_equality(crate::int::IntVec::from_values(equality));
        }
        return RelationData::from_basic(base);
    }
    let temporary_space = core.relation.space().clone().add_dims(SpaceDim::Out, 1);
    let mut base = BasicMapData::universe(temporary_space);
    let multiplier = parameters + 2 * dimensions;
    let mut positive = vec![Integer::from(0); 2 + parameters + 2 * dimensions];
    positive[0] = Integer::from(-1);
    positive[1 + multiplier] = Integer::from(1);
    base.add_inequality(crate::int::IntVec::from_values(positive));
    for (position, value) in delta.iter().enumerate() {
        let mut equality = vec![Integer::from(0); 2 + parameters + 2 * dimensions];
        equality[1 + parameters + position] = Integer::from(-1);
        equality[1 + parameters + dimensions + position] = Integer::from(1);
        equality[1 + multiplier] = -value.clone();
        base.add_equality(crate::int::IntVec::from_values(equality));
    }
    RelationData::from_basic(base)
        .project_out(SpaceDim::Out, dimensions, 1)
        .reset_space(core.relation.space().clone())
}

fn finite_transitive_closure(
    core: &MapCore,
    points: &[(Vec<Integer>, Vec<Integer>)],
) -> RelationData {
    let mut closure = points.iter().cloned().collect::<BTreeSet<_>>();
    loop {
        let snapshot = closure.iter().cloned().collect::<Vec<_>>();
        let mut changed = false;
        for (domain, intermediate) in &snapshot {
            for (next_domain, range) in &snapshot {
                if intermediate == next_domain && closure.insert((domain.clone(), range.clone())) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    closure
        .into_iter()
        .map(|(domain, range)| {
            let mut point = BasicMapData::universe(core.relation.space().clone());
            for (position, value) in domain.into_iter().chain(range).enumerate() {
                let mut equality = vec![Integer::from(0); 1 + core.relation.space().total_dim()];
                equality[0] = -value;
                equality[1 + position] = Integer::from(1);
                point.add_equality(crate::int::IntVec::from_values(equality));
            }
            RelationData::from_basic(point)
        })
        .reduce(RelationData::union)
        .unwrap_or_else(|| RelationData::empty(core.relation.space().clone()))
}

impl<D: TupleSpec, R: TupleSpec> Map<D, R> {
    pub fn basic_maps(&self) -> impl ExactSizeIterator<Item = BasicMap<D, R>> + '_ {
        self.core.relation.parts().iter().cloned().map(|part| {
            BasicMap(Map::from_core(
                self.ctx.clone(),
                MapCore {
                    params: self.core.params.clone(),
                    domain: self.core.domain.clone(),
                    range: self.core.range.clone(),
                    relation: RelationData::from_basic(part),
                },
            ))
        })
    }
}

impl Map<Dyn, Dyn> {
    pub fn try_exact<D2: crate::TupleSchema, R2: crate::TupleSchema>(
        self,
    ) -> Result<Map<crate::Exact<D2>, crate::Exact<R2>>, crate::TupleCheckError<Self>> {
        let space = self.space();
        let domain_matches = D2::matches(&space, crate::SpaceTuple::In);
        let range_matches = R2::matches(&space, crate::SpaceTuple::Out);
        if domain_matches && range_matches {
            Ok(Map::from_shared(self))
        } else {
            let tuple = if !domain_matches {
                crate::SpaceTuple::In
            } else {
                crate::SpaceTuple::Out
            };
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(if !domain_matches {
                    std::any::type_name::<D2>()
                } else {
                    std::any::type_name::<R2>()
                }),
                actual_name: space.tuple_name(tuple).map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(tuple),
            })
        }
    }
}

impl<D2: 'static, R2: 'static> Map<crate::Role<D2>, crate::Role<R2>> {
    pub fn try_fix_arities<const ND: usize, const NR: usize>(
        self,
    ) -> Result<Map<crate::Fixed<D2, ND>, crate::Fixed<R2, NR>>, crate::TupleCheckError<Self>> {
        let space = self.space();
        let domain_arity = space.tuple_dim(crate::SpaceTuple::In);
        let range_arity = space.tuple_dim(crate::SpaceTuple::Out);
        if domain_arity == ND && range_arity == NR {
            Ok(Map::from_shared(self))
        } else {
            let (tuple, expected) = if domain_arity != ND {
                (crate::SpaceTuple::In, ND)
            } else {
                (crate::SpaceTuple::Out, NR)
            };
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(expected),
                actual_name: space.tuple_name(tuple).map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(tuple),
            })
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Parse for Map<D, R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let maps = parse_maps(ctx, crate::formula::parse_document(source)?)?;
        if maps.len() != 1 {
            return Err(ParseError::new(0, "expected one homogeneous map space"));
        }
        let map = Map::from_core(ctx.clone(), maps.into_iter().next().unwrap());
        let space = map.space();
        if !D::matches(&space, crate::SpaceTuple::In) || !R::matches(&space, crate::SpaceTuple::Out)
        {
            return Err(ParseError::new(
                0,
                format!(
                    "map tuples do not match domain {:?} and range {:?}",
                    D::expectation(),
                    R::expectation()
                ),
            ));
        }
        Ok(map)
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for Map<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_map(&self.core))
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for Map<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_map(&self.core))
    }
}

impl<D: TupleSpec, R: TupleSpec> BitOr for Map<D, R> {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl<D: TupleSpec, R: TupleSpec> BitAnd for Map<D, R> {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self::Output {
        self.intersect(rhs)
    }
}

impl<D: TupleSpec, R: TupleSpec> Sub for Map<D, R> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        self.subtract(rhs)
    }
}

#[must_use]
pub struct BasicMap<D: TupleSpec = Dyn, R: TupleSpec = Dyn>(Map<D, R>);

impl<D: TupleSpec, R: TupleSpec> Clone for BasicMap<D, R> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<D: TupleSpec, R: TupleSpec> BasicMap<D, R> {
    pub fn empty(space: MapSpace<D, R>) -> Self {
        Self(Map::empty(space))
    }

    pub fn universe(space: MapSpace<D, R>) -> Self {
        Self(Map::universe(space))
    }

    pub fn to_map(self) -> Map<D, R> {
        self.0
    }

    pub fn ctx(&self) -> &Context {
        self.0.ctx()
    }

    pub fn space(&self) -> Space {
        self.0.space()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.0.is_equal(&other.0)
    }

    pub fn intersect(self, other: Self) -> Self {
        Self(self.0.intersect(other.0))
    }

    pub fn affine_hull(self) -> Self {
        self.0.affine_hull()
    }

    pub fn detect_equalities(self) -> Self {
        Self(self.0.detect_equalities())
    }

    pub fn gist(self, context: &Self) -> Self {
        Self(self.0.gist(&context.0))
    }

    pub fn gist_domain(self, context: &BasicSet<D>) -> Self {
        Self(self.0.gist_domain(&context.clone().to_set()))
    }

    pub fn gist_params(self, context: &BasicSet<Dyn>) -> Self {
        Self(self.0.gist_params(&context.clone().to_set()))
    }

    pub fn intersect_params(self, context: BasicSet<Dyn>) -> Self {
        Self(self.0.intersect_params(context.to_set()))
    }

    pub fn flatten(self) -> BasicMap<Dyn, Dyn> {
        BasicMap(self.0.flatten())
    }

    pub fn flatten_domain(self) -> BasicMap<Dyn, R> {
        BasicMap(self.0.flatten_domain())
    }

    pub fn flatten_range(self) -> BasicMap<D, Dyn> {
        BasicMap(self.0.flatten_range())
    }

    pub fn deltas(self) -> BasicSet<Anonymous> {
        BasicSet(self.0.deltas())
    }

    pub fn sample(&self) -> Option<Self> {
        self.0.sample()
    }

    pub fn reverse(self) -> BasicMap<R, D> {
        BasicMap(self.0.reverse())
    }

    pub fn erase(self) -> BasicMap<Dyn, Dyn> {
        BasicMap(self.0.erase())
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(
        self,
    ) -> BasicMap<crate::Role<D2>, crate::Role<R2>> {
        BasicMap(self.0.assume_roles())
    }

    pub fn widen_roles(self) -> BasicMap<D::Weakened, R::Weakened> {
        BasicMap(self.0.widen_roles())
    }
}

impl BasicMap<Dyn, Dyn> {
    pub fn try_exact<D2: crate::TupleSchema, R2: crate::TupleSchema>(
        self,
    ) -> Result<BasicMap<crate::Exact<D2>, crate::Exact<R2>>, crate::TupleCheckError<Self>> {
        match self.0.try_exact::<D2, R2>() {
            Ok(map) => Ok(BasicMap(map)),
            Err(error) => Err(crate::TupleCheckError {
                value: BasicMap(error.value),
                expected: error.expected,
                actual_name: error.actual_name,
                actual_arity: error.actual_arity,
            }),
        }
    }
}

impl<D: 'static, R: 'static> BasicMap<crate::Role<D>, crate::Role<R>> {
    pub fn try_fix_arities<const ND: usize, const NR: usize>(
        self,
    ) -> Result<BasicMap<crate::Fixed<D, ND>, crate::Fixed<R, NR>>, crate::TupleCheckError<Self>>
    {
        match self.0.try_fix_arities::<ND, NR>() {
            Ok(map) => Ok(BasicMap(map)),
            Err(error) => Err(crate::TupleCheckError {
                value: BasicMap(error.value),
                expected: error.expected,
                actual_name: error.actual_name,
                actual_arity: error.actual_arity,
            }),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Parse for BasicMap<D, R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        Map::parse(ctx, source).map(Self)
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for BasicMap<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for BasicMap<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

#[must_use]
pub struct UnionMap<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    ctx: Context,
    pub(crate) cores: Rc<Vec<MapCore>>,
    marker: PhantomData<(D, R)>,
}

impl<D: TupleSpec, R: TupleSpec> Clone for UnionMap<D, R> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            cores: self.cores.clone(),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> UnionMap<D, R> {
    pub(crate) fn from_cores(ctx: Context, cores: Vec<MapCore>) -> Self {
        Self {
            ctx,
            cores: Rc::new(cores),
            marker: PhantomData,
        }
    }

    pub fn empty_in(ctx: &Context) -> Self {
        Self::from_cores(ctx.clone(), Vec::new())
    }

    pub fn from_map(value: Map<D, R>) -> Self {
        value.into_union()
    }

    pub fn from_basic_map(value: BasicMap<D, R>) -> Self {
        value.to_map().into_union()
    }

    pub fn get_map_list(&self) -> Vec<Map<D, R>> {
        self.iter().collect()
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn get_space(&self) -> Space {
        let params = self.cores.iter().fold(Vec::new(), |current, core| {
            align_params(&current, &core.params)
        });
        params.iter().enumerate().fold(
            Space::params(&self.ctx, params.len()),
            |space, (index, name)| {
                space.set_dim_id(crate::SpaceDim::Param, index, Id::new(&self.ctx, name))
            },
        )
    }

    pub fn n_map(&self) -> usize {
        self.cores.len()
    }

    pub fn isa_map(&self) -> bool {
        self.cores.len() <= 1
    }

    pub fn as_map(self) -> Option<Map<D, R>> {
        if self.cores.len() > 1 {
            return None;
        }
        let core = self.cores.first().cloned().unwrap_or_else(|| {
            let space = Space::map(&self.ctx, 0, 0, 0);
            MapCore {
                params: Vec::new(),
                domain: TupleShape::Flat {
                    name: None,
                    arity: 0,
                },
                range: TupleShape::Flat {
                    name: None,
                    arity: 0,
                },
                relation: RelationData::empty(space),
            }
        });
        Some(Map::from_core(self.ctx, core))
    }

    pub fn extract_map(&self, space: &MapSpace<D, R>) -> Map<D, R>
    where
        D: Clone,
        R: Clone,
    {
        self.cores
            .iter()
            .find(|core| map_core_matches_space(core, space.as_space()))
            .cloned()
            .map(|core| Map::from_core(self.ctx.clone(), core))
            .unwrap_or_else(|| Map::empty((*space).clone()))
    }

    pub fn try_for_each_map<E>(
        &self,
        mut callback: impl FnMut(Map<D, R>) -> Result<(), E>,
    ) -> Result<(), E> {
        for map in self.iter() {
            callback(map)?;
        }
        Ok(())
    }

    pub fn erase(self) -> UnionMap<Dyn, Dyn> {
        UnionMap {
            ctx: self.ctx,
            cores: self.cores,
            marker: PhantomData,
        }
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(
        self,
    ) -> UnionMap<crate::Role<D2>, crate::Role<R2>> {
        UnionMap {
            ctx: self.ctx,
            cores: self.cores,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> UnionMap<D::Weakened, R::Weakened> {
        UnionMap {
            ctx: self.ctx,
            cores: self.cores,
            marker: PhantomData,
        }
    }

    pub fn as_union_pw_multi_aff(self) -> Option<UnionPwMultiAff<D, R>> {
        self.as_map()?
            .as_pw_multi_aff()
            .map(UnionPwMultiAff::from_pw_multi_aff)
    }

    pub fn as_multi_union_pw_aff(self) -> Option<MultiUnionPwAff<D, R>> {
        self.as_map()?
            .as_pw_multi_aff()
            .map(MultiPwAff::from_pw_multi_aff)
            .map(MultiUnionPwAff::from_multi_pw_aff)
    }

    pub fn union(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        let cores = Rc::make_mut(&mut self.cores);
        for incoming in other.cores.iter() {
            if let Some(existing) = cores
                .iter_mut()
                .find(|core| core.domain == incoming.domain && core.range == incoming.range)
            {
                let params = align_params(&existing.params, &incoming.params);
                let space = map_space(&self.ctx, &params, &existing.domain, &existing.range);
                existing.relation = existing
                    .relation
                    .clone()
                    .align_parameters(&existing.params, &params, space.clone())
                    .union(incoming.relation.clone().align_parameters(
                        &incoming.params,
                        &params,
                        space,
                    ));
                existing.params = params;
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
            for right in other
                .cores
                .iter()
                .filter(|right| right.domain == left.domain && right.range == left.range)
            {
                let params = align_params(&left.params, &right.params);
                let space = map_space(&self.ctx, &params, &left.domain, &left.range);
                result.push(MapCore {
                    params: params.clone(),
                    domain: left.domain.clone(),
                    range: left.range.clone(),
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

    pub fn is_empty(&self) -> bool {
        self.cores.iter().all(|core| core.relation.is_empty())
    }

    pub fn plain_is_empty(&self) -> bool {
        self.is_empty()
    }

    pub fn is_strict_subset(&self, other: &Self) -> bool {
        self.is_subset(other) && !other.is_subset(self)
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.clone().intersect(other.clone()).is_empty()
    }

    pub fn is_single_valued(&self) -> bool {
        for (position, left) in self.cores.iter().enumerate() {
            if !map_is_single_valued(left) {
                return false;
            }
            for right in self.cores.iter().skip(position + 1) {
                if left.domain != right.domain {
                    continue;
                }
                if left.range == right.range {
                    let combined = Map::<D, R>::from_core(self.ctx.clone(), left.clone())
                        .union(Map::from_core(self.ctx.clone(), right.clone()));
                    if !combined.is_single_valued() {
                        return false;
                    }
                } else {
                    let left_domain =
                        Map::<D, R>::from_core(self.ctx.clone(), left.clone()).domain();
                    let right_domain =
                        Map::<D, R>::from_core(self.ctx.clone(), right.clone()).domain();
                    if !left_domain.is_disjoint(&right_domain) {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn is_injective(&self) -> bool {
        self.clone().reverse().is_single_valued()
    }

    pub fn is_bijective(&self) -> bool {
        self.is_single_valued() && self.is_injective()
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self.is_subset(other) && other.is_subset(self)
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        self.cores.iter().all(|left| {
            let mut params = left.params.clone();
            for right in other
                .cores
                .iter()
                .filter(|right| right.domain == left.domain && right.range == left.range)
            {
                params = align_params(&params, &right.params);
            }
            let space = map_space(&self.ctx, &params, &left.domain, &left.range);
            let right = other
                .cores
                .iter()
                .filter(|right| right.domain == left.domain && right.range == left.range)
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

    pub fn subtract(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        let mut result = Vec::new();
        for left in self.cores.iter() {
            let mut params = left.params.clone();
            for right in other
                .cores
                .iter()
                .filter(|right| right.domain == left.domain && right.range == left.range)
            {
                params = align_params(&params, &right.params);
            }
            let space = map_space(&self.ctx, &params, &left.domain, &left.range);
            let mut relation =
                left.relation
                    .clone()
                    .align_parameters(&left.params, &params, space.clone());
            for right in other
                .cores
                .iter()
                .filter(|right| right.domain == left.domain && right.range == left.range)
            {
                relation = relation.subtract(right.relation.clone().align_parameters(
                    &right.params,
                    &params,
                    space.clone(),
                ));
            }
            if !relation.is_empty() {
                result.push(MapCore {
                    params,
                    domain: left.domain.clone(),
                    range: left.range.clone(),
                    relation,
                });
            }
        }
        self.cores = Rc::new(result);
        self
    }

    pub fn subtract_domain(self, domain: UnionSet<D>) -> Self {
        let removed = self.clone().intersect_domain(domain);
        self.subtract(removed)
    }

    pub fn subtract_range(self, range: UnionSet<R>) -> Self {
        let removed = self.clone().intersect_range(range);
        self.subtract(removed)
    }

    fn transform_each(mut self, mut transform: impl FnMut(Map<D, R>) -> Map<D, R>) -> Self {
        let cores = std::mem::take(Rc::make_mut(&mut self.cores));
        let mut transformed = Vec::with_capacity(cores.len());
        for core in cores {
            let map = transform(Map::from_core(self.ctx.clone(), core));
            self.ctx.assert_same(&map.ctx);
            transformed.push(Rc::try_unwrap(map.core).unwrap_or_else(|core| (*core).clone()));
        }
        self.cores = Rc::new(transformed);
        self
    }

    pub fn affine_hull(self) -> Self {
        self.transform_each(|map| map.affine_hull().to_map())
    }

    pub fn polyhedral_hull(self) -> Self {
        self.transform_each(|map| map.polyhedral_hull().to_map())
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

    pub fn gist(self, context: &Self) -> Self {
        let ctx = self.ctx.clone();
        self.transform_each(|mut map| {
            let matching = context
                .cores
                .iter()
                .filter(|core| core.domain == map.core.domain && core.range == map.core.range)
                .cloned()
                .reduce(|mut left, right| {
                    let params = align_params(&left.params, &right.params);
                    let space = map_space(&ctx, &params, &left.domain, &left.range);
                    left.relation = left
                        .relation
                        .align_parameters(&left.params, &params, space.clone())
                        .union(
                            right
                                .relation
                                .align_parameters(&right.params, &params, space),
                        );
                    left.params = params;
                    left
                })
                .unwrap_or_else(|| {
                    let space =
                        map_space(&ctx, &map.core.params, &map.core.domain, &map.core.range);
                    MapCore {
                        params: map.core.params.clone(),
                        domain: map.core.domain.clone(),
                        range: map.core.range.clone(),
                        relation: RelationData::empty(space),
                    }
                });
            let params = align_params(&map.core.params, &matching.params);
            let space = map_space(&ctx, &params, &map.core.domain, &map.core.range);
            let relation = map
                .core
                .relation
                .clone()
                .align_parameters(&map.core.params, &params, space.clone())
                .gist(
                    &matching
                        .relation
                        .align_parameters(&matching.params, &params, space),
                );
            let core = Rc::make_mut(&mut map.core);
            core.params = params;
            core.relation = relation;
            map
        })
    }

    pub fn gist_domain(self, context: &UnionSet<D>) -> Self {
        let ctx = self.ctx.clone();
        self.transform_each(|map| {
            let matching = context
                .cores
                .iter()
                .filter(|core| core.tuple == map.core.domain)
                .cloned()
                .reduce(|mut left, right| {
                    let params = align_params(&left.params, &right.params);
                    let space = crate::relation::set_space(&ctx, &params, &left.tuple);
                    left.relation = left
                        .relation
                        .align_parameters(&left.params, &params, space.clone())
                        .union(
                            right
                                .relation
                                .align_parameters(&right.params, &params, space),
                        );
                    left.params = params;
                    left
                })
                .unwrap_or_else(|| {
                    let space =
                        crate::relation::set_space(&ctx, &map.core.params, &map.core.domain);
                    SetCore {
                        params: map.core.params.clone(),
                        tuple: map.core.domain.clone(),
                        relation: RelationData::empty(space),
                    }
                });
            map.gist_domain(&Set::from_core(ctx.clone(), matching))
        })
    }

    pub fn gist_range(self, context: &UnionSet<R>) -> Self {
        self.reverse().gist_domain(context).reverse()
    }

    pub fn gist_params(self, context: &Set<Dyn>) -> Self {
        self.transform_each(|map| map.gist_params(context))
    }

    pub fn intersect_params(self, context: Set<Dyn>) -> Self {
        self.transform_each(|map| map.intersect_params(context.clone()))
    }

    pub fn detect_equalities(mut self) -> Self {
        for core in Rc::make_mut(&mut self.cores) {
            core.relation = core.relation.clone().detect_equalities();
        }
        self
    }

    pub fn compute_divs(mut self) -> Self {
        for core in Rc::make_mut(&mut self.cores) {
            core.relation = core.relation.clone().compute_divisions();
        }
        self
    }

    pub fn universe(mut self) -> Self {
        for core in Rc::make_mut(&mut self.cores) {
            core.relation = RelationData::universe(core.relation.space().clone());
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

    pub fn project_out_param_id(mut self, id: &Id) -> Self {
        self.ctx.assert_same(id.ctx());
        for core in Rc::make_mut(&mut self.cores) {
            if let Some(position) = core.params.iter().position(|name| name == id.name()) {
                core.params.remove(position);
                core.relation = core
                    .relation
                    .clone()
                    .project_out(SpaceDim::Param, position, 1);
            }
        }
        self
    }

    pub fn project_out_param_ids(mut self, ids: &[Id]) -> Self {
        for id in ids {
            self.ctx.assert_same(id.ctx());
        }
        let names = ids.iter().map(Id::name).collect::<BTreeSet<_>>();
        for core in Rc::make_mut(&mut self.cores) {
            for position in (0..core.params.len()).rev() {
                if names.contains(core.params[position].as_str()) {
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

    pub fn domain(&self) -> UnionSet<D> {
        self.cores
            .iter()
            .cloned()
            .map(|core| {
                Map::<D, R>::from_core(self.ctx.clone(), core)
                    .domain()
                    .into_union()
            })
            .reduce(UnionSet::union)
            .unwrap_or_else(|| UnionSet {
                ctx: self.ctx.clone(),
                cores: Rc::new(Vec::new()),
                marker: PhantomData,
            })
    }

    pub fn range(&self) -> UnionSet<R> {
        self.cores
            .iter()
            .cloned()
            .map(|core| {
                Map::<D, R>::from_core(self.ctx.clone(), core)
                    .range()
                    .into_union()
            })
            .reduce(UnionSet::union)
            .unwrap_or_else(|| UnionSet {
                ctx: self.ctx.clone(),
                cores: Rc::new(Vec::new()),
                marker: PhantomData,
            })
    }

    pub fn deltas(self) -> UnionSet<Anonymous> {
        self.cores
            .iter()
            .cloned()
            .map(|core| {
                Map::<D, R>::from_core(self.ctx.clone(), core)
                    .deltas()
                    .into_union()
            })
            .reduce(UnionSet::union)
            .unwrap_or_else(|| UnionSet::empty_in(&self.ctx))
    }

    pub fn bind_range(self, tuple: &MultiId<R>) -> UnionSet<D> {
        self.cores
            .iter()
            .cloned()
            .map(|core| {
                Map::<D, R>::from_core(self.ctx.clone(), core)
                    .bind_range(tuple)
                    .into_union()
            })
            .reduce(UnionSet::union)
            .unwrap_or_else(|| UnionSet::empty_in(&self.ctx))
    }

    pub fn domain_map(self) -> UnionMap<Pair<D, R>, D> {
        transform_union(self, Map::domain_map)
    }

    pub fn range_map(self) -> UnionMap<Pair<D, R>, R> {
        transform_union(self, Map::range_map)
    }

    pub fn params(&self) -> UnionSet<Dyn> {
        self.cores
            .iter()
            .cloned()
            .map(|core| {
                Map::<D, R>::from_core(self.ctx.clone(), core)
                    .params()
                    .into_union()
            })
            .reduce(UnionSet::union)
            .unwrap_or_else(|| UnionSet::empty_in(&self.ctx))
    }

    pub fn preimage_domain_multi_aff<X: TupleSpec>(
        self,
        transform: MultiAff<X, D>,
    ) -> UnionMap<X, R> {
        affine_graph(&transform).into_union().apply_range(self)
    }

    pub fn preimage_domain_pw_multi_aff<X: TupleSpec>(
        self,
        transform: PwMultiAff<X, D>,
    ) -> UnionMap<X, R> {
        affine_graph(&transform).into_union().apply_range(self)
    }

    pub fn preimage_domain_multi_pw_aff<X: TupleSpec>(
        self,
        transform: MultiPwAff<X, D>,
    ) -> UnionMap<X, R> {
        affine_graph(&transform).into_union().apply_range(self)
    }

    pub fn preimage_domain_union_pw_multi_aff<X: TupleSpec>(
        self,
        transform: UnionPwMultiAff<X, D>,
    ) -> UnionMap<X, R> {
        transform.as_union_map().apply_range(self)
    }

    pub fn preimage_range_multi_aff<X: TupleSpec>(
        self,
        transform: MultiAff<X, R>,
    ) -> UnionMap<D, X> {
        self.apply_range(affine_graph(&transform).reverse().into_union())
    }

    pub fn preimage_range_pw_multi_aff<X: TupleSpec>(
        self,
        transform: PwMultiAff<X, R>,
    ) -> UnionMap<D, X> {
        self.apply_range(affine_graph(&transform).reverse().into_union())
    }

    pub fn preimage_range_union_pw_multi_aff<X: TupleSpec>(
        self,
        transform: UnionPwMultiAff<X, R>,
    ) -> UnionMap<D, X> {
        self.apply_range(transform.as_union_map().reverse())
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Map<D, R>> + '_ {
        self.cores
            .iter()
            .cloned()
            .map(|core| Map::from_core(self.ctx.clone(), core))
    }

    pub fn maps(&self) -> impl ExactSizeIterator<Item = Map<D, R>> + '_ {
        self.iter()
    }

    pub fn reverse(self) -> UnionMap<R, D> {
        UnionMap {
            ctx: self.ctx.clone(),
            cores: Rc::new(
                self.cores
                    .iter()
                    .cloned()
                    .map(|core| Map::<D, R>::from_core(self.ctx.clone(), core).reverse())
                    .map(|map| (*map.core).clone())
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn apply_range<X: TupleSpec>(self, other: UnionMap<R, X>) -> UnionMap<D, X> {
        self.ctx.assert_same(&other.ctx);
        let mut result: Option<UnionMap<D, X>> = None;
        for left in self.cores.iter() {
            for right in other
                .cores
                .iter()
                .filter(|right| right.domain == left.range)
            {
                let map = Map::<D, R>::from_core(self.ctx.clone(), left.clone())
                    .apply_range(Map::<R, X>::from_core(self.ctx.clone(), right.clone()))
                    .into_union();
                result = Some(match result {
                    Some(existing) => existing.union(map),
                    None => map,
                });
            }
        }
        result.unwrap_or_else(|| UnionMap {
            ctx: self.ctx,
            cores: Rc::new(Vec::new()),
            marker: PhantomData,
        })
    }

    pub fn apply_domain<X: TupleSpec>(self, other: UnionMap<D, X>) -> UnionMap<X, R> {
        other.reverse().apply_range(self)
    }

    pub fn intersect_domain(mut self, domain: UnionSet<D>) -> Self {
        self.ctx.assert_same(domain.ctx());
        let mut result = Vec::new();
        for map in self.cores.iter() {
            for set in domain.cores.iter().filter(|set| set.tuple == map.domain) {
                result.push(
                    (*Map::<D, R>::from_core(self.ctx.clone(), map.clone())
                        .intersect_domain(Set::from_core(self.ctx.clone(), set.clone()))
                        .core)
                        .clone(),
                );
            }
        }
        self.cores = Rc::new(result);
        self
    }

    pub fn intersect_range(mut self, range: UnionSet<R>) -> Self {
        self.ctx.assert_same(range.ctx());
        let mut result = Vec::new();
        for map in self.cores.iter() {
            for set in range.cores.iter().filter(|set| set.tuple == map.range) {
                result.push(
                    (*Map::<D, R>::from_core(self.ctx.clone(), map.clone())
                        .intersect_range(Set::from_core(self.ctx.clone(), set.clone()))
                        .core)
                        .clone(),
                );
            }
        }
        self.cores = Rc::new(result);
        self
    }

    pub fn intersect_domain_union_set(self, domain: UnionSet<D>) -> Self {
        self.intersect_domain(domain)
    }

    pub fn intersect_range_union_set(self, range: UnionSet<R>) -> Self {
        self.intersect_range(range)
    }

    pub fn intersect_domain_space(mut self, space: &Space) -> Self {
        self.cores = Rc::new(
            self.cores
                .iter()
                .filter(|core| tuple_matches_space(&core.domain, space, crate::SpaceTuple::Set))
                .cloned()
                .collect(),
        );
        self
    }

    pub fn intersect_range_space(mut self, space: &Space) -> Self {
        self.cores = Rc::new(
            self.cores
                .iter()
                .filter(|core| tuple_matches_space(&core.range, space, crate::SpaceTuple::Set))
                .cloned()
                .collect(),
        );
        self
    }

    pub fn wrap(self) -> UnionSet<Pair<D, R>> {
        self.cores
            .iter()
            .cloned()
            .map(|core| {
                Map::<D, R>::from_core(self.ctx.clone(), core)
                    .wrap()
                    .into_union()
            })
            .reduce(UnionSet::union)
            .unwrap_or_else(|| UnionSet {
                ctx: self.ctx,
                cores: Rc::new(Vec::new()),
                marker: PhantomData,
            })
    }

    pub fn lexmin(mut self) -> Self {
        let cores = self
            .cores
            .iter()
            .cloned()
            .map(|core| (*Map::<D, R>::from_core(self.ctx.clone(), core).lexmin().core).clone())
            .collect();
        self.cores = Rc::new(cores);
        self
    }

    pub fn lexmax(mut self) -> Self {
        let cores = self
            .cores
            .iter()
            .cloned()
            .map(|core| (*Map::<D, R>::from_core(self.ctx.clone(), core).lexmax().core).clone())
            .collect();
        self.cores = Rc::new(cores);
        self
    }

    pub fn range_product<R2: TupleSpec>(self, other: UnionMap<D, R2>) -> UnionMap<D, Pair<R, R2>> {
        self.ctx.assert_same(&other.ctx);
        let mut result: Option<UnionMap<D, Pair<R, R2>>> = None;
        for left in self.cores.iter() {
            for right in other
                .cores
                .iter()
                .filter(|right| right.domain == left.domain)
            {
                let product = Map::<D, R>::from_core(self.ctx.clone(), left.clone())
                    .range_product(Map::<D, R2>::from_core(self.ctx.clone(), right.clone()))
                    .into_union();
                result = Some(match result {
                    Some(existing) => existing.union(product),
                    None => product,
                });
            }
        }
        result.unwrap_or_else(|| UnionMap {
            ctx: self.ctx,
            cores: Rc::new(Vec::new()),
            marker: PhantomData,
        })
    }

    pub fn domain_product<D2: TupleSpec>(self, other: UnionMap<D2, R>) -> UnionMap<Pair<D, D2>, R> {
        self.ctx.assert_same(&other.ctx);
        let mut result = UnionMap::empty_in(&self.ctx);
        for left in self.cores.iter() {
            for right in other.cores.iter().filter(|right| right.range == left.range) {
                result = result.union(
                    Map::<D, R>::from_core(self.ctx.clone(), left.clone())
                        .domain_product(Map::<D2, R>::from_core(self.ctx.clone(), right.clone()))
                        .into_union(),
                );
            }
        }
        result
    }

    pub fn product<D2: TupleSpec, R2: TupleSpec>(
        self,
        other: UnionMap<D2, R2>,
    ) -> UnionMap<Pair<D, D2>, Pair<R, R2>> {
        self.ctx.assert_same(&other.ctx);
        let mut result: Option<UnionMap<Pair<D, D2>, Pair<R, R2>>> = None;
        for left in self.cores.iter() {
            for right in other.cores.iter() {
                let product = Map::<D, R>::from_core(self.ctx.clone(), left.clone())
                    .product(Map::<D2, R2>::from_core(self.ctx.clone(), right.clone()))
                    .into_union();
                result = Some(match result {
                    Some(existing) => existing.union(product),
                    None => product,
                });
            }
        }
        result.unwrap_or_else(|| UnionMap {
            ctx: self.ctx,
            cores: Rc::new(Vec::new()),
            marker: PhantomData,
        })
    }

    pub fn coalesce(mut self) -> Self {
        let mut cores = Vec::<MapCore>::new();
        for mut core in self.cores.iter().cloned() {
            core.relation = core.relation.coalesce();
            if core.relation.is_empty() {
                continue;
            }
            if let Some(existing) = cores
                .iter_mut()
                .find(|existing| existing.domain == core.domain && existing.range == core.range)
            {
                let params = align_params(&existing.params, &core.params);
                let space = map_space(&self.ctx, &params, &core.domain, &core.range);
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
}

impl<D: TupleSpec, R: TupleSpec> UnionMap<D, R> {
    pub fn from_domain_and_range(domain: UnionSet<D>, range: UnionSet<R>) -> Self {
        domain.ctx().assert_same(range.ctx());
        let ctx = domain.ctx().clone();
        let mut cores = Vec::new();
        for domain_core in domain.cores.iter() {
            for range_core in range.cores.iter() {
                let params = align_params(&domain_core.params, &range_core.params);
                let space = map_space(&ctx, &params, &domain_core.tuple, &range_core.tuple);
                let mut domain_map = domain_core
                    .params
                    .iter()
                    .map(|name| {
                        params
                            .iter()
                            .position(|parameter| parameter == name)
                            .unwrap()
                    })
                    .collect::<Vec<_>>();
                domain_map
                    .extend((0..domain_core.tuple.arity()).map(|position| params.len() + position));
                let mut range_map = range_core
                    .params
                    .iter()
                    .map(|name| {
                        params
                            .iter()
                            .position(|parameter| parameter == name)
                            .unwrap()
                    })
                    .collect::<Vec<_>>();
                range_map.extend(
                    (0..range_core.tuple.arity())
                        .map(|position| params.len() + domain_core.tuple.arity() + position),
                );
                cores.push(MapCore {
                    params,
                    domain: domain_core.tuple.clone(),
                    range: range_core.tuple.clone(),
                    relation: domain_core
                        .relation
                        .clone()
                        .remap_visible(space.clone(), &domain_map)
                        .intersect(range_core.relation.clone().remap_visible(space, &range_map)),
                });
            }
        }
        UnionMap::from_cores(ctx, cores)
    }
}

impl<D: TupleSpec> UnionMap<D, Anonymous> {
    pub fn from_domain(domain: UnionSet<D>) -> Self {
        let ctx = domain.ctx().clone();
        let cores = domain
            .cores
            .iter()
            .map(|core| {
                let range = TupleShape::Flat {
                    name: None,
                    arity: 0,
                };
                let space = map_space(&ctx, &core.params, &core.tuple, &range);
                MapCore {
                    params: core.params.clone(),
                    domain: core.tuple.clone(),
                    range,
                    relation: core.relation.clone().reset_space(space),
                }
            })
            .collect();
        UnionMap::from_cores(ctx, cores)
    }
}

impl<R: TupleSpec> UnionMap<Anonymous, R> {
    pub fn from_range(range: UnionSet<R>) -> Self {
        let ctx = range.ctx().clone();
        let cores = range
            .cores
            .iter()
            .map(|core| {
                let domain = TupleShape::Flat {
                    name: None,
                    arity: 0,
                };
                let space = map_space(&ctx, &core.params, &domain, &core.tuple);
                MapCore {
                    params: core.params.clone(),
                    domain,
                    range: core.tuple.clone(),
                    relation: core.relation.clone().reset_space(space),
                }
            })
            .collect();
        UnionMap::from_cores(ctx, cores)
    }
}

impl<D: TupleSpec, R: TupleSpec> UnionMap<D, R> {
    pub fn from_union_pw_multi_aff(value: UnionPwMultiAff<D, R>) -> Self {
        value.as_union_map()
    }

    pub fn domain_map_union_pw_multi_aff(value: &UnionPwMultiAff<D, R>) -> UnionMap<Pair<D, R>, D> {
        value.as_union_map().domain_map()
    }
}

impl<D: TupleSpec> UnionMap<D, Dyn> {
    pub fn from_multi_union_pw_aff(value: MultiUnionPwAff<D, Dyn>) -> Self {
        value.as_union_map()
    }

    pub fn eq_at_multi_union_pw_aff(self, value: &MultiUnionPwAff<D, Dyn>) -> Self {
        self.intersect(value.as_union_map())
    }
}

impl<A: TupleSpec, B: TupleSpec, R: TupleSpec> UnionMap<Pair<A, B>, R> {
    pub fn curry(self) -> UnionMap<A, Pair<B, R>> {
        transform_union(self, Map::curry)
    }

    pub fn domain_factor_domain(self) -> UnionMap<A, R> {
        transform_union(self, Map::domain_factor_domain)
    }

    pub fn domain_factor_range(self) -> UnionMap<B, R> {
        transform_union(self, Map::domain_factor_range)
    }

    pub fn domain_reverse(self) -> UnionMap<Pair<B, A>, R> {
        transform_union(self, Map::domain_reverse)
    }

    pub fn intersect_domain_factor_domain(self, factor: UnionSet<A>) -> Self {
        let ctx = self.ctx.clone();
        transform_union(self, |map| {
            let tuple = pair_parts(&map.core.domain).0.clone();
            let factor = matching_union_set(&ctx, &factor, &tuple);
            map.intersect_domain_factor_domain(factor)
        })
    }

    pub fn intersect_domain_factor_range(self, factor: UnionSet<B>) -> Self {
        let ctx = self.ctx.clone();
        transform_union(self, |map| {
            let tuple = pair_parts(&map.core.domain).1.clone();
            let factor = matching_union_set(&ctx, &factor, &tuple);
            map.intersect_domain_factor_range(factor)
        })
    }

    pub fn intersect_domain_wrapped_domain_union_set(self, domain: UnionSet<Pair<A, B>>) -> Self {
        self.intersect_domain(domain)
    }
}

impl<D: TupleSpec, A: TupleSpec, B: TupleSpec> UnionMap<D, Pair<A, B>> {
    pub fn range_factor_domain(self) -> UnionMap<D, A> {
        transform_union(self, Map::range_factor_domain)
    }

    pub fn range_factor_range(self) -> UnionMap<D, B> {
        transform_union(self, Map::range_factor_range)
    }

    pub fn range_reverse(self) -> UnionMap<D, Pair<B, A>> {
        transform_union(self, Map::range_reverse)
    }

    pub fn uncurry(self) -> UnionMap<Pair<D, A>, B> {
        transform_union(self, Map::uncurry)
    }

    pub fn intersect_range_factor_domain(self, factor: UnionSet<A>) -> Self {
        let ctx = self.ctx.clone();
        transform_union(self, |map| {
            let tuple = pair_parts(&map.core.range).0.clone();
            let factor = matching_union_set(&ctx, &factor, &tuple);
            map.intersect_range_factor_domain(factor)
        })
    }

    pub fn intersect_range_factor_range(self, factor: UnionSet<B>) -> Self {
        let ctx = self.ctx.clone();
        transform_union(self, |map| {
            let tuple = pair_parts(&map.core.range).1.clone();
            let factor = matching_union_set(&ctx, &factor, &tuple);
            map.intersect_range_factor_range(factor)
        })
    }

    pub fn intersect_range_wrapped_domain_union_set(self, range: UnionSet<Pair<A, B>>) -> Self {
        self.intersect_range(range)
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec, D: TupleSpec> UnionMap<Pair<A, B>, Pair<C, D>> {
    pub fn factor_domain(self) -> UnionMap<A, C> {
        transform_union(self, Map::factor_domain)
    }

    pub fn factor_range(self) -> UnionMap<B, D> {
        transform_union(self, Map::factor_range)
    }

    pub fn zip(self) -> UnionMap<Pair<A, C>, Pair<B, D>> {
        transform_union(self, Map::zip)
    }
}

impl<S: TupleSpec> UnionMap<S, S> {
    pub fn fixed_power_val(self, exponent: &Val) -> Self {
        self.ctx.assert_same(exponent.ctx());
        let integer = exponent
            .as_integer()
            .expect("fixed union-map power requires a finite integer exponent");
        let exponent = usize::try_from(integer)
            .expect("fixed union-map power requires a nonnegative exponent that fits usize");
        if exponent == 0 {
            return self.domain().identity();
        }
        let factor = self.clone();
        let mut result = self;
        for _ in 1..exponent {
            result = result.apply_range(factor.clone());
        }
        result
    }
}

fn matching_union_set<S: TupleSpec>(
    ctx: &Context,
    union: &UnionSet<S>,
    tuple: &TupleShape,
) -> Set<S> {
    let core = union
        .cores
        .iter()
        .filter(|core| &core.tuple == tuple)
        .cloned()
        .reduce(|mut left, right| {
            let params = align_params(&left.params, &right.params);
            let space = crate::relation::set_space(ctx, &params, tuple);
            left.relation = left
                .relation
                .align_parameters(&left.params, &params, space.clone())
                .union(
                    right
                        .relation
                        .align_parameters(&right.params, &params, space),
                );
            left.params = params;
            left
        })
        .unwrap_or_else(|| {
            let params = union.cores.iter().fold(Vec::new(), |params, core| {
                align_params(&params, &core.params)
            });
            let space = crate::relation::set_space(ctx, &params, tuple);
            SetCore {
                params,
                tuple: tuple.clone(),
                relation: RelationData::empty(space),
            }
        });
    Set::from_core(ctx.clone(), core)
}

fn transform_union<D: TupleSpec, R: TupleSpec, D2: TupleSpec, R2: TupleSpec>(
    union: UnionMap<D, R>,
    mut transform: impl FnMut(Map<D, R>) -> Map<D2, R2>,
) -> UnionMap<D2, R2> {
    let cores = union
        .cores
        .iter()
        .cloned()
        .map(|core| transform(Map::from_core(union.ctx.clone(), core)))
        .map(|map| (*map.core).clone())
        .collect();
    UnionMap::from_cores(union.ctx, cores)
}

impl UnionMap<Dyn, Dyn> {
    pub fn try_exact<D2: crate::TupleSchema, R2: crate::TupleSchema>(
        self,
    ) -> Result<UnionMap<crate::Exact<D2>, crate::Exact<R2>>, crate::TupleCheckError<Self>> {
        let mismatch = self.cores.iter().find_map(|core| {
            let space = map_space(&self.ctx, &core.params, &core.domain, &core.range);
            let domain_matches = D2::matches(&space, crate::SpaceTuple::In);
            let range_matches = R2::matches(&space, crate::SpaceTuple::Out);
            (!(domain_matches && range_matches)).then(|| {
                let tuple = if !domain_matches {
                    crate::SpaceTuple::In
                } else {
                    crate::SpaceTuple::Out
                };
                (
                    if !domain_matches {
                        std::any::type_name::<D2>()
                    } else {
                        std::any::type_name::<R2>()
                    },
                    space.tuple_name(tuple).map(ToOwned::to_owned),
                    space.tuple_dim(tuple),
                )
            })
        });
        if let Some((expected, actual_name, actual_arity)) = mismatch {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(expected),
                actual_name,
                actual_arity,
            })
        } else {
            Ok(UnionMap {
                ctx: self.ctx,
                cores: self.cores,
                marker: PhantomData,
            })
        }
    }
}

impl<D: 'static, R: 'static> UnionMap<crate::Role<D>, crate::Role<R>> {
    pub fn try_fix_arities<const ND: usize, const NR: usize>(
        self,
    ) -> Result<UnionMap<crate::Fixed<D, ND>, crate::Fixed<R, NR>>, crate::TupleCheckError<Self>>
    {
        let mismatch = self.cores.iter().find_map(|core| {
            let space = map_space(&self.ctx, &core.params, &core.domain, &core.range);
            let domain_arity = space.tuple_dim(crate::SpaceTuple::In);
            let range_arity = space.tuple_dim(crate::SpaceTuple::Out);
            (domain_arity != ND || range_arity != NR).then(|| {
                let (tuple, expected) = if domain_arity != ND {
                    (crate::SpaceTuple::In, ND)
                } else {
                    (crate::SpaceTuple::Out, NR)
                };
                (
                    expected,
                    space.tuple_name(tuple).map(ToOwned::to_owned),
                    space.tuple_dim(tuple),
                )
            })
        });
        if let Some((expected, actual_name, actual_arity)) = mismatch {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(expected),
                actual_name,
                actual_arity,
            })
        } else {
            Ok(UnionMap {
                ctx: self.ctx,
                cores: self.cores,
                marker: PhantomData,
            })
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Parse for UnionMap<D, R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let cores = parse_maps(ctx, crate::formula::parse_document(source)?)?;
        if cores.iter().any(|core| {
            let space = map_space(ctx, &core.params, &core.domain, &core.range);
            !D::matches(&space, crate::SpaceTuple::In)
                || !R::matches(&space, crate::SpaceTuple::Out)
        }) {
            return Err(ParseError::new(
                0,
                format!(
                    "union map tuples do not match domain {:?} and range {:?}",
                    D::expectation(),
                    R::expectation()
                ),
            ));
        }
        Ok(Self {
            ctx: ctx.clone(),
            cores: Rc::new(cores),
            marker: PhantomData,
        })
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for UnionMap<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_union_maps(&self.cores))
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for UnionMap<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_union_maps(&self.cores))
    }
}

impl<D: TupleSpec, R: TupleSpec> BitOr for UnionMap<D, R> {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl<D: TupleSpec, R: TupleSpec> BitAnd for UnionMap<D, R> {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self::Output {
        self.intersect(rhs)
    }
}
