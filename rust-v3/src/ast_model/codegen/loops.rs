use super::{
    AstBuild, Graft, coordinate_mapping, graft, invalid, map_space, order_executed, set_space,
};
use crate::int::Int;
use crate::{
    Aff, AstExpr, AstNode, AstOp, BasicSet, IntVec, IslResult, LocalSpace, Map, MapDim, MultiAff,
    MultiPwAff, PwAff, PwMultiAff, Set, SetDim, StrideInfo, UnionMap, UnionSet, Val,
};
use std::rc::Rc;

impl AstBuild {
    pub(super) fn generate_region(
        &self,
        executed: UnionMap,
        bounds: BasicSet,
    ) -> IslResult<Vec<Graft>> {
        let count = executed.len();
        let executed = executed.intersect_domain(UnionSet::from_basic_set(bounds.clone()))?;
        let executed = order_executed(executed, count)?;
        if executed.is_empty()? {
            return Ok(Vec::new());
        }
        let domain = executed.clone().domain()?.as_set()?;
        let domain = self.eliminate_inner(self.specialize(domain)?.compute_divs()?)?;
        if domain.is_disjoint_from(self.context())? {
            return Ok(Vec::new());
        }
        let stride = domain.stride_info(self.0.depth)?;
        self.scale_and_create_loop(executed, domain, bounds, stride)
    }

    fn scale_and_create_loop(
        &self,
        mut executed: UnionMap,
        mut domain: Set,
        mut bounds: BasicSet,
        mut stride: StrideInfo,
    ) -> IslResult<Vec<Graft>> {
        let mut build = self.clone();
        let stride_value = stride.stride();
        if self.ctx().ast_build_scale_strides() && !stride_value.is_one() {
            let step = stride_value.clone().into_integer();
            let offset = stride.offset().clone().scale_down_val(stride_value.clone());
            let divisor = offset
                .finite_parts()
                .ok_or_else(|| invalid("invalid stride offset"))?
                .0;
            if step.mod_floor(divisor).is_zero() {
                let factor = self.legal_scale(&executed, &step / divisor)?;
                if factor > Int::one() {
                    let factor = Val::from_integer(self.ctx(), factor);
                    let space = self.context().space();
                    let identity = coordinate_mapping(space, space, 0)?;
                    let mut coordinates: Vec<_> = identity.iter().cloned().collect();
                    let i = self.0.depth;
                    coordinates[i] = coordinates[i].clone().scale_val(factor.clone());
                    let scaled = MultiAff::new(map_space(space, space)?, coordinates);
                    bounds = bounds.preimage_multi_aff(scaled.clone())?;
                    domain = domain.preimage_multi_aff(scaled.clone())?;
                    let scaling =
                        UnionMap::from_map(Map::from_multi_aff(scaled.clone())?).reverse()?;
                    let count = executed.len();
                    executed = order_executed(executed.apply_domain(scaling.clone())?, count)?;
                    let state = Rc::make_mut(&mut build.0);
                    state.options = state.options.clone().apply_domain(scaling)?;
                    state.internal_to_input = state
                        .internal_to_input
                        .take()
                        .map(|mapping| mapping.pullback_multi_aff(scaled));
                    stride = StrideInfo::new(
                        stride_value / factor.clone(),
                        stride.offset().clone().scale_down_val(factor),
                    );
                }
            }
        }
        Rc::make_mut(&mut build.0).stride = Some(stride);
        build.create_loop(executed, domain, bounds)
    }

    fn legal_scale(&self, executed: &UnionMap, mut factor: Int) -> IslResult<Int> {
        for map in executed.entries() {
            self.ctx().check_tick()?;
            let column = 1 + map.space().n_param() + self.0.depth;
            for basic in map.basic_maps() {
                for constraint in basic.constraints() {
                    self.ctx().check_tick()?;
                    let row = constraint.coefficients().into_values();
                    if constraint.involves_column(column) {
                        for (i, coefficient) in row.iter().enumerate().skip(1) {
                            self.ctx().check_tick()?;
                            if i != column {
                                factor = factor.gcd(coefficient);
                            }
                        }
                    }
                    if factor == Int::one() {
                        return Ok(factor);
                    }
                }
            }
        }
        Ok(factor)
    }
}

struct LoopBounds {
    lower: Vec<PwAff>,
    upper: Vec<PwAff>,
    upper_constraints: Set,
    enforced: BasicSet,
}

impl AstBuild {
    fn prepare_loop(
        &self,
        mut executed: UnionMap,
        mut bounds: BasicSet,
        geometry: &StrideInfo,
    ) -> IslResult<(Self, UnionMap, BasicSet)> {
        self.ctx().check_tick()?;
        let stride = geometry.stride();
        let offset = geometry.offset();
        let depth = self.0.depth;
        let space = self.context().space();
        if let Some(values) = &self.0.values {
            bounds = bounds.preimage_multi_aff(values.clone())?;
        }
        let stride_set = self.stride_constraint(&stride, offset)?;
        let loop_domain = Set::from_basic_set(bounds.clone());
        let restricted = loop_domain
            .clone()
            .intersect(self.context().clone())?
            .intersect(stride_set.clone())?;
        let iterator = iterator_map(restricted, depth)?;
        let value = if iterator.is_single_valued()? {
            Some(
                self.gist_pw_aff(iterator_value(
                    PwMultiAff::from_map(iterator)?.expect("expected a unique result"),
                )?)?
                .coalesce()?,
            )
        } else {
            None
        };
        let affine_value = value
            .as_ref()
            .filter(|value| value.len() == 1)
            .and_then(|value| value.pieces().next())
            .map(|(_, affine)| affine);
        let mut sub = self.clone();
        let sub_state = Rc::make_mut(&mut sub.0);
        sub_state.value.clone_from(&value);
        if let Some(affine) = affine_value {
            let mut values = if let Some(current) = &self.0.values {
                current.iter().cloned().collect::<Vec<_>>()
            } else {
                coordinate_mapping(space, space, 0)?
                    .iter()
                    .cloned()
                    .collect()
            };
            values[depth] = affine;
            let values = MultiAff::new(map_space(space, space)?, values);
            let count = executed.len();
            executed = order_executed(executed.preimage_domain_multi_aff(values.clone())?, count)?;
            sub_state.values = Some(values);
            sub_state.eliminated[depth] = true;
            let projected = loop_domain
                .eliminate(SetDim::Set, depth, 1)?
                .compute_divs()?;
            sub_state.context = self.context().clone().intersect(projected.clone())?;
            sub_state.pending = sub_state.pending.clone().intersect(projected)?;
        } else {
            sub_state.context = sub_state
                .context
                .clone()
                .intersect(loop_domain)?
                .intersect(stride_set.clone())?;
            if value.is_none() {
                if let Some(values) = &self.0.values {
                    bounds = bounds.preimage_multi_aff(values.clone())?;
                }
                bounds = bounds.gist(self.context().clone().simple_hull()?)?;
            }
            let independent =
                bounds
                    .clone()
                    .drop_constraints_involving_dims(SetDim::Set, depth, 1)?;
            sub_state.pending = sub_state
                .pending
                .clone()
                .intersect(Set::from_basic_set(independent))?;
            sub_state.generated = sub_state
                .generated
                .clone()
                .intersect(stride_set)?
                .intersect(constraints_involving(&bounds, depth)?)?;
        }
        Ok((sub, executed, bounds))
    }

    fn create_loop(
        &self,
        executed: UnionMap,
        domain: Set,
        bounds: BasicSet,
    ) -> IslResult<Vec<Graft>> {
        let domain = self.eliminate_divs(domain)?.detect_equalities()?;
        let hull = domain.clone().unshifted_simple_hull()?;
        let bounds = bounds.intersect(hull)?.remove_redundancies()?;
        let geometry = self
            .0
            .stride
            .as_ref()
            .ok_or_else(|| invalid("missing loop stride"))?;
        let (sub, executed, bounds) = self.prepare_loop(executed, bounds, geometry)?;
        let stride = geometry.stride();
        let offset = geometry.offset();
        let depth = self.0.depth;
        let degenerate = sub.0.value.is_some();
        let mut body_build = sub.clone().with_executed(executed.clone());
        Rc::make_mut(&mut body_build.0).depth += 1;
        let emits_loop = !sub.0.eliminated[depth];
        let annotation = if emits_loop && let Some(callback) = &self.0.callbacks.before_each_for {
            let annotation = callback(&body_build)?;
            self.ctx().assert_same(annotation.ctx());
            self.ctx().check_tick()?;
            Some(annotation)
        } else {
            None
        };
        let mut children = body_build.generate_level(executed)?;
        if children.is_empty() {
            return Ok(Vec::new());
        }
        let enforced = self.extract_shared_enforced(&children)?;
        let guard = sub
            .0
            .pending
            .clone()
            .gist(Set::from_basic_set(enforced.clone()).intersect(sub.0.generated.clone())?)?;
        let hoisted = graft::hoist(self, &children)?;
        if hoisted.n_basic_set() > 1 {
            graft::gist_guards(&mut children, &hoisted)?;
        }
        let mut guard = guard.intersect(hoisted)?;
        if emits_loop && (!stride.is_one() || degenerate) {
            let mut implied = self.stride_constraint(&stride, offset)?;
            if degenerate {
                implied = implied.intersect(constraints_involving(&bounds, depth)?)?;
            }
            let implied = implied.eliminate(SetDim::Set, depth, 1)?;
            let implied = self.specialize(implied)?.gist(self.context().clone())?;
            guard = guard.intersect(implied)?;
        }
        let mut graft = graft::from_children(self, &sub, children, guard.clone(), enforced)?;
        if emits_loop {
            let build = self.clone().replace_pending(guard)?;
            let (node, loop_enforced) = build.make_for(&domain, &bounds, &sub, graft.node)?;
            graft.node = node.set_annotation(annotation);
            graft.enforced = graft.enforced.intersect(loop_enforced)?;
            if let Some(callback) = &self.0.callbacks.after_each_for {
                graft.node = callback(graft.node, &body_build)?;
                self.ctx().assert_same(graft.node.ctx());
                self.ctx().check_tick()?;
            }
        }
        Ok(vec![graft])
    }

    pub(super) fn stride_constraint(&self, stride: &Val, offset: &Aff) -> IslResult<Set> {
        let space = self.context().space();
        if stride.is_one() {
            return Ok(Set::universe(set_space(space)?));
        }
        let iterator =
            Aff::var_on_domain(LocalSpace::from(space.clone()), SetDim::Set, self.0.depth);
        let difference = offset.clone().sub(iterator).mod_val(stride.clone());
        Ok(Set::from_basic_set(difference.zero_basic_set()?))
    }

    fn make_for(
        &self,
        domain: &Set,
        bounds: &BasicSet,
        sub: &Self,
        body: AstNode,
    ) -> IslResult<(AstNode, BasicSet)> {
        let iterator = self.iterators()[self.0.depth].clone();
        if let Some(value) = &sub.0.value {
            let init = self.lower_pw_aff(value.clone())?;
            let universe = BasicSet::universe(bounds.set_space());
            return Ok((AstNode::degenerate_for(iterator, init, body), universe));
        }
        let geometry = sub
            .0
            .stride
            .as_ref()
            .ok_or_else(|| invalid("missing loop stride"))?;
        let stride = geometry.stride();
        let mut bounds = self.extract_bounds(domain, bounds, &stride, geometry.offset())?;
        let init = self.reduce_bounds(AstOp::Max, &bounds.lower)?;
        let reference = AstExpr::identifier(iterator.clone());
        let condition = if bounds.upper.is_empty() {
            self.lower_set(&bounds.upper_constraints)?
        } else {
            let negative = bounds.upper.iter().all(|bound| {
                bound.pieces().all(|(_, affine)| {
                    affine
                        .finite_parts()
                        .is_some_and(|(_, row)| row[0] < Int::zero())
                })
            });
            if negative {
                for bound in &mut bounds.upper {
                    self.ctx().check_tick()?;
                    *bound = bound.clone().add(PwAff::from_aff(Aff::val_on_domain(
                        LocalSpace::from(domain.space().clone()),
                        1,
                    )))?;
                }
            }
            let bound = self.reduce_bounds(AstOp::Min, &bounds.upper)?;
            if negative {
                reference.lt(bound)
            } else {
                reference.le(bound)
            }
        };
        let node = AstNode::for_node(iterator, init, condition, AstExpr::integer(stride), body);
        Ok((node, bounds.enforced))
    }

    fn extract_bounds(
        &self,
        domain: &Set,
        bounds: &BasicSet,
        stride: &Val,
        offset: &Aff,
    ) -> IslResult<LoopBounds> {
        let depth = self.0.depth;
        let space = bounds.set_space();
        let local = bounds.local_space();
        let column = 1 + local.space().n_param() + depth;
        let mut lower = Vec::new();
        let mut upper = Vec::new();
        let mut upper_constraints = Vec::new();
        for constraint in bounds.try_constraints_without_div_definitions()? {
            self.ctx().check_tick()?;
            let mut row = constraint.coefficients().into_values();
            if row[column].is_zero() {
                continue;
            }
            let mut coefficient = std::mem::replace(&mut row[column], Int::zero());
            let is_lower = coefficient > Int::zero();
            if is_lower {
                row.iter_mut().for_each(Int::neg_assign);
            } else {
                coefficient = -coefficient;
            }
            let affine = Aff::from_coefficients(
                local.clone(),
                Val::from_integer(self.ctx(), coefficient),
                IntVec::from_ints(self.ctx(), row),
            )
            .normalize();
            if is_lower {
                let mut affine = affine.ceil();
                if !stride.is_one() {
                    affine = affine
                        .sub(offset.clone())
                        .scale_down_val(stride.clone())
                        .ceil()
                        .scale_val(stride.clone())
                        .add(offset.clone());
                }
                lower.push(PwAff::from_aff(affine.gist(self.context().clone())?));
            } else {
                upper.push(PwAff::from_aff(affine.floor()));
                upper_constraints.push(constraint);
            }
        }
        let derive_lower = lower.is_empty();
        let derive_upper = upper.is_empty();
        if derive_lower {
            let strided = domain
                .clone()
                .intersect(self.stride_constraint(stride, offset)?)?;
            lower.push(self.exact_bound(&strided, false)?);
        } else if !stride.is_one() {
            self.remove_redundant_bounds(&mut lower)?;
        }
        let use_list = if derive_upper {
            has_upper_bound(domain, depth)?
        } else {
            self.ctx().ast_build_atomic_upper_bound()
        };
        let mut upper_set = BasicSet::universe(space.clone());
        if !use_list {
            for constraint in upper_constraints {
                let bound = BasicSet::try_from_constraint(constraint)?;
                upper_set = upper_set.intersect(bound)?;
            }
        }
        let upper_constraints = Set::from_basic_set(upper_set);
        let enforced = if derive_lower || derive_upper {
            BasicSet::universe(space)
        } else if use_list {
            self.bounds_enforced(&lower, &upper)?
        } else {
            self.bounds_enforced_from_set(&lower, &upper_constraints)?
        };
        if use_list && derive_upper {
            upper.push(self.exact_bound(domain, true)?);
        }
        if !use_list {
            upper.clear();
        }
        Ok(LoopBounds {
            lower,
            upper,
            upper_constraints,
            enforced,
        })
    }

    fn bounds_enforced(&self, lower: &[PwAff], upper: &[PwAff]) -> IslResult<BasicSet> {
        let mut enforced = Set::universe(set_space(self.context().space())?);
        for low in lower {
            for high in upper {
                self.ctx().check_tick()?;
                let between = low.clone().le_set(high.clone())?;
                enforced = enforced.intersect(between)?;
            }
        }
        enforced.simple_hull().map_err(Into::into)
    }

    fn bounds_enforced_from_set(&self, lower: &[PwAff], upper: &Set) -> IslResult<BasicSet> {
        let space = upper.space();
        let identity = coordinate_mapping(space, space, 0)?;
        let mut enforced = BasicSet::universe(set_space(space)?);
        let mut coordinates: Vec<_> = identity.iter().cloned().map(PwAff::from_aff).collect();
        for bound in lower {
            coordinates[self.0.depth] = bound.clone().ceil()?;
            let map = MultiPwAff::new(map_space(space, space)?, coordinates.clone(), None);
            let preimage = upper
                .clone()
                .preimage_pw_multi_aff(PwMultiAff::from_multi_pw_aff(map)?)?;
            enforced = enforced.intersect(preimage.simple_hull()?)?;
        }
        Ok(enforced)
    }

    fn gist_pw_aff(&self, mut value: PwAff) -> IslResult<PwAff> {
        if let Some(values) = &self.0.values {
            value = value.pullback_multi_aff(values.clone())?;
        }
        value.gist(self.context().clone()).map_err(Into::into)
    }

    pub(super) fn exact_bound(&self, domain: &Set, upper: bool) -> IslResult<PwAff> {
        let map = iterator_map(domain.clone(), self.0.depth)?;
        let value = if upper {
            map.lexmax_pw_multi_aff()?
        } else {
            map.lexmin_pw_multi_aff()?
        };
        self.gist_pw_aff(iterator_value(value)?)?
            .coalesce()
            .map_err(Into::into)
    }

    fn remove_redundant_bounds(&self, bounds: &mut Vec<PwAff>) -> IslResult<()> {
        bounds.sort_by(compare_bounds);
        for i in (0..bounds.len()).rev() {
            self.ctx().check_tick()?;
            if bounds.len() == 1 {
                break;
            }
            let mut needed = self.context().clone();
            for (j, bound) in bounds.iter().enumerate() {
                self.ctx().check_tick()?;
                if i != j {
                    needed = needed.intersect(bounds[i].clone().gt_set(bound.clone())?)?;
                }
            }
            if needed.is_empty()? {
                bounds.remove(i);
            }
        }
        Ok(())
    }

    fn reduce_bounds(&self, op: AstOp, bounds: &[PwAff]) -> IslResult<AstExpr> {
        let mut bounds = bounds.to_vec();
        bounds.sort_by(compare_bounds);
        let expressions = bounds
            .into_iter()
            .map(|bound| self.lower_pw_aff(bound))
            .collect::<IslResult<Vec<_>>>()?;
        match expressions.as_slice() {
            [] => Err(invalid("loop has no lower bound")),
            [one] => Ok(one.clone()),
            _ => Ok(AstExpr::operation(op, expressions)),
        }
    }
}

fn constraints_involving(basic: &BasicSet, depth: usize) -> IslResult<Set> {
    Ok(Set::from_basic_set(
        basic
            .clone()
            .drop_constraints_not_involving_dims(SetDim::Set, depth, 1)?,
    ))
}

pub(super) fn iterator_map(set: Set, depth: usize) -> IslResult<Map> {
    Map::from_domain(set)
        .add_range_dims(1)
        .equate(MapDim::In, depth, MapDim::Out, 0)?
        .eliminate(MapDim::In, depth, 1)
        .map_err(Into::into)
}

fn iterator_value(value: PwMultiAff) -> IslResult<PwAff> {
    Ok(MultiPwAff::from_pw_multi_aff(value)?.at(0))
}

fn compare_bounds(left: &PwAff, right: &PwAff) -> std::cmp::Ordering {
    left.space()
        .cmp(right.space())
        .then_with(|| left.len().cmp(&right.len()))
        .then_with(|| {
            left.pieces()
                .zip(right.pieces())
                .map(|((left_domain, left), (right_domain, right))| {
                    graft::compare_guard(&left_domain, &right_domain)
                        .then_with(|| compare_affines(&left, &right))
                })
                .find(|order| !order.is_eq())
                .unwrap_or(std::cmp::Ordering::Equal)
        })
}

fn compare_affines(left: &Aff, right: &Aff) -> std::cmp::Ordering {
    let (Some((left_den, left_coeff)), Some((right_den, right_coeff))) =
        (left.finite_parts(), right.finite_parts())
    else {
        return std::cmp::Ordering::Equal;
    };
    left.local_space()
        .space()
        .cmp(right.local_space().space())
        .then_with(|| left.local_space().cmp_divisions(right.local_space()))
        .then_with(|| {
            left_coeff
                .iter()
                .rposition(|v| !v.is_zero())
                .cmp(&right_coeff.iter().rposition(|v| !v.is_zero()))
        })
        .then_with(|| left_den.cmp(right_den))
        .then_with(|| left_coeff.cmp(right_coeff))
}

fn has_upper_bound(domain: &Set, depth: usize) -> IslResult<bool> {
    for basic in domain.basic_sets() {
        domain.ctx().check_tick()?;
        if !basic.dim_has_upper_bound(SetDim::Set, depth)? {
            return Ok(false);
        }
    }
    Ok(true)
}
