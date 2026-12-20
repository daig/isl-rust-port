use super::loops::iterator_map;
use super::{
    AstBuild, Graft, coalesce_preserve, coordinate_mapping, dimensions, graft, invalid, map_space,
    order_executed, set_space,
};
use crate::int::Int;
use crate::{
    Aff, AstLoopType, BasicMap, BasicSet, Constraint, IntVec, IslResult, Map, MapDim, MultiAff,
    PwMultiAff, ScheduleNode, Set, SetDim, Space, SpaceTuple, UnionMap, UnionSet, Val,
};

impl AstBuild {
    fn tree_base(
        &self,
        executed: &UnionMap,
        domain: Set,
        kind: AstLoopType,
    ) -> IslResult<Vec<Graft>> {
        if kind == AstLoopType::Unroll {
            let mut result = Vec::new();
            for bounds in self.unroll_regions(domain)? {
                result.extend(self.generate_region(executed.clone(), bounds)?);
            }
            return Ok(result);
        }
        let regions = if kind == AstLoopType::Separate {
            self.separate_regions(executed, domain.space())?
        } else {
            let domain = coalesce_preserve(self.eliminate_for_bounds(domain)?)?;
            if kind == AstLoopType::Atomic || self.pure_outer_disjunction(&domain)? {
                vec![domain.try_unshifted_simple_hull()?]
            } else {
                domain.try_make_disjoint()?.basic_sets().collect()
            }
        };
        self.generate_parallel_regions(executed, regions)
    }

    fn pure_outer_disjunction(&self, domain: &Set) -> IslResult<bool> {
        if domain.n_basic_set() <= 1 {
            return Ok(false);
        }
        let depth = self.0.depth;
        let inner = domain.clone().try_drop_constraints_not_involving_dims(
            SetDim::Set,
            depth,
            dimensions(domain.space()) - depth,
        )?;
        let hull = Set::from_basic_set(inner.clone().try_plain_unshifted_simple_hull()?);
        inner.try_plain_is_equal(&hull)
    }

    pub(super) fn isolate_domain(&self, band: &ScheduleNode) -> IslResult<Set> {
        let domain = self.context().space();
        let mut isolated = Set::empty(set_space(domain)?);
        for option in band.band_ast_build_options().entries() {
            self.ctx().check_tick()?;
            if option.space().tuple_name(SpaceTuple::Set) == Some("isolate")
                && dimensions(option.space()) == dimensions(domain)
            {
                isolated = isolated.try_union(self.input_constraint(&option.try_flatten()?)?)?;
            }
        }
        Ok(isolated)
    }

    pub(super) fn tree_regions(
        &self,
        band: &ScheduleNode,
        executed: &UnionMap,
        domain: Set,
    ) -> IslResult<Vec<Graft>> {
        let depth = self.0.depth;
        let position = depth - self.0.outer_pos;
        let ordinary = self.0.loop_types[position];
        let isolated = self
            .0
            .isolated
            .as_ref()
            .ok_or_else(|| invalid("missing isolation domain"))?;
        let isolated = isolated.clone().try_intersect(domain.clone())?;
        if self.specialize(isolated.clone())?.try_is_empty()? {
            return self.tree_base(executed, domain, ordinary);
        }
        let isolated = Set::from_basic_set(self.eliminate(isolated)?.try_unshifted_simple_hull()?);
        let mut relative = Map::universe(map_space(domain.space(), domain.space())?);
        for i in 0..depth {
            relative = relative.try_equate(MapDim::In, i, MapDim::Out, i)?;
        }
        let relative = relative.try_order_gt(MapDim::In, depth, MapDim::Out, depth)?;
        let before = isolated.clone().try_apply(relative.clone())?;
        let after = isolated.clone().try_apply(relative.reverse())?;
        let remainder = domain.try_subtract(isolated.clone())?;
        let isolated_type = band.band_member_isolate_ast_loop_type(position);
        let only_after =
            !remainder.try_is_disjoint_from(&after)? && remainder.try_is_disjoint_from(&before)?;
        let (before, after, other) = if only_after {
            let empty = Set::empty(set_space(remainder.space())?);
            (empty.clone(), remainder, empty)
        } else {
            let other = remainder
                .try_subtract(before.clone())?
                .try_subtract(after.clone())?;
            let after = after
                .try_subtract(isolated.clone())?
                .try_subtract(before.clone())?;
            let before = before.try_subtract(isolated.clone())?;
            (before, after, other)
        };
        let mut result = Vec::new();
        for (part, kind, isolate) in [
            (before, ordinary, false),
            (isolated, isolated_type, true),
            (after, ordinary, false),
            (other, ordinary, false),
        ] {
            result.extend(self.tree_part(executed, part, kind, isolate)?);
        }
        Ok(result)
    }

    fn tree_part(
        &self,
        executed: &UnionMap,
        scope: Set,
        kind: AstLoopType,
        isolated: bool,
    ) -> IslResult<Vec<Graft>> {
        let count = executed.len();
        let executed = executed
            .clone()
            .try_intersect_domain(UnionSet::from_set(scope.clone()))?;
        if executed.try_is_empty()? {
            return Ok(Vec::new());
        }
        let executed = order_executed(executed, count)?;
        let domain = executed.clone().try_domain()?.try_as_set()?;
        if isolated {
            return self.tree_base(&executed, domain, kind);
        }
        let depth = self.0.depth;
        let width = dimensions(scope.space());
        let outer = self
            .specialize(scope)?
            .try_eliminate(SetDim::Set, depth, width - depth)?
            .try_remove_unknown_divs()?;
        let hull = Set::from_basic_set(outer.clone().try_unshifted_simple_hull()?);
        let guard = outer.try_gist(hull)?;
        let sub = self.clone().restrict_generated(guard.clone())?;
        let mut grafts = graft::fuse(&sub, sub.tree_base(&executed, domain, kind)?)?;
        if let [graft] = grafts.as_mut_slice()
            && !guard.plain_is_universe()
        {
            graft.guard = graft::store_guard(self, graft.guard.clone().try_intersect(guard)?)?;
        }
        Ok(grafts)
    }

    pub(super) fn map_regions(
        &self,
        executed: &UnionMap,
        domain: &Set,
    ) -> IslResult<Vec<BasicSet>> {
        let space = domain.space();
        let atomic = self.option_domain("atomic", space)?;
        let unroll = self
            .option_domain("unroll", space)?
            .try_subtract(atomic.clone())?;
        let separate = self
            .option_domain("separate", space)?
            .try_subtract(atomic.clone())?
            .try_subtract(unroll.clone())?;
        let options = [
            atomic,
            unroll.try_coalesce()?.try_make_disjoint()?,
            separate,
        ];
        let mut regions = Vec::new();
        let mut done = Set::empty(set_space(space)?);
        for class in self.separation_classes(domain)? {
            let new = class.try_subtract(done.clone())?;
            done = done.try_union(new.clone())?;
            regions.extend(self.map_class_regions(executed, domain, new, &options)?);
        }
        let remainder = if done.try_is_empty()? {
            Set::universe(set_space(space)?)
        } else {
            self.eliminate(domain.clone())?.try_subtract(done)?
        };
        regions.extend(self.map_class_regions(executed, domain, remainder, &options)?);
        Ok(regions)
    }

    fn map_class_regions(
        &self,
        executed: &UnionMap,
        domain: &Set,
        mut class: Set,
        options: &[Set; 3],
    ) -> IslResult<Vec<BasicSet>> {
        let [atomic, unroll, separate] = options;
        let mut regions = Vec::new();
        let atomic = atomic
            .clone()
            .try_intersect(class.clone())?
            .try_intersect(domain.clone())?;
        if !atomic.try_is_empty()? {
            let hull = coalesce_preserve(self.eliminate(atomic)?)?.try_unshifted_simple_hull()?;
            let hull = Set::from_basic_set(hull);
            let scoped = hull
                .clone()
                .try_intersect(class.clone())?
                .try_make_disjoint()?;
            class = class.try_subtract(hull)?;
            regions.extend(scoped.basic_sets());
        }
        for part in unroll.basic_sets() {
            self.ctx().check_tick()?;
            let part = Set::from_basic_set(part)
                .try_intersect(class.clone())?
                .try_intersect(domain.clone())?;
            let mut used = Set::empty(set_space(domain.space())?);
            for bounds in self.unroll_regions(part)? {
                let bounds = Set::from_basic_set(bounds);
                used = used.try_union(bounds.clone())?;
                let scoped = bounds.try_intersect(class.clone())?.try_make_disjoint()?;
                regions.extend(scoped.basic_sets());
            }
            class = class.try_subtract(used)?;
        }
        let scope = separate.clone().try_intersect(class.clone())?;
        let scoped = executed
            .clone()
            .try_intersect_domain(UnionSet::from_set(scope))?;
        if !scoped.try_is_empty()? {
            let scoped = order_executed(scoped, executed.len())?;
            regions.extend(self.separate_regions(&scoped, domain.space())?);
        }
        let remainder = class
            .clone()
            .try_subtract(separate.clone())?
            .try_intersect(domain.clone())?;
        let remainder = self.eliminate_for_bounds(remainder)?.try_intersect(class)?;
        regions.extend(
            coalesce_preserve(remainder)?
                .try_make_disjoint()?
                .basic_sets(),
        );
        Ok(regions)
    }

    fn separation_classes(&self, schedule_domain: &Set) -> IslResult<Vec<Set>> {
        let mut classes = Vec::new();
        for map in self.options().entries() {
            self.ctx().check_tick()?;
            let space = map.space();
            if space.tuple_name(SpaceTuple::Out) != Some("separation_class")
                || !space.tuple_is_equal(SpaceTuple::In, schedule_domain.space(), SpaceTuple::Set)
                || space.tuple_dim(SpaceTuple::Out) != Some(2)
            {
                continue;
            }
            let position = self.ctx().val(self.0.depth - self.0.outer_pos);
            let map = map.try_fix_val(MapDim::Out, 0, position)?.try_coalesce()?;
            let range = map.clone().try_range()?.try_project_out_all_params()?;
            range.try_foreach_point(|point| {
                self.ctx().check_tick()?;
                let class = point.coordinate(SetDim::Set, 1);
                let domain = map
                    .clone()
                    .try_fix_val(MapDim::Out, 1, class)?
                    .try_domain()?;
                let class = self.specialize(domain)?.try_gist(self.context().clone())?;
                let class = self.eliminate(class)?;
                if !class.try_plain_is_disjoint(schedule_domain)? {
                    classes.push(class);
                }
                Ok(())
            })?;
        }
        Ok(classes)
    }

    pub(super) fn eliminate_inner(&self, domain: Set) -> IslResult<Set> {
        let first = self.0.depth + 1;
        let width = dimensions(domain.space());
        domain
            .try_detect_equalities()?
            .try_eliminate(SetDim::Set, first, width - first)
    }

    pub(super) fn eliminate_divs(&self, domain: Set) -> IslResult<Set> {
        domain
            .try_remove_unknown_divs()?
            .try_remove_divs_involving_dims(SetDim::Set, self.0.depth, 1)
    }

    fn eliminate(&self, domain: Set) -> IslResult<Set> {
        self.eliminate_divs(self.eliminate_inner(domain)?)
    }

    fn eliminate_for_bounds(&self, domain: Set) -> IslResult<Set> {
        self.eliminate_divs(self.split_off_fixed(self.eliminate_inner(domain)?)?)
    }

    fn split_off_fixed(&self, domain: Set) -> IslResult<Set> {
        if domain.n_basic_set() <= 1
            || domain
                .basic_sets()
                .all(|part| part.local_space().n_div() == 0)
        {
            return Ok(domain);
        }
        let empty = Set::empty(set_space(domain.space())?);
        let mut core = empty.clone();
        let mut normalized = empty.clone();
        let mut fixed = Vec::new();
        for part in domain.basic_sets() {
            self.ctx().check_tick()?;
            let part = Set::from_basic_set(part);
            let map = iterator_map(part.clone(), self.0.depth)?.try_remove_divs_involving_dims(
                MapDim::Out,
                0,
                1,
            )?;
            // Retain the row order used by the split's set unions in either case.
            let part = part.try_normalize()?;
            for basic in part.basic_sets() {
                normalized = normalized.add_basic_set(basic);
            }
            if map.plain_is_single_valued() {
                fixed.push(part);
            } else {
                core = core.try_union(part)?;
            }
        }
        let domain = if domain.is_disjoint() {
            normalized.into_map().mark_disjoint().into_set()
        } else {
            normalized
        };
        if fixed.is_empty() || core.try_is_empty()? {
            return Ok(domain);
        }
        let stride = core.try_stride_info(self.0.depth)?;
        let step = stride.stride();
        if step.is_one() {
            return Ok(domain);
        }
        let outer = iterator_map(core.clone(), self.0.depth)?
            .try_domain()?
            .try_plain_unshifted_simple_hull()?;
        let congruence = self
            .stride_constraint(&step, stride.offset())?
            .try_intersect(Set::from_basic_set(outer))?;
        let mut split = empty;
        for part in fixed {
            self.ctx().check_tick()?;
            if part.try_is_subset(&congruence)? {
                core = core.try_union(part)?;
            } else {
                split = split.try_union(part)?;
            }
        }
        if split.try_is_empty()? {
            Ok(domain)
        } else {
            core.try_subtract(split.clone())?.try_union(split)
        }
    }

    fn option_domain(&self, name: &str, space: &Space) -> IslResult<Set> {
        let mut domain = Set::empty(set_space(space)?);
        let position = self.ctx().val(self.0.depth - self.0.outer_pos);
        for option in self.options().entries() {
            self.ctx().check_tick()?;
            let option_space = option.space();
            if option_space.tuple_name(SpaceTuple::Out) != Some(name)
                || option_space.tuple_dim(SpaceTuple::Out) != Some(1)
            {
                continue;
            }
            if option_space.tuple_is_equal(SpaceTuple::In, space, SpaceTuple::Set) {
                let selected = option
                    .try_fix_val(MapDim::Out, 0, position.clone())?
                    .try_domain()?;
                domain = domain.try_union(selected)?;
            }
        }
        self.eliminate(domain)
    }

    fn separate_regions(&self, executed: &UnionMap, space: &Space) -> IslResult<Vec<BasicSet>> {
        let depth = self.0.depth;
        let tail = dimensions(space) - depth - 1;
        let explicit =
            self.ctx().ast_build_separation_bounds() == crate::SeparationBounds::Explicit;
        let mut domain = Set::empty(set_space(space)?);
        for mut map in executed.entries() {
            self.ctx().check_tick()?;
            if explicit {
                let width = map.space().tuple_dim(SpaceTuple::Out).unwrap_or(0);
                map = map.try_drop_constraints_involving_dims(MapDim::Out, 0, width)?;
            }
            let mut part = map.try_domain()?;
            part = if explicit {
                part.try_detect_equalities()?
                    .try_drop_constraints_involving_dims(SetDim::Set, depth + 1, tail)?
                    .try_remove_divs_involving_dims(SetDim::Set, depth, 1)?
                    .try_remove_unknown_divs()?
            } else {
                self.eliminate(part)?
            };
            part = part
                .try_remove_redundancies()?
                .try_coalesce()?
                .try_make_disjoint()?;
            let new = part.clone().try_subtract(domain.clone())?;
            let old = domain.clone().try_subtract(part.clone())?;
            domain = domain.try_intersect(part)?.try_union(new)?.try_union(old)?;
        }
        Ok(domain.basic_sets().collect())
    }

    fn unroll_regions(&self, domain: Set) -> IslResult<Vec<BasicSet>> {
        let domain = self
            .eliminate_inner(domain)?
            .try_intersect(self.context().clone())?;
        let depth = self.0.depth;
        let stride = domain.try_stride_info(depth)?;
        let space = domain.space();
        let mut coordinates: Vec<_> = coordinate_mapping(space, space, 0)?
            .iter()
            .cloned()
            .collect();
        let iterator = coordinates[depth].clone();
        coordinates[depth] = iterator
            .clone()
            .try_scale_val(stride.stride())?
            .try_add(stride.offset().clone())?;
        let expansion = MultiAff::new(map_space(space, space)?, coordinates);
        let domain = self.eliminate_divs(domain.try_preimage_multi_aff(expansion.clone())?)?;
        if domain.try_is_empty()? {
            return Ok(Vec::new());
        }
        let expansion = BasicMap::try_from_multi_aff(expansion)?;
        let (lower, iterations) = self.unroll_lower(&domain, &iterator, &expansion)?;
        let mut result = Vec::new();
        for offset in 0..iterations {
            self.ctx().check_tick()?;
            let slice = unroll_slice(&iterator, &lower, offset)?;
            let hull = domain
                .clone()
                .try_intersect(Set::from_basic_set(slice.clone()))?
                .try_unshifted_simple_hull()?;
            // Keep only independent bounds when returning to the strided coordinates.
            result.push(
                hull.try_intersect(slice)?
                    .try_apply(expansion.clone())?
                    .try_remove_redundancies()?,
            );
        }
        Ok(result)
    }

    fn unroll_lower(
        &self,
        domain: &Set,
        iterator: &Aff,
        expansion: &BasicMap,
    ) -> IslResult<(Aff, i64)> {
        let hull = domain.clone().try_simple_hull()?;
        let local = hull.local_space();
        let column = 1 + local.space().n_param() + self.0.depth;
        let mut best: Option<(Aff, i64)> = None;
        for constraint in hull.constraints() {
            self.ctx().check_tick()?;
            let mut row = constraint.coefficients().into_values();
            let coefficient = std::mem::replace(&mut row[column], Int::zero());
            if coefficient <= Int::zero() {
                continue;
            }
            row.iter_mut().for_each(Int::neg_assign);
            let bound = Aff::from_coefficients(
                local.clone(),
                Val::from_integer(self.ctx(), coefficient),
                IntVec::from_ints(self.ctx(), row),
            )
            .try_normalize()?
            .try_ceil()?;
            let relative = iterator
                .clone()
                .try_sub(bound.clone())?
                .try_add(Aff::val_on_domain(iterator.local_space().clone(), 1))?;
            let width = domain.try_max_val(&relative)?;
            let Some((width, denominator)) = width.finite_parts() else {
                continue;
            };
            if *denominator != Int::one() || width > &Int::from_i64(i64::from(i32::MAX)) {
                continue;
            }
            let n = width
                .to_i64()
                .ok_or_else(|| invalid("invalid unroll iteration count"))?;
            if let Some((previous, previous_n)) = &best {
                if n > *previous_n {
                    continue;
                }
                if n == *previous_n {
                    let previous_divs =
                        self.expanded_n_div(domain, iterator, previous, expansion)?;
                    if previous_divs == 0
                        || self.expanded_n_div(domain, iterator, &bound, expansion)?
                            >= previous_divs
                    {
                        continue;
                    }
                }
            }
            best = Some((bound, n));
        }
        best.ok_or_else(|| invalid("cannot find lower bound for unrolling"))
    }

    fn expanded_n_div(
        &self,
        domain: &Set,
        iterator: &Aff,
        lower: &Aff,
        expansion: &BasicMap,
    ) -> IslResult<usize> {
        let slice = unroll_slice(iterator, lower, 0)?;
        let expanded = domain
            .clone()
            .try_intersect(Set::from_basic_set(slice))?
            .try_apply(Map::from_basic_map(expansion.clone()))?;
        let mapping = PwMultiAff::try_from_map(iterator_map(expanded, self.0.depth)?)?;
        Ok(mapping
            .pieces()
            .filter_map(|(_, value)| value.iter().next().map(|aff| aff.local_space().n_div()))
            .max()
            .unwrap_or(0))
    }
}

fn unroll_slice(iterator: &Aff, lower: &Aff, offset: i64) -> IslResult<BasicSet> {
    let value = lower
        .clone()
        .try_sub(iterator.clone())?
        .try_add_constant_val(offset)?;
    let (_, row) = value
        .finite_parts()
        .ok_or_else(|| invalid("invalid unroll bound"))?;
    let slice = Constraint::equality(
        value.local_space().clone(),
        IntVec::from_ints(value.ctx(), row.to_vec()),
    );
    BasicSet::try_from_constraint(slice)
}
