// Loop construction follows isl_ast_codegen.c (MIT licensed).
mod loops;
mod regions;
mod shift;
use super::build::{generated_iterator_id, intersect_domain, set_space};
use super::graft::{self, Graft};
use super::{AstBuild, AstNode, AstOp};
use crate::{
    Aff, BasicMap, BasicSet, Context, IslError, IslResult, LocalSpace, Map, MapDim, MapSpace,
    MultiAff, MultiPwAff, PwMultiAff, Schedule, ScheduleNode, ScheduleNodeView, Set, SetDim,
    SetSpace, Space, SpaceTuple, UnionMap, UnionSet,
};
use std::rc::Rc;

fn invalid(message: &str) -> IslError {
    IslError::Invalid(message.into())
}

impl AstBuild {
    /// Generates the AST for a schedule tree.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces, invalid schedules, or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the schedule belongs to a different context.
    pub fn try_node_from_schedule(
        &self,
        schedule: impl std::borrow::Borrow<Schedule>,
    ) -> IslResult<AstNode> {
        let schedule = schedule.borrow().clone();
        self.ctx().assert_same(schedule.ctx());
        self.ctx().check_tick()?;
        if !self.context().space().is_params() {
            return Err(invalid("expecting a parametric initial context"));
        }
        let build = self.clone().align(schedule.parameter_space())?;
        let root = schedule.into_root();
        let ScheduleNodeView::Domain(domain) = root.view() else {
            return Err(invalid("AST schedule needs a domain root"));
        };
        let space = SetSpace::set_from_params(build.context().space().clone()).into_space();
        let build = build.extend(&space)?;
        let hull = Set::from_basic_set(build.context().clone().try_simple_hull()?);
        let executed = UnionMap::try_from_domain_and_range(
            UnionSet::from_set(hull),
            domain.clone().try_coalesce()?,
        )?;
        let grafts = build.dispatch(root.child(0), order_executed(executed, 1)?)?;
        graft::materialize(&build, grafts)
    }

    /// Generates the AST for a schedule tree.
    ///
    /// # Panics
    ///
    /// Panics if the schedule is invalid, the contexts differ, or the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn node_from_schedule(&self, schedule: impl std::borrow::Borrow<Schedule>) -> AstNode {
        self.try_node_from_schedule(schedule)
            .expect("AST from schedule")
    }

    /// Generates the AST for a schedule relation.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces, invalid schedules, or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the schedule belongs to a different context.
    pub fn try_node_from_schedule_map(
        &self,
        schedule: impl std::borrow::Borrow<UnionMap>,
    ) -> IslResult<AstNode> {
        let schedule = schedule.borrow().clone();
        self.ctx().assert_same(schedule.ctx());
        self.ctx().check_tick()?;
        let schedule = order_executed(schedule, DEFAULT_UNION_SIZE)?;
        let count = schedule.len();
        let executed = schedule
            .try_coalesce()?
            .try_remove_redundancies()?
            .try_reverse()?;
        let executed = order_executed(executed, count)?;
        let build = self.aligned_for_codegen(&executed)?;
        graft::materialize(&build, build.generate_code(executed, false)?)
    }

    /// Generates the AST for a schedule relation.
    ///
    /// # Panics
    ///
    /// Panics if the schedule is invalid, the contexts differ, or the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn node_from_schedule_map(&self, schedule: impl std::borrow::Borrow<UnionMap>) -> AstNode {
        self.try_node_from_schedule_map(schedule)
            .expect("AST from schedule map")
    }

    /// Generates the AST for a schedule relation.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces, invalid schedules, or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the schedule belongs to a different context.
    pub fn try_ast_from_schedule(
        &self,
        schedule: impl std::borrow::Borrow<UnionMap>,
    ) -> IslResult<AstNode> {
        self.try_node_from_schedule_map(schedule)
    }

    /// Generates the AST for a schedule relation.
    ///
    /// # Panics
    ///
    /// Panics if the schedule is invalid, the contexts differ, or the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn ast_from_schedule(&self, schedule: impl std::borrow::Borrow<UnionMap>) -> AstNode {
        self.node_from_schedule_map(schedule)
    }

    fn align(mut self, model: &Space) -> IslResult<Self> {
        self.ctx().assert_same(model.ctx());
        self.ctx().check_tick()?;
        crate::relation::check_named_alignment(self.context().space(), model)?;
        let state = Rc::make_mut(&mut self.0);
        state.context = state.context.clone().align_params(model.clone());
        state.generated = state.generated.clone().align_params(model.clone());
        state.pending = state.pending.clone().align_params(model.clone());
        state.options = state.options.clone().align_params(model);
        state.values = state.values.take().map(|value| value.align_params(model));
        state.internal_to_input = state
            .internal_to_input
            .take()
            .map(|value| value.align_params(model));
        state.isolated = state
            .isolated
            .take()
            .map(|set| set.align_params(model.clone()));
        Ok(self)
    }

    fn extend(&self, inner: &Space) -> IslResult<Self> {
        let mut build = self.clone().align(inner)?;
        let state = Rc::make_mut(&mut build.0);
        state.outer_pos = state.depth;
        let parametric = state.context.space().is_params();
        let universe = Set::universe(set_space(inner)?);
        if parametric {
            state.context = universe
                .clone()
                .try_intersect_params(state.context.clone())?;
            state.generated = universe
                .clone()
                .try_intersect_params(state.generated.clone())?;
            state.pending = universe.try_intersect_params(state.pending.clone())?;
        } else {
            state.context = state.context.clone().try_product(universe.clone())?;
            state.generated = state.generated.clone().try_product(universe.clone())?;
            state.pending = state.pending.clone().try_product(universe)?;
        }
        let space = state.context.space();
        if !parametric {
            let projection =
                coordinate_mapping(space, inner, dimensions(space) - dimensions(inner))?;
            state.options = UnionMap::from_map(Map::try_from_multi_aff(projection)?)
                .try_apply_range(state.options.clone())?;
        }
        let flattened = flat_space(space)?;
        let mut input = coordinate_mapping(space, &flattened, 0)?;
        if let Some(outer) = state.internal_to_input.take() {
            let prefix = coordinate_mapping(space, &outer.space().clone().domain_raw(), 0)?;
            let outer = outer.try_pullback_multi_aff(prefix)?;
            let width = outer.iter().len();
            let coordinates = outer
                .iter()
                .chain(input.iter().skip(width))
                .cloned()
                .collect();
            input = MultiAff::new(map_space(space, &flattened)?, coordinates);
        }
        state.internal_to_input = Some(input);
        state.isolated = None;
        let width = dimensions(space);
        state.eliminated.resize(width, false);
        for i in state.iterators.len()..width {
            space.ctx().check_tick()?;
            state.iterators.push(generated_iterator_id(space, i));
        }
        if let Some(values) = state.values.take() {
            let projection = coordinate_mapping(space, &values.space().clone().domain_raw(), 0)?;
            let pulled = values.try_pullback_multi_aff(projection)?;
            let local = LocalSpace::from(space.clone());
            let mut coordinates: Vec<_> = pulled.iter().cloned().collect();
            for i in coordinates.len()..width {
                coordinates.push(Aff::try_var_on_domain(local.clone(), SetDim::Set, i)?);
            }
            state.values = Some(MultiAff::new(map_space(space, space)?, coordinates));
        }
        Ok(build)
    }

    fn with_executed(mut self, executed: UnionMap) -> Self {
        Rc::make_mut(&mut self.0).executed = Some(executed);
        self
    }

    fn aligned_for_codegen(&self, executed: &UnionMap) -> IslResult<Self> {
        let model = self
            .context()
            .space()
            .clone()
            .align_params(executed.parameter_space())
            .align_params(self.options().parameter_space());
        self.clone().align(&model)
    }

    fn generate_code(&self, executed: UnionMap, internal: bool) -> IslResult<Vec<Graft>> {
        let mut build = self.aligned_for_codegen(&executed)?;
        let depth = build.0.depth;
        let state = Rc::make_mut(&mut build.0);
        state.outer_pos = depth;
        state.schedule_node = None;
        let count = executed.len();
        let matches = executed
            .parameter_space()
            .has_equal_params(build.context().space());
        let mut executed = executed.align_params(build.context().space());
        if !matches {
            executed = order_executed(executed, count)?;
        }
        let ordered = order_executed(executed.clone(), executed.len())?;
        let mut domains = UnionSet::empty(executed.parameter_space().clone());
        for map in ordered.entries() {
            build.ctx().check_tick()?;
            let space = map.space().clone().domain_raw();
            domains = domains.add_set(Set::universe(set_space(&space)?));
        }
        let mut grafts = Vec::new();
        for domain in bucket_order(
            build.ctx(),
            domains.entries().collect(),
            executed.len(),
            Set::space,
        )? {
            build.ctx().check_tick()?;
            let universe = Set::universe(domain.set_space());
            let mut maps = executed
                .clone()
                .try_intersect_domain(UnionSet::from_set(universe))?;
            maps = order_executed(maps, count)?;
            let outer = !build.context().space().is_params();
            let additional_space = if outer {
                let wrapped = domain.set_space();
                if !wrapped.is_wrapping() {
                    return Err(invalid("nested AST schedule must be wrapped"));
                }
                let nested = wrapped.unwrap();
                let prefix = nested.clone().domain().into_space();
                let expected = if internal {
                    build.context().space().clone()
                } else {
                    build.external_space()?
                };
                if prefix != expected {
                    return Err(invalid(
                        "nested AST schedule has an incompatible outer schedule",
                    ));
                }
                let range = nested.range().into_space();
                if !internal && let Some(projection) = build.schedule_projection()? {
                    let external = map_space(&build.external_space()?, &range)?
                        .wrap()
                        .into_space();
                    let internal = map_space(build.context().space(), &range)?
                        .wrap()
                        .into_space();
                    let prefix = coordinate_mapping(&internal, build.context().space(), 0)?;
                    let projection = projection.try_pullback_multi_aff(prefix)?;
                    let tail =
                        coordinate_mapping(&internal, &range, dimensions(build.context().space()))?;
                    let elements = projection.iter().chain(tail.iter()).cloned().collect();
                    let projection = MultiAff::new(map_space(&internal, &external)?, elements);
                    let count = maps.len();
                    maps = order_executed(maps.try_preimage_domain_multi_aff(projection)?, count)?;
                }
                range
            } else {
                let context = Set::from_basic_set(build.context().clone().try_simple_hull()?);
                let count = maps.len();
                maps = order_executed(maps.try_intersect_params(context)?, count)?;
                domain.space().clone()
            };
            let inner = build.extend(&additional_space)?;
            grafts.extend(unembed(inner.generate_level(maps)?, outer)?);
        }
        Ok(grafts)
    }

    fn dispatch(&self, node: ScheduleNode, executed: UnionMap) -> IslResult<Vec<Graft>> {
        self.ctx().check_tick()?;
        match node.view() {
            ScheduleNodeView::Band {
                partial_schedule, ..
            } => {
                let build_space = self.context().space();
                crate::relation::check_named_alignment(build_space, partial_schedule.space())?;
                let result_space = partial_schedule.space().clone().align_params(build_space);
                if result_space.n_param() != build_space.n_param() {
                    return Err(invalid("band cannot introduce parameters"));
                }
                let added = UnionMap::try_from_multi_union_pw_aff(partial_schedule.clone())?;
                if !executed
                    .clone()
                    .try_range()?
                    .try_is_subset(&added.clone().try_domain()?)?
                {
                    return Err(invalid("band schedule does not cover all active instances"));
                }
                if dimensions(partial_schedule.space()) == 0 {
                    return self.dispatch(node.child(0), executed);
                }
                let count = executed.len();
                let extended = executed
                    .try_domain_product(added.try_reverse()?)?
                    .try_detect_equalities()?;
                let mut build = self
                    .extend(&result_space)?
                    .set_schedule_node(Some(node.clone()));
                let isolated = build.isolate_domain(&node)?;
                Rc::make_mut(&mut build.0).isolated = Some(isolated);
                let grafts = build.generate_level(order_executed(extended, count)?)?;
                unembed(grafts, true)
            }
            ScheduleNodeView::Context(context) => {
                self.context_node(context, node.clone(), executed)
            }
            ScheduleNodeView::Guard(guard) => self.guard_node(guard, node.clone(), executed),
            ScheduleNodeView::Expansion { expansion, .. } => {
                let count = executed.parameter_space().n_param();
                let len = executed.len();
                let executed = order_executed(executed.try_apply_range(expansion.clone())?, len)?;
                if executed.parameter_space().n_param() > count {
                    return Err(invalid("expansion cannot introduce parameters"));
                }
                self.dispatch(node.child(0), executed)
            }
            ScheduleNodeView::Extension(extension) => {
                let map = self.original_coordinates(&flat_space(self.context().space())?, 0)?;
                let mut extension = extension
                    .clone()
                    .try_preimage_domain_multi_aff(map)?
                    .try_intersect_domain(UnionSet::from_set(Set::from_basic_set(
                        self.0.generated.clone().try_simple_hull()?,
                    )))?;
                if let Some(values) = &self.0.values {
                    extension = extension.try_preimage_domain_multi_aff(values.clone())?;
                }
                self.dispatch(node.child(0), executed.try_union(extension)?)
            }
            ScheduleNodeView::Filter(filter) => {
                let restricted = executed.clone().try_intersect_range(filter.clone())?;
                if restricted.try_is_empty()? {
                    return Ok(Vec::new());
                }
                let executed = if executed.try_is_equal(&restricted)? {
                    executed
                } else {
                    order_executed(restricted, executed.len())?
                };
                self.dispatch(node.child(0), executed)
            }
            ScheduleNodeView::Mark(mark) => self.mark_node(mark, node.clone(), executed),
            ScheduleNodeView::Sequence | ScheduleNodeView::Set => {
                let mut grafts = Vec::new();
                for i in 0..node.child_count() {
                    self.ctx().check_tick()?;
                    grafts.extend(self.dispatch(node.clone().child(i), executed.clone())?);
                }
                Ok(grafts)
            }
            ScheduleNodeView::Leaf => graft::group_on_guard(self, self.generate_leaf(executed)?),
            ScheduleNodeView::Domain(_) => Err(invalid("unexpected nested schedule domain")),
        }
    }

    fn context_node(
        &self,
        context: &Set,
        node: ScheduleNode,
        executed: UnionMap,
    ) -> IslResult<Vec<Graft>> {
        let context = context.clone().align_params(self.context().space().clone());
        let build = self.clone().align(context.space())?;
        let context = build.input_constraint(&context)?;
        let build = build.restrict_generated(context.clone())?;
        let count = executed.len();
        let executed = executed.try_intersect_domain(UnionSet::from_set(Set::from_basic_set(
            context.try_simple_hull()?,
        )))?;
        let executed = order_executed(executed, count)?;
        let top_level =
            node.has_parent() && node.clone().parent().kind() == crate::ScheduleNodeKind::Domain;
        let mut grafts = graft::fuse(&build, build.dispatch(node.child(0), executed)?)?;
        if top_level {
            grafts = graft::insert_pending_guards(&build, grafts)?;
        }
        let original = self.context().space().n_param();
        let extra = build.context().space().n_param() - original;
        if extra == 0 || grafts.is_empty() {
            return Ok(grafts);
        }
        let enforced = graft::shared_enforced(&build, &grafts)?
            .try_project_out(SetDim::Param, original, extra)?
            .try_remove_unknown_divs()?;
        let guard = graft::hoist(&build, &grafts)?
            .try_remove_divs_involving_dims(SetDim::Param, original, extra)?
            .try_project_out(SetDim::Param, original, extra)?
            .try_compute_divs()?;
        Ok(vec![graft::from_children(
            self, &build, grafts, guard, enforced,
        )?])
    }

    fn input_constraint(&self, constraint: &Set) -> IslResult<Set> {
        if constraint.space().is_params() {
            return intersect_domain(
                Set::universe(set_space(self.context().space())?),
                constraint.clone(),
            );
        }
        let constraint = constraint
            .clone()
            .align_params(self.context().space().clone());
        let map = self.original_coordinates(constraint.space(), 0)?;
        constraint.try_preimage_multi_aff(map)
    }

    fn original_coordinates(&self, range: &Space, start: usize) -> IslResult<MultiAff> {
        let domain = self.context().space();
        if let Some(input) = &self.0.internal_to_input {
            let count = dimensions(range);
            let coordinates: Vec<_> = input.iter().skip(start).take(count).cloned().collect();
            if coordinates.len() != count {
                return Err(invalid("input schedule coordinates out of range"));
            }
            Ok(MultiAff::new(map_space(domain, range)?, coordinates))
        } else {
            coordinate_mapping(domain, range, start)
        }
    }

    fn guard_node(
        &self,
        guard: &Set,
        node: ScheduleNode,
        executed: UnionMap,
    ) -> IslResult<Vec<Graft>> {
        let space = self.context().space();
        crate::relation::check_named_alignment(space, guard.space())?;
        if guard.space().clone().align_params(space).n_param() != space.n_param() {
            return Err(invalid("guard cannot introduce parameters"));
        }
        let mut guard = self.input_constraint(guard)?;
        if let Some(values) = &self.0.values {
            guard = guard.try_preimage_multi_aff(values.clone())?;
        }
        let guard = guard.try_gist(self.0.generated.clone())?;
        let build = self.clone().restrict_generated(guard.clone())?;
        let mut children = build.dispatch(node.child(0), executed)?;
        let hoisted = graft::hoist(&build, &children)?;
        if hoisted.n_basic_set() > 1 {
            graft::gist_guards(&mut children, &hoisted)?;
        }
        let guard = guard.try_intersect(hoisted)?;
        let enforced = self.extract_shared_enforced(&children)?;
        Ok(vec![graft::from_children(
            self, &build, children, guard, enforced,
        )?])
    }

    fn extract_shared_enforced(&self, children: &[Graft]) -> IslResult<BasicSet> {
        if self.ctx().ast_build_exploit_nested_bounds() {
            graft::shared_enforced(self, children)
        } else {
            Ok(BasicSet::universe(set_space(self.context().space())?))
        }
    }

    fn mark_node(
        &self,
        mark: &crate::Id,
        node: ScheduleNode,
        executed: UnionMap,
    ) -> IslResult<Vec<Graft>> {
        let build = self.clone().with_executed(executed.clone());
        if let Some(callback) = &self.0.callbacks.before_each_mark {
            callback(mark, &build)?;
            self.ctx().check_tick()?;
        }
        let grafts = graft::fuse(self, self.dispatch(node.child(0), executed)?)?;
        let mut result = Vec::with_capacity(grafts.len());
        for mut graft in grafts {
            self.ctx().check_tick()?;
            graft.node = AstNode::mark(mark.clone(), graft.node);
            if let Some(callback) = &self.0.callbacks.after_each_mark {
                graft.node = callback(graft.node, &build)?;
                self.ctx().assert_same(graft.node.ctx());
                self.ctx().check_tick()?;
            }
            result.push(graft);
        }
        Ok(result)
    }

    fn generate_leaf(&self, executed: UnionMap) -> IslResult<Vec<Graft>> {
        if let Some(callback) = &self.0.callbacks.create_leaf {
            let pending = self.0.pending.clone();
            let user_build = self
                .clone()
                .replace_pending(pending.clone())?
                .with_executed(executed)
                .clear_local_info();
            let node = callback(user_build)?;
            self.ctx().assert_same(node.ctx());
            self.ctx().check_tick()?;
            return Ok(vec![Graft::new(node, graft::store_guard(self, pending)?)?]);
        }
        let hull = Set::from_basic_set(self.context().clone().try_simple_hull()?);
        let mut grafts = Vec::new();
        for map in executed.entries() {
            self.ctx().check_tick()?;
            let mut map = map.try_intersect_domain(hull.clone())?;
            if map.try_is_empty()? {
                continue;
            }
            let single_valued = if map.plain_is_single_valued() {
                true
            } else {
                map = map.try_coalesce()?;
                map.try_is_single_valued()?
            };
            if single_valued {
                grafts.extend(self.statement(map)?);
            } else {
                let range = map.clone().try_range()?;
                let identity =
                    Map::try_from_multi_aff(MultiAff::try_identity_on_domain(range.set_space())?)?
                        .try_intersect_domain(range)?;
                let extended = map.try_domain_product(identity)?;
                grafts.extend(self.generate_code(UnionMap::from_map(extended), true)?);
            }
        }
        Ok(grafts)
    }

    fn specialize(&self, set: Set) -> IslResult<Set> {
        if let Some(values) = &self.0.values {
            set.try_preimage_multi_aff(values.clone())
        } else {
            Ok(set)
        }
    }

    fn statement(&self, map: Map) -> IslResult<Option<Graft>> {
        let guard = map.clone().try_domain()?.try_compute_divs()?;
        if guard.try_is_disjoint_from(self.context())? {
            return Ok(None);
        }
        let build = self.clone().replace_pending(self.0.pending.clone())?;
        let guard =
            build.specialize(coalesce_preserve(guard)?.try_gist(build.0.generated.clone())?)?;
        let mut mapping = PwMultiAff::try_from_map(map.clone())?;
        if let Some(values) = &build.0.values {
            mapping = mapping.try_pullback_multi_aff(values.clone())?;
        }
        let mapping = mapping
            .try_gist(build.context().clone())?
            .try_intersect_domain(build.context().clone())?;
        let expression =
            build.lower_multi(&MultiPwAff::try_from_pw_multi_aff(mapping)?, AstOp::Call)?;
        let mut node = AstNode::user(expression);
        if let Some(callback) = &self.0.callbacks.at_each_domain {
            let build = build.with_executed(UnionMap::from_map(map));
            node = callback(node, &build)?;
            self.ctx().assert_same(node.ctx());
            self.ctx().check_tick()?;
        }
        Ok(Some(Graft::new(node, graft::store_guard(self, guard)?)?))
    }
}

fn dimensions(space: &Space) -> usize {
    space.tuple_dim(SpaceTuple::Set).unwrap_or(0)
}

fn map_space(domain: &Space, range: &Space) -> IslResult<MapSpace> {
    Ok(MapSpace::from_domain_and_range(
        set_space(domain)?,
        set_space(range)?,
    ))
}

fn coordinate_mapping(domain: &Space, range: &Space, start: usize) -> IslResult<MultiAff> {
    let local = LocalSpace::from(domain.clone());
    let count = dimensions(range);
    if start + count > dimensions(domain) {
        return Err(invalid("coordinate projection exceeds schedule dimensions"));
    }
    let coordinates = (start..start + count)
        .map(|i| Aff::try_var_on_domain(local.clone(), SetDim::Set, i))
        .collect::<IslResult<_>>()?;
    Ok(MultiAff::new(map_space(domain, range)?, coordinates))
}

fn flat_space(space: &Space) -> IslResult<Space> {
    Ok(Set::universe(set_space(space)?)
        .try_flatten()?
        .space()
        .clone())
}

fn unembed(mut grafts: Vec<Graft>, product: bool) -> IslResult<Vec<Graft>> {
    for graft in &mut grafts {
        (graft.guard, graft.enforced) = if product {
            (
                graft.guard.clone().try_unwrap()?.try_domain()?,
                graft.enforced.clone().try_unwrap()?.try_domain()?,
            )
        } else {
            (
                graft.guard.clone().try_params()?,
                graft.enforced.clone().try_params()?,
            )
        };
        graft.guard = graft.guard.clone().try_compute_divs()?;
    }
    Ok(grafts)
}

fn coalesce_preserve(set: Set) -> IslResult<Set> {
    let ctx = set.ctx().clone();
    let previous = ctx.coalesce_preserve_locals();
    ctx.set_coalesce_preserve_locals(true);
    let result = set.try_coalesce();
    ctx.set_coalesce_preserve_locals(previous);
    result
}

pub(super) fn hash_byte(hash: u32, byte: u8) -> u32 {
    hash.wrapping_mul(16_777_619) ^ u32::from(byte)
}

pub(super) fn hash_word(hash: u32, word: u32) -> u32 {
    word.to_le_bytes().into_iter().fold(hash, hash_byte)
}

fn tuple_hash(mut hash: u32, space: &Space) -> u32 {
    let (input, output) = if space.is_map() {
        (SpaceTuple::In, SpaceTuple::Out)
    } else {
        (SpaceTuple::In, SpaceTuple::Set)
    };
    for tuple in [input, output] {
        hash = hash_byte(hash, space.tuple_dim(tuple).unwrap_or(0).to_le_bytes()[0]);
    }
    for tuple in [input, output] {
        if let Some(name) = space.tuple_id(tuple).and_then(crate::Id::name) {
            let id = name.bytes().fold(2_166_136_261, hash_byte);
            hash = hash_word(hash, id);
        } else if !space.is_map() && (tuple == input || space.is_params()) {
            hash = hash_word(hash, 0);
        }
    }
    for tuple in [input, output] {
        let nested = match tuple {
            SpaceTuple::Set => space.clone(),
            SpaceTuple::In if space.is_map() => space.clone().domain_raw(),
            SpaceTuple::Out if space.is_map() => space.clone().range_raw(),
            _ => continue,
        };
        if let Ok(nested) = SetSpace::try_from_space(nested)
            && nested.is_wrapping()
        {
            hash = tuple_hash(hash, nested.unwrap().as_space());
        }
    }
    hash
}

const DEFAULT_UNION_SIZE: usize = 16;

fn order_executed(executed: UnionMap, min_size: usize) -> IslResult<UnionMap> {
    if executed.len() <= 1 {
        return Ok(executed);
    }
    let maps = bucket_order(
        executed.ctx(),
        executed.entries().collect(),
        min_size,
        Map::space,
    )?;
    Ok(maps.into_iter().fold(
        UnionMap::empty(executed.parameter_space().clone()),
        UnionMap::add_map,
    ))
}

pub(crate) fn bucket_order<T>(
    ctx: &Context,
    entries: Vec<T>,
    min_size: usize,
    space: impl Fn(&T) -> &Space,
) -> IslResult<Vec<T>> {
    order_by_hash(ctx, entries, min_size, |entry| {
        tuple_hash(2_166_136_261, space(entry))
    })
}

pub(super) fn order_by_hash<T>(
    ctx: &Context,
    entries: Vec<T>,
    min_size: usize,
    hash: impl Fn(&T) -> u32,
) -> IslResult<Vec<T>> {
    let capacity = (4 * (min_size.max(2) + 1) / 3).next_power_of_two();
    let mut table: Vec<Option<(u32, T)>> = (0..capacity).map(|_| None).collect();
    for (i, entry) in entries.into_iter().enumerate() {
        ctx.check_tick()?;
        if 4 * i == 3 * table.len() {
            let mut grown = (0..table.len() * 2).map(|_| None).collect::<Vec<_>>();
            for item in table.into_iter().flatten() {
                place(ctx, &mut grown, item)?;
            }
            table = grown;
        }
        place(ctx, &mut table, (hash(&entry), entry))?;
    }
    Ok(table
        .into_iter()
        .flatten()
        .map(|(_, entry)| entry)
        .collect())
}

fn place<T>(ctx: &Context, table: &mut [Option<(u32, T)>], item: (u32, T)) -> IslResult<()> {
    let mask = table.len() - 1;
    let mut index = ((item.0 ^ (item.0 >> table.len().trailing_zeros())) as usize) & mask;
    while table[index].is_some() {
        ctx.check_tick()?;
        index = (index + 1) & mask;
    }
    table[index] = Some(item);
    Ok(())
}

impl AstBuild {
    fn generate_level(&self, executed: UnionMap) -> IslResult<Vec<Graft>> {
        self.ctx().check_tick()?;
        if executed.try_is_empty()? {
            return Ok(Vec::new());
        }
        if self.0.depth == dimensions(self.context().space()) {
            if let Some(band) = &self.0.schedule_node {
                let mut build = self.clone();
                Rc::make_mut(&mut build.0).schedule_node = None;
                return build.dispatch(band.clone().child(0), executed);
            }
            return self.generate_leaf(executed);
        }

        let maps: Vec<_> = executed.entries().collect();
        if maps.len() == 1 {
            return self.generate_component(&executed);
        }
        let mut domains = Vec::with_capacity(maps.len());
        for map in &maps {
            self.ctx().check_tick()?;
            domains.push(map.clone().try_domain()?);
        }
        let components = crate::graph::try_sccs_by(0..maps.len(), |&i, &j| {
            let order = self.scheduled_after(&domains[i], &domains[j])?;
            if order.is_gt() || (order.is_eq() && self.ctx().ast_build_group_coscheduled()) {
                return Ok(true);
            }
            if order.is_lt() {
                return Ok(false);
            }
            if let Some(band) = &self.0.schedule_node
                && !matches!(band.clone().child(0).view(), ScheduleNodeView::Leaf)
            {
                let peers = maps[j].clone().try_apply_domain(maps[i].clone())?;
                return Self::after_in_tree(band.clone().child(0), UnionMap::from_map(peers));
            }
            Ok(false)
        })?;
        let mut result = Vec::new();
        for component in components {
            self.ctx().check_tick()?;
            let mut group = UnionMap::empty(executed.parameter_space().clone());
            for i in component {
                self.ctx().check_tick()?;
                group = group.add_map(maps[i].clone());
            }
            graft::merge(self, &mut result, self.generate_component(&group)?)?;
        }
        Ok(result)
    }

    fn scheduled_after(&self, left: &Set, right: &Set) -> IslResult<std::cmp::Ordering> {
        use std::cmp::Ordering;
        let width = dimensions(left.space());
        for position in self.0.depth..width {
            let mut follows = Ordering::Less;
            for a in left.basic_sets() {
                for b in right.basic_sets() {
                    self.ctx().check_tick()?;
                    let pair = |set| {
                        BasicMap::from_range(set).move_dims(
                            (MapDim::In, 0),
                            (MapDim::Out, 0),
                            position,
                        )
                    };
                    let join = pair(a.clone()).try_range_product(pair(b))?.try_order_ge(
                        MapDim::Out,
                        0,
                        MapDim::Out,
                        width - position,
                    )?;
                    if join.try_is_empty()? {
                        continue;
                    }
                    if !join
                        .try_order_gt(MapDim::Out, 0, MapDim::Out, width - position)?
                        .try_is_empty()?
                    {
                        return Ok(Ordering::Greater);
                    }
                    follows = Ordering::Equal;
                }
            }
            if follows.is_lt() {
                return Ok(follows);
            }
        }
        Ok(Ordering::Equal)
    }

    fn after_in_tree(node: ScheduleNode, peers: UnionMap) -> IslResult<bool> {
        peers.ctx().check_tick()?;
        if peers.try_is_empty()? {
            return Ok(false);
        }
        match node.view() {
            ScheduleNodeView::Leaf => Ok(false),
            ScheduleNodeView::Extension(_) => Ok(true),
            ScheduleNodeView::Band {
                partial_schedule, ..
            } => {
                let partial = UnionMap::try_from_multi_union_pw_aff(partial_schedule.clone())?;
                let schedules = peers
                    .clone()
                    .try_apply_domain(partial.clone())?
                    .try_apply_range(partial.clone())?;
                let greater = partial
                    .clone()
                    .try_range()?
                    .try_lex_gt_union_set(partial.clone().try_range()?)?;
                if !schedules.try_intersect(greater)?.try_is_empty()? {
                    return Ok(true);
                }
                let equal = partial.clone().try_apply_range(partial.try_reverse()?)?;
                Self::after_in_tree(node.child(0), peers.try_intersect(equal)?)
            }
            ScheduleNodeView::Expansion { expansion, .. } => {
                let expanded = peers
                    .try_apply_domain(expansion.clone())?
                    .try_apply_range(expansion.clone())?;
                Self::after_in_tree(node.child(0), expanded)
            }
            ScheduleNodeView::Context(context) => {
                let prefix = node.try_prefix_schedule_union_map()?;
                let selected = prefix
                    .clone()
                    .try_intersect_range(UnionSet::from_set(context.clone()))?;
                let equal = selected.try_apply_range(prefix.try_reverse()?)?;
                Self::after_in_tree(node.child(0), peers.try_intersect(equal)?)
            }
            ScheduleNodeView::Filter(filter) => {
                let selected = peers
                    .try_intersect_domain(filter.clone())?
                    .try_intersect_range(filter.clone())?;
                Self::after_in_tree(node.child(0), selected)
            }
            ScheduleNodeView::Sequence | ScheduleNodeView::Set => {
                Self::after_in_children(&node, &peers)
            }
            ScheduleNodeView::Guard(_)
            | ScheduleNodeView::Mark(_)
            | ScheduleNodeView::Domain(_) => Self::after_in_tree(node.child(0), peers),
        }
    }

    fn after_in_children(node: &ScheduleNode, peers: &UnionMap) -> IslResult<bool> {
        let mut earlier = UnionSet::empty(peers.parameter_space().clone());
        for i in 0..node.child_count() {
            peers.ctx().check_tick()?;
            let child = node.clone().child(i);
            if let ScheduleNodeView::Filter(filter) = child.view()
                && matches!(node.view(), ScheduleNodeView::Sequence)
            {
                let later = peers.clone().try_intersect_domain(filter.clone())?;
                if !later.try_intersect_range(earlier.clone())?.try_is_empty()? {
                    return Ok(true);
                }
                earlier = earlier.try_union(filter.clone())?;
            }
            if Self::after_in_tree(child, peers.clone())? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn generate_component(&self, executed: &UnionMap) -> IslResult<Vec<Graft>> {
        if let Some(shift) = self.component_shift(executed)? {
            return shift.generate();
        }
        let ordered = order_executed(executed.clone(), DEFAULT_UNION_SIZE)?;
        self.generate_component_regions(&ordered)
    }

    fn generate_component_regions(&self, executed: &UnionMap) -> IslResult<Vec<Graft>> {
        let domain = executed.clone().try_domain()?.try_as_set()?;
        if let Some(band) = &self.0.schedule_node {
            return self.tree_regions(band, executed, domain);
        }
        self.generate_parallel_regions(executed, self.map_regions(executed, &domain)?)
    }

    fn generate_parallel_regions(
        &self,
        executed: &UnionMap,
        regions: Vec<BasicSet>,
    ) -> IslResult<Vec<Graft>> {
        if regions.len() <= 1 {
            return self.generate_sorted_regions(executed, regions);
        }
        let groups = crate::graph::try_sccs_by(regions, |left, right| {
            Ok::<_, IslError>(!self.join_basic_prefix(left, right)?.try_is_empty()?)
        })?;
        let independent = groups.len() > 1;
        let mut result = Vec::new();
        for group in groups {
            self.ctx().check_tick()?;
            let grafts = self.generate_sorted_regions(executed, group)?;
            result.extend(if independent {
                graft::fuse(self, grafts)?
            } else {
                grafts
            });
        }
        if independent {
            result.sort_by(|left, right| graft::compare_guard(&left.guard, &right.guard));
        }
        Ok(result)
    }

    fn join_basic_prefix(&self, left: &BasicSet, right: &BasicSet) -> IslResult<BasicMap> {
        self.ctx().check_tick()?;
        let mut relation = BasicMap::try_from_domain_and_range(left.clone(), right.clone())?;
        for i in 0..self.0.depth {
            relation = relation.try_equate(MapDim::In, i, MapDim::Out, i)?;
        }
        Ok(relation)
    }

    fn join_prefix(&self, left: &Set, right: &Set) -> IslResult<Map> {
        self.ctx().check_tick()?;
        let mut relation = Map::try_from_domain_and_range(left.clone(), right.clone())?;
        for i in 0..self.0.depth {
            relation = relation.try_equate(MapDim::In, i, MapDim::Out, i)?;
        }
        Ok(relation)
    }

    fn generate_sorted_regions(
        &self,
        executed: &UnionMap,
        regions: Vec<BasicSet>,
    ) -> IslResult<Vec<Graft>> {
        let depth = self.0.depth;
        if regions.len() <= 1 {
            return match regions.into_iter().next() {
                Some(bounds) => self.generate_region(executed.clone(), bounds),
                None => Ok(Vec::new()),
            };
        }
        let order = crate::graph::try_sccs_by(regions, |left, right| {
            let relation = self.join_basic_prefix(left, right)?.try_order_ge(
                MapDim::In,
                depth,
                MapDim::Out,
                depth,
            )?;
            Ok::<_, IslError>(!relation.try_is_empty()?)
        })?;
        let mut result = Vec::new();
        for group in order {
            self.ctx().check_tick()?;
            if group.len() == 1 {
                let bounds = group.into_iter().next().expect("one region");
                result.extend(self.generate_region(executed.clone(), bounds)?);
            } else {
                let split = self.split_ordering_cycle(group)?;
                result.extend(self.generate_sorted_regions(executed, split)?);
            }
        }
        Ok(result)
    }

    fn split_ordering_cycle(&self, group: Vec<BasicSet>) -> IslResult<Vec<BasicSet>> {
        let mut group = group.into_iter();
        let first = group
            .next()
            .ok_or_else(|| invalid("empty schedule component"))?;
        let mut pieces = vec![first];
        let depth = self.0.depth;
        for region in group {
            self.ctx().check_tick()?;
            let mut split = vec![region.clone()];
            for prior in pieces {
                if !prior.try_is_disjoint_from(&region)? {
                    return Err(invalid("schedule regions in an ordering cycle overlap"));
                }
                let relation = self.join_basic_prefix(&region, &prior)?;
                let before = relation
                    .try_order_gt(MapDim::In, depth, MapDim::Out, depth)?
                    .try_range()?;
                if before.try_is_empty()? {
                    split.push(prior);
                } else {
                    split.push(before.clone());
                    let after = Set::from_basic_set(prior)
                        .try_subtract(Set::from_basic_set(before))?
                        .try_make_disjoint()?;
                    split.extend(after.basic_sets());
                }
            }
            pieces = split;
        }
        Ok(pieces)
    }
}
