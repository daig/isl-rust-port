use super::access::{domain_space, range_space};
use super::{AccessInfo, ExecutionOrder, UnionAccessInfo, UnionAccessInfoData, UnionFlow};
use crate::relation::check_named_alignment;
use crate::{
    Context, IslResult, Map, MapDim, MapSpace, ScheduleNode, ScheduleNodeKind, Space, SpaceTuple,
    UnionMap, Val,
};
use std::cmp::Ordering;

impl UnionAccessInfo {
    /// Compute dependences and the subsets of sinks without a source.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid schedule or access relations, unbounded
    /// optimization, or interruption.
    pub fn try_compute_flow(self) -> IslResult<UnionFlow> {
        compute(&self.0)
    }

    /// Compute dependences and the subsets of sinks without a source.
    ///
    /// # Panics
    ///
    /// Panics if the computation fails or is interrupted.
    #[must_use]
    #[track_caller]
    pub fn compute_flow(self) -> UnionFlow {
        self.try_compute_flow()
            .expect("could not compute union flow")
    }
}

impl UnionMap {
    /// Compute flow from this sink using a union-map schedule.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid access or schedule relations, unbounded
    /// optimization, or interruption.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to a different context.
    pub fn try_compute_flow(
        self,
        must_source: Self,
        may_source: Self,
        schedule: Self,
    ) -> IslResult<UnionFlow> {
        self.ctx().assert_same(must_source.ctx());
        self.ctx().assert_same(may_source.ctx());
        self.ctx().assert_same(schedule.ctx());
        let kill = Self::empty(self.parameter_space().clone());
        compute(&UnionAccessInfoData {
            sink: self,
            must_source,
            may_source,
            kill,
            order: ExecutionOrder::ScheduleMap(schedule),
        })
    }

    /// Compute flow from this sink using a union-map schedule.
    ///
    /// # Panics
    ///
    /// Panics if operands belong to different contexts, or if the computation
    /// fails or is interrupted.
    #[must_use]
    #[track_caller]
    pub fn compute_flow(self, must_source: Self, may_source: Self, schedule: Self) -> UnionFlow {
        self.try_compute_flow(must_source, may_source, schedule)
            .expect("could not compute union flow")
    }
}

fn compute(input: &UnionAccessInfoData) -> IslResult<UnionFlow> {
    let ctx = input.sink.ctx();
    ctx.check_tick()?;
    let order_parameters = match &input.order {
        ExecutionOrder::Schedule(tree) => tree.parameter_space(),
        ExecutionOrder::ScheduleMap(map) => map.parameter_space(),
    };
    let mut parameters = input.sink.parameter_space().clone();
    for model in [
        input.must_source.parameter_space(),
        input.may_source.parameter_space(),
        input.kill.parameter_space(),
        order_parameters,
    ] {
        ctx.check_tick()?;
        check_named_alignment(&parameters, model)?;
        parameters = parameters.align_params(model);
    }
    let original_must = input.must_source.clone().align_params(&parameters);
    let original_may = input.may_source.clone().align_params(&parameters);
    let kill = input.kill.clone().align_params(&parameters);
    let has_kill = !kill.try_is_empty()?;
    // Kills stop the search like writes. Classify what survives against
    // the original source relations after projecting away the schedule.
    let must = original_must.clone().try_union(kill)?;
    let may = original_may.clone().try_subtract(must.clone())?;
    let input_maps = [input.sink.clone().align_params(&parameters), must, may];

    let mut result = Results::new(&parameters);
    match &input.order {
        ExecutionOrder::Schedule(tree) => {
            let mut leaves = Vec::new();
            tree.try_foreach_schedule_node_top_down(|node| {
                if node.kind() != ScheduleNodeKind::Leaf {
                    return Ok(true);
                }
                let prefix = node
                    .try_prefix_schedule_relation()?
                    .align_params(&parameters);
                leaves.push((node.clone(), prefix));
                Ok(false)
            })?;
            let mut accesses = Accesses::default();
            for (node, prefix) in leaves {
                ctx.check_tick()?;
                for (maps, destination) in input_maps.iter().zip(accesses.groups()) {
                    ctx.check_tick()?;
                    let maps = introduce_schedule(maps, &prefix)?;
                    for map in maps.entries() {
                        ctx.check_tick()?;
                        destination.push((map, node.clone()));
                    }
                }
            }
            result.collect(accesses, before_node, ScheduleNode::try_same_position)?;
        }
        ExecutionOrder::ScheduleMap(schedule) => {
            let schedule = schedule.clone().align_params(&parameters);
            let mut accesses = Accesses::default();
            for (maps, destination) in input_maps.iter().zip(accesses.groups()) {
                ctx.check_tick()?;
                let maps = introduce_schedule(maps, &schedule)?;
                for map in maps.entries() {
                    ctx.check_tick()?;
                    let constants = fixed_schedule_coordinates(&map)?;
                    destination.push((map, constants));
                }
            }
            let before_ctx = ctx.clone();
            let tie_ctx = ctx.clone();
            result.collect(
                accesses,
                move |a, b| {
                    Ok(schedule_difference(&before_ctx, a, b)?
                        .map_or(2 * a.len().min(b.len()), |(i, ordering)| {
                            2 * i + usize::from(ordering == Ordering::Less)
                        }))
                },
                move |a, b| Ok(schedule_difference(&tie_ctx, a, b)?.is_none()),
            )?;
        }
    }

    if has_kill {
        let moved = intersect_source_data(&result.must, &original_may)?;
        result.must = intersect_source_data(&result.must, &original_must)?;
        let sources = original_must.try_union(original_may)?;
        result.may = intersect_source_data(&result.may, &sources)?.try_union(moved)?;
    }
    result.finish()
}

// Retain the iteration domain next to the schedule coordinates: [S -> D] -> A.
fn introduce_schedule(accesses: &UnionMap, schedule: &UnionMap) -> IslResult<UnionMap> {
    let prefix = schedule.clone().try_reverse()?.try_range_map()?;
    prefix.try_apply_range(accesses.clone())
}

fn before_node(first: &ScheduleNode, second: &ScheduleNode) -> IslResult<usize> {
    let shared = first.try_shared_ancestor(second)?;
    let depth = shared.try_schedule_depth()?;
    let before = shared.kind() == ScheduleNodeKind::Sequence
        && first.try_ancestor_child_position(&shared)?
            < second.try_ancestor_child_position(&shared)?;
    Ok(2 * depth + usize::from(before))
}

#[derive(Clone)]
struct ScheduleCoordinates(Vec<Option<Val>>);

impl ScheduleCoordinates {
    fn len(&self) -> usize {
        self.0.len()
    }
}

fn fixed_schedule_coordinates(access: &Map) -> IslResult<ScheduleCoordinates> {
    let domain = domain_space(access).unwrap();
    let count = domain
        .as_space()
        .tuple_dim(SpaceTuple::In)
        .expect("wrapped schedule");
    let mut values = Vec::with_capacity(count);
    for i in 0..count {
        access.ctx().check_tick()?;
        let value = access.plain_val_if_fixed(MapDim::In, i);
        values.push((!value.is_nan()).then_some(value));
    }
    Ok(ScheduleCoordinates(values))
}

fn schedule_difference(
    ctx: &Context,
    first: &ScheduleCoordinates,
    second: &ScheduleCoordinates,
) -> IslResult<Option<(usize, Ordering)>> {
    for (i, (a, b)) in first.0.iter().zip(&second.0).enumerate() {
        ctx.check_tick()?;
        if let (Some(a), Some(b)) = (a, b) {
            let ordering = a.partial_cmp(b).expect("finite schedule coordinates");
            if ordering != Ordering::Equal {
                return Ok(Some((i, ordering)));
            }
        }
    }
    Ok(None)
}

struct Accesses<T> {
    sinks: Vec<(Map, T)>,
    must: Vec<(Map, T)>,
    may: Vec<(Map, T)>,
}

impl<T> Default for Accesses<T> {
    fn default() -> Self {
        Self {
            sinks: Vec::new(),
            must: Vec::new(),
            may: Vec::new(),
        }
    }
}

impl<T> Accesses<T> {
    fn groups(&mut self) -> [&mut Vec<(Map, T)>; 3] {
        [&mut self.sinks, &mut self.must, &mut self.may]
    }
}

struct Results {
    must: UnionMap,
    may: UnionMap,
    must_no_source: UnionMap,
    may_no_source: UnionMap,
}

impl Results {
    fn new(parameters: &Space) -> Self {
        let empty = UnionMap::empty(parameters.clone());
        Self {
            must: empty.clone(),
            may: empty.clone(),
            must_no_source: empty.clone(),
            may_no_source: empty,
        }
    }

    fn collect<T: Clone, B, C>(
        &mut self,
        accesses: Accesses<T>,
        before: B,
        coscheduled: C,
    ) -> IslResult<()>
    where
        B: Fn(&T, &T) -> IslResult<usize> + Clone + 'static,
        C: Fn(&T, &T) -> IslResult<bool> + Clone + 'static,
    {
        for (sink, position) in accesses.sinks {
            let ctx = sink.ctx().clone();
            ctx.check_tick()?;
            let array = range_space(&sink);
            let mut input = AccessInfo::new_fallible(sink, position, before.clone())
                .set_coscheduled_fallible(coscheduled.clone());
            for (sources, must) in [(&accesses.must, true), (&accesses.may, false)] {
                for (source, position) in sources {
                    ctx.check_tick()?;
                    if range_space(source) == array {
                        input = input.add_source(source.clone(), must, position.clone());
                    }
                }
            }
            let flow = input.compute_full_flow()?;
            self.must_no_source = self
                .must_no_source
                .clone()
                .add_map(flow.try_no_source(true)?.try_domain_factor_range()?);
            self.may_no_source = self
                .may_no_source
                .clone()
                .add_map(flow.try_no_source(false)?.try_domain_factor_range()?);
            flow.try_foreach(|dep, must, _| {
                let curried = MapSpace::try_from_space(dep.space().clone())
                    .expect("dependence space")
                    .range_curry();
                let dep = dep
                    .try_reset_space(curried.into_space())?
                    .try_factor_range()?;
                let destination = if must { &mut self.must } else { &mut self.may };
                *destination = destination.clone().add_map(dep);
                Ok(())
            })?;
        }
        Ok(())
    }

    fn finish(self) -> IslResult<UnionFlow> {
        UnionFlow::try_from_parts(
            self.must.clone().try_range_factor_domain()?,
            &self.may.clone().try_range_factor_domain()?,
            self.must,
            &self.may,
            self.must_no_source,
            &self.may_no_source,
        )
    }
}

fn intersect_source_data(deps: &UnionMap, accesses: &UnionMap) -> IslResult<UnionMap> {
    let mut result = UnionMap::empty(deps.parameter_space().clone());
    for dep in deps.entries() {
        for access in accesses.entries() {
            deps.ctx().check_tick()?;
            let data = dep
                .space()
                .nested(SpaceTuple::Out)
                .expect("full dependence range");
            if dep
                .space()
                .tuple_is_equal(SpaceTuple::In, access.space(), SpaceTuple::In)
                && data.tuple_is_equal(SpaceTuple::Out, access.space(), SpaceTuple::Out)
            {
                result = result.add_map(dep.clone().try_intersect_range_factor_range(access)?);
            }
        }
    }
    Ok(result)
}
