use crate::native_relation::RelationData;
use crate::relation::{MapCore, TupleShape, align_params, map_space};
use crate::tuple::{Dyn, TupleSpec};
use crate::{Context, Map, SpaceDim, UnionMap};
use rug::Integer;

#[must_use]
pub struct UnionAccessInfo<S: TupleSpec = Dyn, A: TupleSpec = Dyn, T: TupleSpec = Dyn> {
    sink: UnionMap<S, A>,
    must_source: Option<UnionMap<S, A>>,
    may_source: Option<UnionMap<S, A>>,
    kill: Option<UnionMap<S, A>>,
    schedule_map: Option<UnionMap<S, T>>,
}

impl<S: TupleSpec, A: TupleSpec, T: TupleSpec> Clone for UnionAccessInfo<S, A, T> {
    fn clone(&self) -> Self {
        Self {
            sink: self.sink.clone(),
            must_source: self.must_source.clone(),
            may_source: self.may_source.clone(),
            kill: self.kill.clone(),
            schedule_map: self.schedule_map.clone(),
        }
    }
}

impl<S: TupleSpec, A: TupleSpec> UnionAccessInfo<S, A, Dyn> {
    pub fn from_sink(sink: UnionMap<S, A>) -> Self {
        Self {
            sink,
            must_source: None,
            may_source: None,
            kill: None,
            schedule_map: None,
        }
    }
}

impl<S: TupleSpec, A: TupleSpec, T: TupleSpec> UnionAccessInfo<S, A, T> {
    pub fn ctx(&self) -> &Context {
        self.sink.ctx()
    }

    pub fn set_must_source(mut self, source: UnionMap<S, A>) -> Self {
        self.sink.ctx().assert_same(source.ctx());
        self.must_source = Some(source);
        self
    }

    pub fn set_may_source(mut self, source: UnionMap<S, A>) -> Self {
        self.sink.ctx().assert_same(source.ctx());
        self.may_source = Some(source);
        self
    }

    pub fn set_kill(mut self, kill: UnionMap<S, A>) -> Self {
        self.sink.ctx().assert_same(kill.ctx());
        self.kill = Some(kill);
        self
    }

    pub fn set_schedule_map<T2: TupleSpec>(
        self,
        schedule_map: UnionMap<S, T2>,
    ) -> UnionAccessInfo<S, A, T2> {
        self.sink.ctx().assert_same(schedule_map.ctx());
        UnionAccessInfo {
            sink: self.sink,
            must_source: self.must_source,
            may_source: self.may_source,
            kill: self.kill,
            schedule_map: Some(schedule_map),
        }
    }
    pub fn set_schedule(self, schedule: crate::Schedule<S>) -> UnionAccessInfo<S, A, Dyn> {
        self.set_schedule_map(schedule.get_map())
    }

    pub fn compute_flow(self) -> UnionFlow<S, A> {
        let ctx = self.sink.ctx().clone();
        let must_dependence = self.must_source.as_ref().map_or_else(
            || UnionMap::empty_in(&ctx),
            |source| {
                ordered_dependences(
                    source,
                    &self.sink,
                    self.schedule_map.as_ref(),
                    self.kill.as_ref(),
                    false,
                )
            },
        );
        let possible_must_dependence = self.must_source.as_ref().map_or_else(
            || UnionMap::empty_in(&ctx),
            |source| {
                ordered_dependences(
                    source,
                    &self.sink,
                    self.schedule_map.as_ref(),
                    self.kill.as_ref(),
                    true,
                )
            },
        );
        let barriers = match (&self.must_source, &self.kill) {
            (Some(source), Some(kill)) => Some(source.clone().union(kill.clone())),
            (Some(source), None) => Some(source.clone()),
            (None, Some(kill)) => Some(kill.clone()),
            (None, None) => None,
        };
        let may_dependence = self.may_source.as_ref().map_or_else(
            || UnionMap::empty_in(&ctx),
            |source| {
                possible_dependences(
                    source,
                    &self.sink,
                    self.schedule_map.as_ref(),
                    barriers.as_ref(),
                )
            },
        );

        let may_covered = possible_must_dependence
            .clone()
            .union(may_dependence.clone())
            .range();
        let must_no_source_domain = self.sink.domain().subtract(may_covered);
        let must_no_source = self.sink.clone().intersect_domain(must_no_source_domain);
        let must_covered = possible_must_dependence.range();
        let may_no_source_domain = self.sink.domain().subtract(must_covered);
        let may_no_source = self.sink.intersect_domain(may_no_source_domain);

        UnionFlow {
            must_dependence,
            possible_must_dependence,
            may_dependence,
            must_no_source,
            may_no_source,
        }
    }
}

#[must_use]
pub struct UnionFlow<S: TupleSpec = Dyn, A: TupleSpec = Dyn> {
    must_dependence: UnionMap<S, S>,
    possible_must_dependence: UnionMap<S, S>,
    may_dependence: UnionMap<S, S>,
    must_no_source: UnionMap<S, A>,
    may_no_source: UnionMap<S, A>,
}

impl<S: TupleSpec, A: TupleSpec> Clone for UnionFlow<S, A> {
    fn clone(&self) -> Self {
        Self {
            must_dependence: self.must_dependence.clone(),
            possible_must_dependence: self.possible_must_dependence.clone(),
            may_dependence: self.may_dependence.clone(),
            must_no_source: self.must_no_source.clone(),
            may_no_source: self.may_no_source.clone(),
        }
    }
}

impl<S: TupleSpec, A: TupleSpec> UnionFlow<S, A> {
    pub fn must_dependence(&self) -> UnionMap<S, S> {
        self.must_dependence.clone()
    }

    pub fn may_dependence(&self) -> UnionMap<S, S> {
        self.may_dependence.clone()
    }

    pub fn full_must_dependence(&self) -> UnionMap<S, S> {
        self.must_dependence.clone()
    }

    pub fn full_may_dependence(&self) -> UnionMap<S, S> {
        self.possible_must_dependence
            .clone()
            .union(self.may_dependence.clone())
    }

    pub fn must_no_source(&self) -> UnionMap<S, A> {
        self.must_no_source.clone()
    }

    pub fn may_no_source(&self) -> UnionMap<S, A> {
        self.may_no_source.clone()
    }
    pub fn possible_must_dependence(&self) -> UnionMap<S, S> {
        self.possible_must_dependence.clone()
    }
}

fn possible_dependences<S: TupleSpec, A: TupleSpec, T: TupleSpec>(
    source: &UnionMap<S, A>,
    sink: &UnionMap<S, A>,
    schedule: Option<&UnionMap<S, T>>,
    barriers: Option<&UnionMap<S, A>>,
) -> UnionMap<S, S> {
    let candidates = source.clone().apply_range(sink.clone().reverse());
    let Some(schedule) = schedule else {
        return candidates;
    };
    let ordered = restrict_to_schedule_order(candidates, schedule);
    let Some(barriers) = barriers else {
        return ordered;
    };
    let latest_barrier = ordered_dependences(barriers, sink, Some(schedule), None, true);
    let source_to_barrier = source.clone().apply_range(barriers.clone().reverse());
    let source_before_barrier = restrict_to_schedule_order(source_to_barrier, schedule);
    let blocked = source_before_barrier.apply_range(latest_barrier);
    subtract_relations(ordered, &blocked)
}

fn ordered_dependences<S: TupleSpec, A: TupleSpec, T: TupleSpec>(
    source: &UnionMap<S, A>,
    sink: &UnionMap<S, A>,
    schedule: Option<&UnionMap<S, T>>,
    kill: Option<&UnionMap<S, A>>,
    include_kill_ties: bool,
) -> UnionMap<S, S> {
    let candidates = source.clone().apply_range(sink.clone().reverse());
    let Some(schedule) = schedule else {
        return candidates;
    };
    let source_events =
        kill.map_or_else(|| source.clone(), |kill| source.clone().union(kill.clone()));
    let event_candidates = source_events.clone().apply_range(sink.clone().reverse());
    let ordered_events = restrict_to_schedule_order(event_candidates, schedule);
    let event_schedule = schedule.clone().intersect_domain(source_events.domain());
    let latest_time = ordered_events
        .reverse()
        .apply_range(event_schedule)
        .coalesce()
        .lexmax();
    let source_schedule = schedule.clone().intersect_domain(source.domain());
    let mut result = latest_time
        .clone()
        .apply_range(source_schedule.clone().reverse())
        .reverse()
        .intersect(candidates.clone());
    let lexically_latest = candidates.reverse().lexmax().reverse();
    result = result.intersect(lexically_latest);
    if !include_kill_ties {
        let same_time = source_schedule
            .clone()
            .apply_range(source_schedule.reverse());
        let ambiguous_sources = same_time
            .cores
            .iter()
            .filter(|relation| relation.domain != relation.range)
            .flat_map(|relation| [relation.domain.clone(), relation.range.clone()])
            .collect::<Vec<_>>();
        result = UnionMap::from_cores(
            result.ctx().clone(),
            result
                .cores
                .iter()
                .filter(|dependence| !ambiguous_sources.contains(&dependence.domain))
                .cloned()
                .collect(),
        );
        if let Some(kill) = kill {
            let effective_kill = kill.clone().subtract(source.clone());
            let kill_times = schedule
                .clone()
                .intersect_domain(effective_kill.domain())
                .range();
            let sinks_with_latest_kill = latest_time.intersect_range(kill_times).domain();
            let killed = result.clone().intersect_range(sinks_with_latest_kill);
            result = result.subtract(killed);
        }
    }
    result.coalesce()
}

fn restrict_to_schedule_order<S: TupleSpec, T: TupleSpec>(
    candidates: UnionMap<S, S>,
    schedule: &UnionMap<S, T>,
) -> UnionMap<S, S> {
    let mut cores = Vec::new();
    for candidate in candidates.cores.iter() {
        for source_schedule in schedule
            .cores
            .iter()
            .filter(|map| map.domain == candidate.domain)
        {
            for sink_schedule in schedule
                .cores
                .iter()
                .filter(|map| map.domain == candidate.range && map.range == source_schedule.range)
            {
                if let Some(core) =
                    restrict_core_to_schedule_order(candidate, source_schedule, sink_schedule)
                {
                    cores.push(core);
                }
            }
        }
    }
    UnionMap::from_cores(candidates.ctx().clone(), cores)
}

fn subtract_relations<S: TupleSpec>(
    left: UnionMap<S, S>,
    right: &UnionMap<S, S>,
) -> UnionMap<S, S> {
    let cores = left
        .cores
        .iter()
        .map(|core| {
            right
                .cores
                .iter()
                .filter(|other| other.domain == core.domain && other.range == core.range)
                .fold(
                    Map::<Dyn, Dyn>::from_core(left.ctx().clone(), core.clone()),
                    |map, other| {
                        map.subtract(Map::<Dyn, Dyn>::from_core(
                            left.ctx().clone(),
                            other.clone(),
                        ))
                    },
                )
                .core
                .as_ref()
                .clone()
        })
        .collect();
    UnionMap::from_cores(left.ctx().clone(), cores)
}

fn restrict_core_to_schedule_order(
    candidate: &MapCore,
    source_schedule: &MapCore,
    sink_schedule: &MapCore,
) -> Option<MapCore> {
    let times = source_schedule.range.arity();
    if times == 0 || sink_schedule.range.arity() != times {
        return None;
    }
    let params = align_params(
        &align_params(&candidate.params, &source_schedule.params),
        &sink_schedule.params,
    );
    let sources = candidate.domain.arity();
    let sinks = candidate.range.arity();
    let combined_range = TupleShape::Flat {
        name: None,
        arity: sinks + 2 * times,
    };
    let target_space = map_space(
        candidate.relation.space().ctx(),
        &params,
        &candidate.domain,
        &combined_range,
    );
    let candidate_space = map_space(
        candidate.relation.space().ctx(),
        &params,
        &candidate.domain,
        &candidate.range,
    );
    let source_space = map_space(
        candidate.relation.space().ctx(),
        &params,
        &source_schedule.domain,
        &source_schedule.range,
    );
    let sink_space = map_space(
        candidate.relation.space().ctx(),
        &params,
        &sink_schedule.domain,
        &sink_schedule.range,
    );
    let candidate_visible = (0..params.len() + sources + sinks).collect::<Vec<_>>();
    let mut source_visible = (0..params.len() + sources).collect::<Vec<_>>();
    source_visible.extend((0..times).map(|position| params.len() + sources + sinks + position));
    let mut sink_visible = (0..params.len()).collect::<Vec<_>>();
    sink_visible.extend((0..sinks).map(|position| params.len() + sources + position));
    sink_visible
        .extend((0..times).map(|position| params.len() + sources + sinks + times + position));
    let relation = candidate
        .relation
        .clone()
        .align_parameters(&candidate.params, &params, candidate_space)
        .remap_visible(target_space.clone(), &candidate_visible)
        .intersect(
            source_schedule
                .relation
                .clone()
                .align_parameters(&source_schedule.params, &params, source_space)
                .remap_visible(target_space.clone(), &source_visible),
        )
        .intersect(
            sink_schedule
                .relation
                .clone()
                .align_parameters(&sink_schedule.params, &params, sink_space)
                .remap_visible(target_space.clone(), &sink_visible),
        );
    let ordered = (0..times)
        .map(|position| {
            let mut branch = relation.clone();
            for prior in 0..position {
                let mut equality = vec![Integer::from(0); 1 + target_space.total_dim()];
                equality[1 + params.len() + sources + sinks + prior] = Integer::from(1);
                equality[1 + params.len() + sources + sinks + times + prior] = Integer::from(-1);
                branch = branch.add_equality(equality);
            }
            let mut inequality = vec![Integer::from(0); 1 + target_space.total_dim()];
            inequality[0] = Integer::from(-1);
            inequality[1 + params.len() + sources + sinks + position] = Integer::from(-1);
            inequality[1 + params.len() + sources + sinks + times + position] = Integer::from(1);
            branch.add_inequality(inequality)
        })
        .reduce(RelationData::union)?;
    let final_space = map_space(
        candidate.relation.space().ctx(),
        &params,
        &candidate.domain,
        &candidate.range,
    );
    Some(MapCore {
        params,
        domain: candidate.domain.clone(),
        range: candidate.range.clone(),
        relation: ordered
            .project_out(SpaceDim::Out, sinks, 2 * times)
            .reset_space(final_space),
    })
}
