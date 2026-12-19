use crate::{Context, Schedule, Space, SpaceTuple, UnionMap, UnionSet};
use core::fmt;
use std::rc::Rc;

/// The mutually exclusive execution-order witness for dependence input.
pub enum ExecutionOrder<'id> {
    Schedule(Schedule<'id>),
    ScheduleMap(UnionMap<'id>),
}

impl<'id> Clone for ExecutionOrder<'id> {
    fn clone(&self) -> Self {
        match self {
            Self::Schedule(schedule) => Self::Schedule(schedule.clone()),
            Self::ScheduleMap(map) => Self::ScheduleMap(map.clone()),
        }
    }
}

impl fmt::Debug for ExecutionOrder<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Schedule(schedule) => f.debug_tuple("Schedule").field(schedule).finish(),
            Self::ScheduleMap(map) => f.debug_tuple("ScheduleMap").field(map).finish(),
        }
    }
}

/// Logical state of a [`UnionAccessInfo`] handle.
///
/// Pass to [`UnionAccessInfo::new`]. Prefer [`UnionAccessInfoData::from_sink`] plus
/// struct-update syntax for sparse construction.
#[derive(Debug)]
pub struct UnionAccessInfoData<'id> {
    pub sink: UnionMap<'id>,
    pub must_source: UnionMap<'id>,
    pub may_source: UnionMap<'id>,
    pub kill: UnionMap<'id>,
    pub order: ExecutionOrder<'id>,
}

impl<'id> Clone for UnionAccessInfoData<'id> {
    fn clone(&self) -> Self {
        Self {
            sink: self.sink.clone(),
            must_source: self.must_source.clone(),
            may_source: self.may_source.clone(),
            kill: self.kill.clone(),
            order: self.order.clone(),
        }
    }
}

impl<'id> UnionAccessInfoData<'id> {
    /// Default bag for a required sink: empty sources/kill and an empty schedule.
    #[must_use]
    pub fn from_sink(sink: UnionMap<'id>) -> Self {
        let parameters = sink.parameter_space().clone();
        Self {
            sink,
            must_source: UnionMap::empty(parameters.clone()),
            may_source: UnionMap::empty(parameters.clone()),
            kill: UnionMap::empty(parameters.clone()),
            order: ExecutionOrder::Schedule(Schedule::from_domain(UnionSet::empty(parameters))),
        }
    }
}

/// Persistent dependence-analysis input state; computation is intentionally absent.
pub struct UnionAccessInfo<'id>(Rc<UnionAccessInfoData<'id>>);

impl<'id> Clone for UnionAccessInfo<'id> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id> UnionAccessInfo<'id> {
    /// Builds access-info from its full logical state.
    ///
    /// # Panics
    ///
    /// Panics if any operand's parameter space disagrees with `sink`.
    #[must_use]
    #[track_caller]
    pub fn new(data: UnionAccessInfoData<'id>) -> Self {
        let UnionAccessInfoData {
            sink,
            must_source,
            may_source,
            kill,
            order,
        } = data;
        let parameters = sink.parameter_space();
        validate_parameters(parameters, must_source.parameter_space());
        validate_parameters(parameters, may_source.parameter_space());
        validate_parameters(parameters, kill.parameter_space());
        let order = match order {
            ExecutionOrder::Schedule(schedule) => {
                validate_parameters(parameters, schedule.parameter_space());
                ExecutionOrder::Schedule(schedule)
            }
            ExecutionOrder::ScheduleMap(schedule) => {
                validate_parameters(parameters, schedule.parameter_space());
                ExecutionOrder::ScheduleMap(schedule)
            }
        };
        Self(crate::cow::new(UnionAccessInfoData {
            sink,
            must_source,
            may_source,
            kill,
            order,
        }))
    }

    /// Minimal constructor: required sink, empty sources/kill, empty schedule.
    #[must_use]
    pub fn from_sink(sink: UnionMap<'id>) -> Self {
        Self::new(UnionAccessInfoData::from_sink(sink))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.sink.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space<'id> {
        self.0.sink.parameter_space()
    }

    #[must_use]
    pub fn sink(&self) -> &UnionMap<'id> {
        &self.0.sink
    }

    #[must_use]
    pub fn must_source(&self) -> &UnionMap<'id> {
        &self.0.must_source
    }

    #[must_use]
    pub fn may_source(&self) -> &UnionMap<'id> {
        &self.0.may_source
    }

    #[must_use]
    pub fn kill(&self) -> &UnionMap<'id> {
        &self.0.kill
    }

    #[must_use]
    pub fn execution_order(&self) -> &ExecutionOrder<'id> {
        &self.0.order
    }

    #[must_use]
    #[track_caller]
    pub fn set_must_source(mut self, relation: UnionMap<'id>) -> Self {
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).must_source = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_may_source(mut self, relation: UnionMap<'id>) -> Self {
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).may_source = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_kill(mut self, relation: UnionMap<'id>) -> Self {
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).kill = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_schedule(mut self, schedule: Schedule<'id>) -> Self {
        validate_parameters(self.parameter_space(), schedule.parameter_space());
        crate::cow::make_mut(&mut self.0).order = ExecutionOrder::Schedule(schedule);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_schedule_map(mut self, schedule: UnionMap<'id>) -> Self {
        validate_parameters(self.parameter_space(), schedule.parameter_space());
        crate::cow::make_mut(&mut self.0).order = ExecutionOrder::ScheduleMap(schedule);
        self
    }
}

impl fmt::Debug for UnionAccessInfo<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionAccessInfo")
            .field("sink", &self.0.sink)
            .field("must_source", &self.0.must_source)
            .field("may_source", &self.0.may_source)
            .field("kill", &self.0.kill)
            .field("order", &self.0.order)
            .finish()
    }
}

struct UnionFlowInner<'id> {
    must_dependence: UnionMap<'id>,
    may_dependence: UnionMap<'id>,
    full_must_dependence: UnionMap<'id>,
    full_may_dependence: UnionMap<'id>,
    must_no_source: UnionMap<'id>,
    may_no_source: UnionMap<'id>,
}

impl<'id> Clone for UnionFlowInner<'id> {
    fn clone(&self) -> Self {
        Self {
            must_dependence: self.must_dependence.clone(),
            may_dependence: self.may_dependence.clone(),
            full_must_dependence: self.full_must_dependence.clone(),
            full_may_dependence: self.full_may_dependence.clone(),
            must_no_source: self.must_no_source.clone(),
            may_no_source: self.may_no_source.clone(),
        }
    }
}

/// A fully materialized dependence result produced outside this model-only milestone.
pub struct UnionFlow<'id>(Rc<UnionFlowInner<'id>>);

impl<'id> Clone for UnionFlow<'id> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id> UnionFlow<'id> {
    /// Materialize results from the dependence producer. Each non-must input
    /// contains the possible, non-definite results only.
    ///
    /// Full dependences have the form `Source -> [Sink -> Data]`. The producer
    /// supplies the corresponding existential projections `Source -> Sink`
    /// until relation projection is available on this substrate.
    #[allow(dead_code)] // Internal seam for the flow computation.
    #[must_use]
    #[track_caller]
    pub(crate) fn from_parts(
        must_dependence: UnionMap<'id>,
        non_must_dependence: &UnionMap<'id>,
        full_must_dependence: UnionMap<'id>,
        full_non_must_dependence: &UnionMap<'id>,
        must_no_source: UnionMap<'id>,
        non_must_no_source: &UnionMap<'id>,
    ) -> Self {
        let parameters = must_dependence.parameter_space();
        for relation in [
            non_must_dependence,
            &full_must_dependence,
            full_non_must_dependence,
            &must_no_source,
            non_must_no_source,
        ] {
            validate_parameters(parameters, relation.parameter_space());
        }
        for full in [&full_must_dependence, full_non_must_dependence] {
            assert!(
                full.entries()
                    .all(|map| map.space().nested(SpaceTuple::Out).is_some()),
                "full dependence requires a wrapped sink and data range"
            );
        }
        let may_dependence = include_must(&must_dependence, non_must_dependence);
        let full_may_dependence = include_must(&full_must_dependence, full_non_must_dependence);
        let may_no_source = include_must(&must_no_source, non_must_no_source);
        Self(crate::cow::new(UnionFlowInner {
            must_dependence,
            may_dependence,
            full_must_dependence,
            full_may_dependence,
            must_no_source,
            may_no_source,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.must_dependence.ctx()
    }

    /// Definite dependences, without the accessed data.
    #[must_use]
    pub fn must_dependence(&self) -> &UnionMap<'id> {
        &self.0.must_dependence
    }

    /// Possible dependences, including the definite ones, without the accessed data.
    #[must_use]
    pub fn may_dependence(&self) -> &UnionMap<'id> {
        &self.0.may_dependence
    }

    /// Definite dependences from source to the wrapped sink and accessed data.
    #[must_use]
    pub fn full_must_dependence(&self) -> &UnionMap<'id> {
        &self.0.full_must_dependence
    }

    /// Possible dependences, including the definite ones, with accessed data.
    #[must_use]
    pub fn full_may_dependence(&self) -> &UnionMap<'id> {
        &self.0.full_may_dependence
    }

    #[must_use]
    pub fn must_no_source(&self) -> &UnionMap<'id> {
        &self.0.must_no_source
    }

    /// Sink accesses possibly without a source, including those definitely without one.
    #[must_use]
    pub fn may_no_source(&self) -> &UnionMap<'id> {
        &self.0.may_no_source
    }
}

impl fmt::Debug for UnionFlow<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionFlow")
            .field("must_dependence", &self.0.must_dependence)
            .field("may_dependence", &self.0.may_dependence)
            .field("full_must_dependence", &self.0.full_must_dependence)
            .field("full_may_dependence", &self.0.full_may_dependence)
            .field("must_no_source", &self.0.must_no_source)
            .field("may_no_source", &self.0.may_no_source)
            .finish()
    }
}

fn include_must<'id>(must: &UnionMap<'id>, non_must: &UnionMap<'id>) -> UnionMap<'id> {
    non_must.entries().fold(must.clone(), UnionMap::add_map)
}

fn validate_parameters<'id>(expected: &Space<'id>, actual: &Space<'id>) {
    assert_eq!(expected, actual, "dependence parameter-space mismatch");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BasicMap, Constraint, LocalSpace, Map, MapSpace, ScheduleNodeKind, SetSpace, SpaceDim,
    };
    use std::fmt::Write as _;

    fn dynamic_relation<'id>(ctx: &Context<'id>, name: &str) -> UnionMap<'id> {
        let parameters = ctx.params_space(0);
        let space = ctx
            .map_space(0, 1, 1)
            .set_tuple_name(crate::SpaceTuple::In, name);
        let space = MapSpace::try_from_space(space).expect("map-shaped space");
        UnionMap::empty(parameters).add_map(Map::universe(space))
    }

    #[test]
    fn full_constructor_matches_from_sink_defaults_and_setters() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(0);
            let sink = UnionMap::empty(parameters.clone());
            let must = dynamic_relation(&ctx, "must");
            let may = dynamic_relation(&ctx, "may");
            let kill = dynamic_relation(&ctx, "kill");
            let schedule = Schedule::from_domain(UnionSet::empty(parameters.clone()));

            let via_setters = UnionAccessInfo::from_sink(sink.clone())
                .set_must_source(must.clone())
                .set_may_source(may.clone())
                .set_kill(kill.clone())
                .set_schedule(schedule.clone());
            let via_new = UnionAccessInfo::new(UnionAccessInfoData {
                must_source: must.clone(),
                may_source: may.clone(),
                kill: kill.clone(),
                order: ExecutionOrder::Schedule(schedule),
                ..UnionAccessInfoData::from_sink(sink)
            });
            assert!(
                via_new
                    .must_source()
                    .plain_is_equal(via_setters.must_source())
            );
            assert!(
                via_new
                    .may_source()
                    .plain_is_equal(via_setters.may_source())
            );
            assert!(via_new.kill().plain_is_equal(via_setters.kill()));
            assert!(matches!(
                via_new.execution_order(),
                ExecutionOrder::Schedule(_)
            ));
            assert!(matches!(
                UnionAccessInfo::from_sink(UnionMap::empty(parameters))
                    .execution_order(),
                ExecutionOrder::Schedule(schedule)
                    if schedule.domain().is_empty()
                        && schedule.root().kind() == ScheduleNodeKind::Domain
            ));
        });
    }

    #[test]
    fn access_input_supports_both_execution_order_witnesses() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(0);
            let sink = UnionMap::empty(parameters.clone());
            let schedule = Schedule::from_domain(UnionSet::empty(parameters.clone()));
            let access = UnionAccessInfo::from_sink(sink).set_schedule(schedule);
            assert!(matches!(
                access.execution_order(),
                ExecutionOrder::Schedule(_)
            ));

            let access = access.set_schedule_map(UnionMap::empty(parameters.clone()));
            assert!(matches!(
                access.execution_order(),
                ExecutionOrder::ScheduleMap(_)
            ));
            let extension = Schedule::from_extension(UnionMap::empty(parameters.clone()));
            let access = access.set_schedule(extension);
            assert!(matches!(
                access.execution_order(),
                ExecutionOrder::Schedule(schedule)
                    if schedule.root().kind() == ScheduleNodeKind::Extension
            ));

            let must = dynamic_relation(&ctx, "must");
            let may = dynamic_relation(&ctx, "may");
            let kill = dynamic_relation(&ctx, "kill");
            let access = access
                .set_must_source(must.clone())
                .set_may_source(may.clone())
                .set_kill(kill.clone());
            assert!(access.must_source().plain_is_equal(&must));
            assert!(access.may_source().plain_is_equal(&may));
            assert!(access.kill().plain_is_equal(&kill));
        });
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn rejected_setters_leave_shared_access_state_unchanged() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(0);
            let access = UnionAccessInfo::from_sink(UnionMap::empty(parameters.clone()));
            let original = access.clone();
            let mismatched = UnionMap::empty(ctx.params_space(1));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = access.set_must_source(mismatched);
                }))
                .is_err()
            );
            assert!(original.must_source().is_empty());
            assert_eq!(original.parameter_space(), &parameters);
        });
    }

    fn statement_space<'id>(ctx: &Context<'id>, name: &str, n: usize) -> SetSpace<'id> {
        SetSpace::try_from_space(
            ctx.set_space(1, n)
                .set_dim_name(SpaceDim::Param, 0, "p")
                .set_tuple_name(SpaceTuple::Set, name),
        )
        .expect("set-shaped space")
    }

    fn access_space<'id>(ctx: &Context<'id>, sink: &str, data: &str) -> MapSpace<'id> {
        MapSpace::from_domain_and_range(
            statement_space(ctx, sink, 0),
            statement_space(ctx, data, 1),
        )
    }

    fn projected<'id>(ctx: &Context<'id>, source: &str, sink: &str) -> Map<'id> {
        Map::universe(MapSpace::from_domain_and_range(
            statement_space(ctx, source, 0),
            statement_space(ctx, sink, 0),
        ))
    }

    fn fixed_data<'id>(ctx: &Context<'id>, space: MapSpace<'id>, index: i64) -> Map<'id> {
        let local = LocalSpace::from(space.into_space());
        let constraint = Constraint::equality(local.clone(), ctx.int_vec([-index, 0, 1]));
        Map::from_basic_map(BasicMap::from_constraints(local, vec![constraint]))
    }

    fn full<'id>(ctx: &Context<'id>, source: &str, sink: &str, data: &str, i: i64) -> Map<'id> {
        let space = MapSpace::from_domain_and_range(
            statement_space(ctx, source, 0),
            access_space(ctx, sink, data).wrap(),
        );
        fixed_data(ctx, space, i)
    }

    #[test]
    fn flow_results_match_c_fixture() {
        Context::with(|ctx| {
            // The same source/sink/data tuples and accesses as the FLOW C oracle.
            let parameters = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
            let empty = UnionMap::empty(parameters.clone());
            let definite = projected(&ctx, "W", "Rmust");
            let possible = projected(&ctx, "P", "Rmay");
            let full_definite = full(&ctx, "W", "Rmust", "A", 2);
            let full_possible = full(&ctx, "P", "Rmay", "B", 3);
            let definitely_missing = fixed_data(&ctx, access_space(&ctx, "Rnone", "C"), 4);
            let possibly_missing = fixed_data(&ctx, access_space(&ctx, "Rmay", "B"), 3);

            let flow = UnionFlow::from_parts(
                empty.clone().add_map(definite.clone()),
                &empty.clone().add_map(possible.clone()),
                empty.clone().add_map(full_definite.clone()),
                &empty.clone().add_map(full_possible.clone()),
                empty.clone().add_map(definitely_missing.clone()),
                &empty.clone().add_map(possibly_missing.clone()),
            );
            let expected = [
                (
                    "MUST",
                    flow.must_dependence(),
                    empty.clone().add_map(definite.clone()),
                ),
                (
                    "MAY",
                    flow.may_dependence(),
                    empty.clone().add_map(definite).add_map(possible),
                ),
                (
                    "FULL_MUST",
                    flow.full_must_dependence(),
                    empty.clone().add_map(full_definite.clone()),
                ),
                (
                    "FULL_MAY",
                    flow.full_may_dependence(),
                    empty.clone().add_map(full_definite).add_map(full_possible),
                ),
                (
                    "MUST_NO_SOURCE",
                    flow.must_no_source(),
                    empty.clone().add_map(definitely_missing.clone()),
                ),
                (
                    "MAY_NO_SOURCE",
                    flow.may_no_source(),
                    empty
                        .clone()
                        .add_map(definitely_missing)
                        .add_map(possibly_missing),
                ),
            ];
            let mut actual = String::new();
            for (name, getter, expected) in expected {
                writeln!(
                    actual,
                    "{name}|{}|{}",
                    getter.len(),
                    u8::from(getter.plain_is_equal(&expected)),
                )
                .unwrap();
                assert_eq!(getter.parameter_space(), &parameters);
            }
            assert_eq!(actual, include_str!("../tests/fixtures/union_flow.txt"));
            assert!(flow.ctx().same(&ctx));
            assert!(
                flow.clone()
                    .full_may_dependence()
                    .plain_is_equal(flow.full_may_dependence())
            );
        });
    }

    #[test]
    fn inclusive_may_results_merge_same_space_disjuncts() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
            let empty = UnionMap::empty(parameters);
            let full_definite = empty.clone().add_map(full(&ctx, "W", "R", "A", 2));
            let full_possible = empty.clone().add_map(full(&ctx, "W", "R", "A", 3));
            let projection = empty.clone().add_map(projected(&ctx, "W", "R"));
            let missing_definite =
                empty
                    .clone()
                    .add_map(fixed_data(&ctx, access_space(&ctx, "R", "A"), 2));
            let missing_possible = empty.add_map(fixed_data(&ctx, access_space(&ctx, "R", "A"), 3));
            let flow = UnionFlow::from_parts(
                projection.clone(),
                &projection,
                full_definite.clone(),
                &full_possible,
                missing_definite.clone(),
                &missing_possible,
            );
            for (inclusive, definite, possible) in [
                (flow.full_may_dependence(), &full_definite, &full_possible),
                (flow.may_no_source(), &missing_definite, &missing_possible),
            ] {
                assert_eq!(inclusive.len(), 1);
                let map = inclusive.entries().next().unwrap();
                let disjuncts = map.basic_maps().collect::<Vec<_>>();
                assert_eq!(disjuncts.len(), 2);
                for relation in [definite, possible] {
                    let expected = relation
                        .entries()
                        .next()
                        .unwrap()
                        .basic_maps()
                        .next()
                        .unwrap();
                    assert!(
                        disjuncts
                            .iter()
                            .any(|basic| basic.plain_is_equal(&expected))
                    );
                }
            }
        });
    }

    #[test]
    fn flow_parts_require_matching_parameters_and_wrapped_full_dependences() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
            let empty = UnionMap::empty(parameters);
            let mismatched = UnionMap::empty(ctx.params_space(0));
            let unwrapped = empty.clone().add_map(projected(&ctx, "W", "R"));
            for (full_must, full_non_must) in [
                (mismatched, empty.clone()),
                (unwrapped, empty.clone()),
                (
                    empty.clone(),
                    empty.clone().add_map(projected(&ctx, "W", "R")),
                ),
            ] {
                assert!(
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        let _ = UnionFlow::from_parts(
                            empty.clone(),
                            &empty,
                            full_must,
                            &full_non_must,
                            empty.clone(),
                            &empty,
                        );
                    }))
                    .is_err()
                );
            }
        });
    }
}
