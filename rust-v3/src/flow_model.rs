mod access;
mod scheduled;

pub use access::{AccessInfo, AccessLevelBefore, AccessRestriction, Flow};

use crate::{Context, IslResult, Schedule, Space, SpaceTuple, UnionMap};
use core::fmt;
use std::rc::Rc;

/// The mutually exclusive execution-order witness for dependence input.
pub enum ExecutionOrder {
    Schedule(Schedule),
    ScheduleMap(UnionMap),
}

impl Clone for ExecutionOrder {
    fn clone(&self) -> Self {
        match self {
            Self::Schedule(schedule) => Self::Schedule(schedule.clone()),
            Self::ScheduleMap(map) => Self::ScheduleMap(map.clone()),
        }
    }
}

impl fmt::Debug for ExecutionOrder {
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
pub struct UnionAccessInfoData {
    pub sink: UnionMap,
    pub must_source: UnionMap,
    pub may_source: UnionMap,
    pub kill: UnionMap,
    pub order: ExecutionOrder,
}

impl Clone for UnionAccessInfoData {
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

impl UnionAccessInfoData {
    /// Default bag for a required sink: empty sources/kill and an empty schedule.
    #[must_use]
    pub fn from_sink(sink: impl std::borrow::Borrow<UnionMap>) -> Self {
        let sink = sink.borrow().clone();
        let parameters = sink.parameter_space().clone();
        Self {
            sink,
            must_source: UnionMap::empty(parameters.clone()),
            may_source: UnionMap::empty(parameters.clone()),
            kill: UnionMap::empty(parameters.clone()),
            order: ExecutionOrder::Schedule(Schedule::empty(parameters)),
        }
    }
}

/// Persistent dependence-analysis input state.
pub struct UnionAccessInfo(Rc<UnionAccessInfoData>);

impl Clone for UnionAccessInfo {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl UnionAccessInfo {
    /// Builds access-info from its full logical state.
    ///
    /// # Panics
    ///
    /// Panics if any operand's parameter space disagrees with `sink`.
    #[must_use]
    #[track_caller]
    pub fn new(data: UnionAccessInfoData) -> Self {
        let UnionAccessInfoData {
            sink,
            must_source,
            may_source,
            kill,
            order,
        } = data;
        let parameters = sink.parameter_space();
        let order_parameters = match &order {
            ExecutionOrder::Schedule(schedule) => schedule.parameter_space(),
            ExecutionOrder::ScheduleMap(schedule) => schedule.parameter_space(),
        };
        let operands = [
            must_source.parameter_space(),
            may_source.parameter_space(),
            kill.parameter_space(),
            order_parameters,
        ];
        for operand in operands {
            parameters.ctx().assert_same(operand.ctx());
        }
        for operand in operands {
            validate_parameters(parameters, operand);
        }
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
    pub fn from_sink(sink: impl std::borrow::Borrow<UnionMap>) -> Self {
        Self::new(UnionAccessInfoData::from_sink(sink))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.sink.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space {
        self.0.sink.parameter_space()
    }

    #[must_use]
    pub fn sink(&self) -> &UnionMap {
        &self.0.sink
    }

    #[must_use]
    pub fn must_source(&self) -> &UnionMap {
        &self.0.must_source
    }

    #[must_use]
    pub fn may_source(&self) -> &UnionMap {
        &self.0.may_source
    }

    #[must_use]
    pub fn kill(&self) -> &UnionMap {
        &self.0.kill
    }

    #[must_use]
    pub fn execution_order(&self) -> &ExecutionOrder {
        &self.0.order
    }

    #[must_use]
    #[track_caller]
    pub fn set_must_source(mut self, relation: impl std::borrow::Borrow<UnionMap>) -> Self {
        let relation = relation.borrow().clone();
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).must_source = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_may_source(mut self, relation: impl std::borrow::Borrow<UnionMap>) -> Self {
        let relation = relation.borrow().clone();
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).may_source = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_kill(mut self, relation: impl std::borrow::Borrow<UnionMap>) -> Self {
        let relation = relation.borrow().clone();
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).kill = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_schedule(mut self, schedule: impl std::borrow::Borrow<Schedule>) -> Self {
        let schedule = schedule.borrow().clone();
        validate_parameters(self.parameter_space(), schedule.parameter_space());
        crate::cow::make_mut(&mut self.0).order = ExecutionOrder::Schedule(schedule);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_schedule_map(mut self, schedule: impl std::borrow::Borrow<UnionMap>) -> Self {
        let schedule = schedule.borrow().clone();
        validate_parameters(self.parameter_space(), schedule.parameter_space());
        crate::cow::make_mut(&mut self.0).order = ExecutionOrder::ScheduleMap(schedule);
        self
    }
}

impl fmt::Debug for UnionAccessInfo {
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

struct UnionFlowInner {
    must_dependence: UnionMap,
    may_dependence: UnionMap,
    full_must_dependence: UnionMap,
    full_may_dependence: UnionMap,
    full_non_must_dependence: UnionMap,
    must_no_source: UnionMap,
    may_no_source: UnionMap,
    non_must_no_source: UnionMap,
}

impl Clone for UnionFlowInner {
    fn clone(&self) -> Self {
        Self {
            must_dependence: self.must_dependence.clone(),
            may_dependence: self.may_dependence.clone(),
            full_must_dependence: self.full_must_dependence.clone(),
            full_may_dependence: self.full_may_dependence.clone(),
            full_non_must_dependence: self.full_non_must_dependence.clone(),
            must_no_source: self.must_no_source.clone(),
            may_no_source: self.may_no_source.clone(),
            non_must_no_source: self.non_must_no_source.clone(),
        }
    }
}

/// Dependence relations and subsets of sinks without a source.
pub struct UnionFlow(Rc<UnionFlowInner>);

impl Clone for UnionFlow {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl UnionFlow {
    #[cfg(test)]
    fn from_parts(
        must_dependence: UnionMap,
        non_must_dependence: &UnionMap,
        full_must_dependence: UnionMap,
        full_non_must_dependence: &UnionMap,
        must_no_source: UnionMap,
        non_must_no_source: &UnionMap,
    ) -> Self {
        Self::try_from_parts(
            must_dependence,
            non_must_dependence,
            full_must_dependence,
            full_non_must_dependence,
            must_no_source,
            non_must_no_source,
        )
        .expect("valid flow parts")
    }

    #[track_caller]
    fn try_from_parts(
        must_dependence: UnionMap,
        non_must_dependence: &UnionMap,
        full_must_dependence: UnionMap,
        full_non_must_dependence: &UnionMap,
        must_no_source: UnionMap,
        non_must_no_source: &UnionMap,
    ) -> IslResult<Self> {
        let parameters = must_dependence.parameter_space();
        let operands = [
            non_must_dependence,
            &full_must_dependence,
            full_non_must_dependence,
            &must_no_source,
            non_must_no_source,
        ];
        for relation in operands {
            parameters.ctx().assert_same(relation.ctx());
        }
        for relation in operands {
            parameters.ctx().check_tick()?;
            validate_parameters(parameters, relation.parameter_space());
        }
        for full in [&full_must_dependence, full_non_must_dependence] {
            for map in full.entries() {
                parameters.ctx().check_tick()?;
                assert!(
                    map.space().nested(SpaceTuple::Out).is_some(),
                    "full dependence requires a wrapped sink and data range"
                );
            }
        }
        let may_dependence = must_dependence
            .clone()
            .try_union(non_must_dependence.clone())?;
        let full_may_dependence = full_must_dependence
            .clone()
            .try_union(full_non_must_dependence.clone())?;
        let may_no_source = must_no_source
            .clone()
            .try_union(non_must_no_source.clone())?;
        Ok(Self(crate::cow::new(UnionFlowInner {
            must_dependence,
            may_dependence,
            full_must_dependence,
            full_may_dependence,
            full_non_must_dependence: full_non_must_dependence.clone(),
            must_no_source,
            may_no_source,
            non_must_no_source: non_must_no_source.clone(),
        })))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.must_dependence.ctx()
    }

    /// Definite dependences, without the accessed data.
    #[must_use]
    pub fn must_dependence(&self) -> &UnionMap {
        &self.0.must_dependence
    }

    /// Possible dependences, including the definite ones, without the accessed data.
    #[must_use]
    pub fn may_dependence(&self) -> &UnionMap {
        &self.0.may_dependence
    }

    /// Definite dependences from source to the wrapped sink and accessed data.
    #[must_use]
    pub fn full_must_dependence(&self) -> &UnionMap {
        &self.0.full_must_dependence
    }

    /// Possible dependences, including the definite ones, with accessed data.
    #[must_use]
    pub fn full_may_dependence(&self) -> &UnionMap {
        &self.0.full_may_dependence
    }

    /// Full non-definite dependences, as returned by the legacy C
    /// `isl_union_map_compute_flow` possible-dependence output.
    #[must_use]
    pub fn full_non_must_dependence(&self) -> &UnionMap {
        &self.0.full_non_must_dependence
    }

    /// Sink accesses possibly without a source, outside the definite subset.
    #[must_use]
    pub fn non_must_no_source(&self) -> &UnionMap {
        &self.0.non_must_no_source
    }

    #[must_use]
    pub fn must_no_source(&self) -> &UnionMap {
        &self.0.must_no_source
    }

    /// Sink accesses possibly without a source, including those definitely without one.
    #[must_use]
    pub fn may_no_source(&self) -> &UnionMap {
        &self.0.may_no_source
    }
}

impl fmt::Debug for UnionFlow {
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

fn validate_parameters(expected: &Space, actual: &Space) {
    expected.ctx().assert_same(actual.ctx());
    assert_eq!(expected, actual, "dependence parameter-space mismatch");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::assert_panics;
    use crate::{
        BasicMap, Constraint, LocalSpace, Map, MapSpace, ScheduleNodeKind, SetSpace, SpaceDim,
        UnionSet,
    };
    use std::fmt::Write as _;

    fn dynamic_relation(ctx: &Context, name: &str) -> UnionMap {
        let parameters = ctx.params_space(0);
        let space = ctx.map_space(0, 1, 1).set_domain_tuple_name(name);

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
            assert_panics(|| {
                let _ = access.set_must_source(mismatched);
            });
            assert!(original.must_source().is_empty());
            assert_eq!(original.parameter_space(), &parameters);
        });
    }

    fn statement_space(ctx: &Context, name: &str, n: usize) -> SetSpace {
        ctx.set_space(1, n)
            .set_dim_name(crate::SetDim::Param, 0, "p")
            .set_tuple_name(name)
    }

    fn access_space(ctx: &Context, sink: &str, data: &str) -> MapSpace {
        MapSpace::from_domain_and_range(
            statement_space(ctx, sink, 0),
            statement_space(ctx, data, 1),
        )
    }

    fn projected(ctx: &Context, source: &str, sink: &str) -> Map {
        Map::universe(MapSpace::from_domain_and_range(
            statement_space(ctx, source, 0),
            statement_space(ctx, sink, 0),
        ))
    }

    fn fixed_data(ctx: &Context, space: MapSpace, index: i64) -> Map {
        let local = LocalSpace::from(space.into_space());
        let constraint = Constraint::equality(local.clone(), ctx.int_vec([-index, 0, 1]));
        Map::from_basic_map(BasicMap::from_constraints(local, vec![constraint]))
    }

    fn full(ctx: &Context, source: &str, sink: &str, data: &str, i: i64) -> Map {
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
            assert!(flow.ctx().same_context(&ctx));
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
