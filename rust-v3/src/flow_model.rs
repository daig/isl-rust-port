use crate::{Context, Dyn, Schedule, Space, TupleSpec, UnionMap};
use core::fmt;
use std::rc::Rc;

/// The mutually exclusive execution-order witness for dependence input.
pub enum ExecutionOrder<'id, S = Dyn> {
    Schedule(Schedule<'id, S>),
    ScheduleMap(UnionMap<'id, S, Dyn>),
}

impl<'id, S> Clone for ExecutionOrder<'id, S> {
    fn clone(&self) -> Self {
        match self {
            Self::Schedule(schedule) => Self::Schedule(schedule.clone()),
            Self::ScheduleMap(map) => Self::ScheduleMap(map.clone()),
        }
    }
}

impl<S> fmt::Debug for ExecutionOrder<'_, S> {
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
pub struct UnionAccessInfoData<'id, S = Dyn, A = Dyn> {
    pub sink: UnionMap<'id, S, A>,
    pub must_source: UnionMap<'id, S, A>,
    pub may_source: UnionMap<'id, S, A>,
    pub kill: UnionMap<'id, S, A>,
    pub order: ExecutionOrder<'id, S>,
}

impl<'id, S, A> Clone for UnionAccessInfoData<'id, S, A> {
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

impl<'id, S: TupleSpec, A: TupleSpec> UnionAccessInfoData<'id, S, A> {
    /// Default bag for a required sink: empty sources/kill and an empty schedule map.
    #[must_use]
    pub fn from_sink(sink: UnionMap<'id, S, A>) -> Self {
        let parameters = sink.parameter_space().clone();
        Self {
            sink,
            must_source: UnionMap::empty(parameters.clone()),
            may_source: UnionMap::empty(parameters.clone()),
            kill: UnionMap::empty(parameters.clone()),
            order: ExecutionOrder::ScheduleMap(UnionMap::empty(parameters)),
        }
    }
}

/// Persistent dependence-analysis input state; computation is intentionally absent.
pub struct UnionAccessInfo<'id, S = Dyn, A = Dyn>(Rc<UnionAccessInfoData<'id, S, A>>);

impl<'id, S, A> Clone for UnionAccessInfo<'id, S, A> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id, S: TupleSpec, A: TupleSpec> UnionAccessInfo<'id, S, A> {
    /// Builds access-info from its full logical state.
    ///
    /// # Panics
    ///
    /// Panics if any operand's parameter space disagrees with `sink`.
    #[must_use]
    #[track_caller]
    pub fn new(data: UnionAccessInfoData<'id, S, A>) -> Self {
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
                validate_parameters(parameters, schedule.domain().parameter_space());
                ExecutionOrder::Schedule(schedule)
            }
            ExecutionOrder::ScheduleMap(schedule) => {
                validate_parameters(parameters, schedule.parameter_space());
                ExecutionOrder::ScheduleMap(schedule.erase_range())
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

    /// Minimal constructor: required sink, empty sources/kill, empty schedule map.
    #[must_use]
    pub fn from_sink(sink: UnionMap<'id, S, A>) -> Self {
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
    pub fn sink(&self) -> &UnionMap<'id, S, A> {
        &self.0.sink
    }

    #[must_use]
    pub fn must_source(&self) -> &UnionMap<'id, S, A> {
        &self.0.must_source
    }

    #[must_use]
    pub fn may_source(&self) -> &UnionMap<'id, S, A> {
        &self.0.may_source
    }

    #[must_use]
    pub fn kill(&self) -> &UnionMap<'id, S, A> {
        &self.0.kill
    }

    #[must_use]
    pub fn execution_order(&self) -> &ExecutionOrder<'id, S> {
        &self.0.order
    }

    #[must_use]
    #[track_caller]
    pub fn set_must_source(mut self, relation: UnionMap<'id, S, A>) -> Self {
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).must_source = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_may_source(mut self, relation: UnionMap<'id, S, A>) -> Self {
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).may_source = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_kill(mut self, relation: UnionMap<'id, S, A>) -> Self {
        validate_parameters(self.parameter_space(), relation.parameter_space());
        crate::cow::make_mut(&mut self.0).kill = relation;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_schedule(mut self, schedule: Schedule<'id, S>) -> Self {
        validate_parameters(self.parameter_space(), schedule.domain().parameter_space());
        crate::cow::make_mut(&mut self.0).order = ExecutionOrder::Schedule(schedule);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_schedule_map<T: TupleSpec>(mut self, schedule: UnionMap<'id, S, T>) -> Self {
        validate_parameters(self.parameter_space(), schedule.parameter_space());
        let schedule = schedule.erase_range();
        crate::cow::make_mut(&mut self.0).order = ExecutionOrder::ScheduleMap(schedule);
        self
    }
}

impl<S, A> fmt::Debug for UnionAccessInfo<'_, S, A> {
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

struct UnionFlowInner<'id, S, A> {
    must_dependence: UnionMap<'id, S, S>,
    may_dependence: UnionMap<'id, S, S>,
    must_no_source: UnionMap<'id, S, A>,
    may_no_source: UnionMap<'id, S, A>,
}

impl<'id, S, A> Clone for UnionFlowInner<'id, S, A> {
    fn clone(&self) -> Self {
        Self {
            must_dependence: self.must_dependence.clone(),
            may_dependence: self.may_dependence.clone(),
            must_no_source: self.must_no_source.clone(),
            may_no_source: self.may_no_source.clone(),
        }
    }
}

/// A fully materialized dependence result produced outside this model-only milestone.
pub struct UnionFlow<'id, S = Dyn, A = Dyn>(Rc<UnionFlowInner<'id, S, A>>);

impl<'id, S, A> Clone for UnionFlow<'id, S, A> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id, S: TupleSpec, A: TupleSpec> UnionFlow<'id, S, A> {
    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn from_parts(
        must_dependence: UnionMap<'id, S, S>,
        may_dependence: UnionMap<'id, S, S>,
        must_no_source: UnionMap<'id, S, A>,
        may_no_source: UnionMap<'id, S, A>,
    ) -> Self {
        let parameters = must_dependence.parameter_space();
        validate_parameters(parameters, may_dependence.parameter_space());
        validate_parameters(parameters, must_no_source.parameter_space());
        validate_parameters(parameters, may_no_source.parameter_space());
        Self(crate::cow::new(UnionFlowInner {
            must_dependence,
            may_dependence,
            must_no_source,
            may_no_source,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.must_dependence.ctx()
    }

    #[must_use]
    pub fn must_dependence(&self) -> &UnionMap<'id, S, S> {
        &self.0.must_dependence
    }

    #[must_use]
    pub fn may_dependence(&self) -> &UnionMap<'id, S, S> {
        &self.0.may_dependence
    }

    #[must_use]
    pub fn must_no_source(&self) -> &UnionMap<'id, S, A> {
        &self.0.must_no_source
    }

    #[must_use]
    pub fn may_no_source(&self) -> &UnionMap<'id, S, A> {
        &self.0.may_no_source
    }
}

impl<S, A> fmt::Debug for UnionFlow<'_, S, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionFlow")
            .field("must_dependence", &self.0.must_dependence)
            .field("may_dependence", &self.0.may_dependence)
            .field("must_no_source", &self.0.must_no_source)
            .field("may_no_source", &self.0.may_no_source)
            .finish()
    }
}

fn validate_parameters<'id>(expected: &Space<'id>, actual: &Space<'id>) {
    assert_eq!(expected, actual, "dependence parameter-space mismatch");
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Map, MapSpace, Role, UnionSet};

    struct Statement;
    struct Array;

    fn relation<'id, D: 'static, R: 'static>(
        ctx: &Context<'id>,
    ) -> UnionMap<'id, Role<D>, Role<R>> {
        let parameters = ctx.params_space(0);
        let space = MapSpace::<Dyn, Dyn>::try_from_space(ctx.map_space(0, 1, 1))
            .expect("map-shaped space")
            .assume_roles::<D, R>();
        UnionMap::empty(parameters).add_map(Map::universe(space))
    }

    fn dynamic_relation<'id>(ctx: &Context<'id>, name: &str) -> UnionMap<'id, Dyn, Dyn> {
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
            let sink = UnionMap::<Dyn, Dyn>::empty(parameters.clone());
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
            assert!(via_new
                .must_source()
                .plain_is_equal(via_setters.must_source()));
            assert!(via_new.may_source().plain_is_equal(via_setters.may_source()));
            assert!(via_new.kill().plain_is_equal(via_setters.kill()));
            assert!(matches!(
                via_new.execution_order(),
                ExecutionOrder::Schedule(_)
            ));
            assert!(matches!(
                UnionAccessInfo::from_sink(UnionMap::<Dyn, Dyn>::empty(parameters))
                    .execution_order(),
                ExecutionOrder::ScheduleMap(map) if map.is_empty()
            ));
        });
    }

    #[test]
    fn access_input_supports_both_execution_order_witnesses() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(0);
            let sink = UnionMap::<Dyn, Dyn>::empty(parameters.clone());
            let schedule = Schedule::from_domain(UnionSet::empty(parameters.clone()));
            let access = UnionAccessInfo::from_sink(sink).set_schedule(schedule);
            assert!(matches!(
                access.execution_order(),
                ExecutionOrder::Schedule(_)
            ));

            let access = access.set_schedule_map(UnionMap::<Dyn, Dyn>::empty(parameters.clone()));
            assert!(matches!(
                access.execution_order(),
                ExecutionOrder::ScheduleMap(_)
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
            let access =
                UnionAccessInfo::from_sink(UnionMap::<Dyn, Dyn>::empty(parameters.clone()));
            let original = access.clone();
            let mismatched = UnionMap::<Dyn, Dyn>::empty(ctx.params_space(1));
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

    #[test]
    fn flow_result_fixture_retains_every_typed_nonempty_field() {
        Context::with(|ctx| {
            let must_dependence = relation::<Statement, Statement>(&ctx);
            let may_dependence = relation::<Statement, Statement>(&ctx);
            let must_no_source = relation::<Statement, Array>(&ctx);
            let may_no_source = relation::<Statement, Array>(&ctx);
            let flow = UnionFlow::from_parts(
                must_dependence.clone(),
                may_dependence.clone(),
                must_no_source.clone(),
                may_no_source.clone(),
            );
            assert!(flow.must_dependence().plain_is_equal(&must_dependence));
            assert!(flow.may_dependence().plain_is_equal(&may_dependence));
            assert!(flow.must_no_source().plain_is_equal(&must_no_source));
            assert!(flow.may_no_source().plain_is_equal(&may_no_source));
            assert!(flow.ctx().same(&ctx));

            let preserved = flow.clone();
            let mismatched =
                UnionMap::<Role<Statement>, Role<Statement>>::empty(ctx.params_space(1));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = UnionFlow::from_parts(
                        mismatched,
                        may_dependence,
                        must_no_source,
                        may_no_source,
                    );
                }))
                .is_err()
            );
            assert!(preserved.must_dependence().plain_is_equal(&must_dependence));
        });
    }
}
