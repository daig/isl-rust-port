use super::{Schedule, ScheduleConstraints, ScheduleNode};
use crate::{
    Context, MultiUnionPwAff, MultiVal, ScheduleError, ScheduleResult, Set, SetSpace, UnionMap,
    UnionSet,
};

fn fixture(ctx: &Context) -> (UnionSet, ScheduleNode, MultiVal) {
    let set = Set::universe(SetSpace::anonymous(ctx, 0, 1));
    let domain = UnionSet::from_set(set);
    let identity =
        UnionMap::from_union_pw_multi_aff(domain.clone().identity_union_pw_multi_aff().unwrap());
    let band = Schedule::from_domain(domain.clone())
        .root()
        .first_child()
        .insert_partial_schedule(
            MultiUnionPwAff::from_union_map(identity.unwrap())
                .unwrap()
                .unwrap(),
        )
        .unwrap();
    let sizes = MultiVal::new(SetSpace::anonymous(ctx, 0, 1), vec![ctx.val(4)]);
    (domain, band, sizes)
}

#[test]
fn scheduling_operations_propagate_quota_and_cancellation() {
    let ctx = Context::new();
    let (domain, band, sizes) = fixture(&ctx);
    let computations: [Box<dyn Fn() -> ScheduleResult<()>>; 4] = [
        Box::new(|| {
            ScheduleConstraints::on_domain(domain.clone())
                .compute_schedule()
                .map(drop)
        }),
        Box::new(|| band.schedule().map().map(drop)),
        Box::new(|| band.clone().band_tile(sizes.clone()).map(drop)),
        Box::new(|| band.child_at(0).group(ctx.id("group")).map(drop)),
    ];
    for computation in &computations {
        assert_eq!(
            ctx.with_max_operations(1, |_| computation()),
            Err(ScheduleError::Limit(crate::LimitError::QuotaExceeded {
                max_operations: 1
            }))
        );
        assert!(computation().is_ok());
    }
    let token = ctx.cancel_token();
    token.cancel();
    for computation in computations {
        assert_eq!(
            computation(),
            Err(ScheduleError::Limit(crate::LimitError::Aborted))
        );
    }
}

#[test]
fn scheduling_checks_context_before_interruption() {
    let ctx = Context::new();
    let foreign = Context::new();
    let (domain, band, _) = fixture(&ctx);
    let (foreign_domain, foreign_band, foreign_size) = fixture(&foreign);
    let empty = UnionMap::empty(ctx.params_space(0));
    let foreign_empty = UnionMap::empty(foreign.params_space(0));
    ctx.set_max_operations(1);
    ctx.cancel_token().cancel();
    let computations: [Box<dyn FnOnce()>; 5] = [
        Box::new(|| {
            let _ = domain.compute_schedule(empty, foreign_empty.clone());
        }),
        Box::new(|| {
            let _ = band.clone().group(foreign.id("other"));
        }),
        Box::new(|| {
            let _ = band.clone().band_tile(foreign_size);
        }),
        Box::new(|| {
            let _ = band.schedule().clone().intersect_domain(foreign_domain);
        }),
        Box::new(|| {
            let _ = band.schedule().plain_is_equal(foreign_band.schedule());
        }),
    ];
    for computation in computations {
        let panic =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(computation)).unwrap_err();
        let message = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .expect("panic string");
        assert!(message.contains("cannot combine isl objects from different contexts"));
    }
}
