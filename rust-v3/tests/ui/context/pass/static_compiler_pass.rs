use isl::{Context, Schedule, Set, SetSpace, UnionSet, Val};

struct CompilerPass {
    ctx: Context,
    domain: Set,
    schedule: Schedule,
}

fn assert_static<T: 'static>(_: &T) {}

fn main() {
    let pass = Context::with(|ctx| {
        let domain = Set::universe(SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap());
        let schedule =
            Schedule::from_domain(UnionSet::empty(ctx.params_space(0)).add_set(domain.clone()));
        CompilerPass { ctx, domain, schedule }
    });
    assert_static(&pass);
    assert!(pass.ctx.same_context(pass.domain.ctx()));
    assert!(pass.ctx.same_context(pass.schedule.ctx()));

    let value: Val = Context::with(|ctx| ctx.val(42));
    assert_static(&value);
    assert_eq!(value.to_i64(), Some(42));
}
