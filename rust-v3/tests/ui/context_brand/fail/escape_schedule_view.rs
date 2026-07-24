use isl::{Context, Dyn, Schedule, UnionSet};

fn main() {
    let _escaped = Context::with(|ctx| {
        let schedule = Schedule::from_domain(UnionSet::<Dyn>::empty(ctx.params_space(0)));
        let root = schedule.root();
        root.view()
    });
}
