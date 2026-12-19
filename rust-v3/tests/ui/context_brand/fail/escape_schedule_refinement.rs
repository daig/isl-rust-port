use isl::{Context, Schedule, Set, SetSpace, UnionSet};

fn main() {
    let _escaped = Context::with(|ctx| {
        let set = Set::universe(
            SetSpace::try_from_space(ctx.set_space(0, 0)).unwrap(),
        );
        let schedule =
            Schedule::from_domain(UnionSet::empty(ctx.params_space(0)).add_set(set));
        schedule.root().child(0).insert_mark(ctx.id("mark"))
    });
}
