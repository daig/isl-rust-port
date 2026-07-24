use isl::{Context, Schedule, Set, SetSpace, UnionSet};

fn main() {
    let _escaped = Context::with(|ctx| {
        let set = Set::<isl::Dyn>::universe(
            SetSpace::<isl::Dyn>::try_from_space(ctx.set_space(0, 0)).unwrap(),
        );
        let schedule =
            Schedule::from_domain(UnionSet::<isl::Dyn>::empty(ctx.params_space(0)).add_set(set));
        schedule.root().into_owned()
    });
}
