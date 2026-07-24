use isl::{Context, Schedule, Set, SetSpace, UnionSet};

fn main() {
    Context::with(|left| {
        let set = Set::<isl::Dyn>::universe(
            SetSpace::<isl::Dyn>::try_from_space(left.set_space(0, 0)).unwrap(),
        );
        let schedule =
            Schedule::from_domain(UnionSet::<isl::Dyn>::empty(left.params_space(0)).add_set(set));
        Context::with(|right| {
            let _ = schedule.root().insert_mark(right.id("mark"));
        });
    });
}
