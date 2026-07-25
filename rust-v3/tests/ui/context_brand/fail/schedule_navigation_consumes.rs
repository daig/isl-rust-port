use isl::{Context, Schedule, UnionSet};

fn main() {
    Context::with(|ctx| {
        let schedule = Schedule::<isl::Dyn>::from_domain(UnionSet::empty(ctx.params_space(0)));
        let root = schedule.root();
        let _leaf = root.child(0);
        let _ = root.kind();
    });
}
