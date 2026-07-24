use isl::{Context, UnionSet};

fn main() {
    let _escaped = Context::with(|ctx| UnionSet::<isl::Dyn>::empty(ctx.params_space(0)));
}
