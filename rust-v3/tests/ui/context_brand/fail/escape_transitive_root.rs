use isl::{Context, UnionSet};

fn main() {
    let _escaped = Context::with(|ctx| UnionSet::empty(ctx.params_space(0)));
}
