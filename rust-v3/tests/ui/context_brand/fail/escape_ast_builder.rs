use isl::{AstBuild, Context, Set, SetSpace};

fn main() {
    let _escaped = Context::with(|ctx| {
        let set = Set::universe(SetSpace::try_from_space(ctx.set_space(0, 0)).unwrap());
        AstBuild::from_context(set)
    });
}
