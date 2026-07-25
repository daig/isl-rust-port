use isl::{Context, Set, SetSpace};

fn main() {
    let _escaped = Context::with(|ctx| {
        Set::universe(SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap())
    });
}
