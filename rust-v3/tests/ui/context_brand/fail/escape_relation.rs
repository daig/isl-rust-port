use isl::{Context, Dyn, Set, SetSpace};

fn main() {
    let _escaped = Context::with(|ctx| {
        Set::<Dyn>::universe(SetSpace::<Dyn>::try_from_space(ctx.set_space(0, 1)).unwrap())
    });
}
