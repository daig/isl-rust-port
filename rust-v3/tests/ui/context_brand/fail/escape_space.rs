use isl::Context;

fn main() {
    let _escaped = Context::with(|ctx| ctx.set_space(0, 1));
}
