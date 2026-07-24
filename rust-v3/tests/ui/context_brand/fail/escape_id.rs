use isl::Context;

fn main() {
    let _escaped = Context::with(|ctx| ctx.id("i"));
}
