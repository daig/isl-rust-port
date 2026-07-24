use isl::Context;

fn main() {
    let _escaped = Context::with(|ctx| ctx.val(1));
}
