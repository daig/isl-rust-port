use isl::Context;

fn main() {
    let _escaped = Context::with(|ctx| ctx.int_vec([1, 2]));
}
