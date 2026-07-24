use isl::Context;

fn requires_static<T: 'static>(_: T) {}

fn main() {
    Context::with(|ctx| requires_static(ctx.val(1)));
}
