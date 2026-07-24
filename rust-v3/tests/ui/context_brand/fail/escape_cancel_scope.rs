use isl::Context;

fn main() {
    Context::with(|ctx| {
        let token = ctx.cancel_token();
        let mut escaped = None;
        let _ = ctx.with_cancellation(&token, |scope| {
            escaped = Some(scope);
        });
        let _ = escaped;
    });
}
