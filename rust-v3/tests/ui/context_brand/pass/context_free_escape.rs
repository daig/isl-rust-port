use isl::Context;

fn main() {
    let summary = Context::with(|ctx| {
        let token = ctx.cancel_token();
        let worker = token.clone();
        std::thread::spawn(move || worker.cancel()).join().unwrap();
        (ctx.val(42).to_i64().unwrap(), token.is_cancelled())
    });
    assert_eq!(summary, (42, true));
}
