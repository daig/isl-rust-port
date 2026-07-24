use isl::Context;

fn main() {
    Context::with(|ctx| {
        let value = ctx.val(1);
        std::thread::spawn(move || drop(value));
    });
}
