use isl::Context;

fn main() {
    Context::with(|ctx| {
        std::thread::spawn(move || drop(ctx));
    });
}
