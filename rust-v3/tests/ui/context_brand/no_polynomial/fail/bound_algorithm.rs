use isl::{BoundAlgorithm, Context, ContextOptions};

fn main() {
    let _ = BoundAlgorithm::Range;
    let _ = ContextOptions::default().with_bound_algorithm(BoundAlgorithm::Range);
    Context::with(|ctx| {
        let _ = ctx.bound_algorithm();
        let _ = ctx.set_bound_algorithm(BoundAlgorithm::Bernstein);
    });
}
