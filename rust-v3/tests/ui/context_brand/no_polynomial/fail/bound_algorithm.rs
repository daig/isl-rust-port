use isl::{BernsteinRecurse, BoundAlgorithm, Context, ContextOptions};

fn main() {
    let _ = BoundAlgorithm::Range;
    let _ = ContextOptions::default().with_bound_algorithm(BoundAlgorithm::Range);
    let _ = ContextOptions::default().with_bernstein_recurse(BernsteinRecurse::Full);
    let _ = ContextOptions::default().with_bernstein_triangulate(false);
    Context::with(|ctx| {
        let _ = ctx.bound_algorithm();
        ctx.set_bound_algorithm(BoundAlgorithm::Bernstein);
        let _ = ctx.bernstein_recurse();
        ctx.set_bernstein_recurse(BernsteinRecurse::Factors);
        let _ = ctx.bernstein_triangulate();
        ctx.set_bernstein_triangulate(true);
    });
}
