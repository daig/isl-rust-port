use isl::{Context, LocalSpace, QPolynomial};

fn main() {
    let _escaped = Context::with(|ctx| {
        QPolynomial::<isl::Dyn>::constant(
            LocalSpace::from_space(ctx.set_space(0, 1)),
            ctx.val(1),
        )
    });
}
