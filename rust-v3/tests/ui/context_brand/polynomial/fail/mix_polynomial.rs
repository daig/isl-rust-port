use isl::{Context, LocalSpace, QPolynomial};

fn main() {
    Context::with(|left| {
        let local = LocalSpace::from_space(left.set_space(0, 1));
        Context::with(|right| {
            let _ = QPolynomial::constant(local, right.val(1));
        });
    });
}
