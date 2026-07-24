use isl::{Context, LocalSpace, PwQPolynomial, QPolynomial, QPolynomialFold, SetSpace};

fn preserve<'id>(value: QPolynomial<'id>) -> QPolynomial<'id> {
    value
}

fn main() {
    Context::with(|ctx| {
        let runtime = ctx.set_space(0, 1);
        let local = LocalSpace::from_space(runtime.clone());
        let polynomial = preserve(QPolynomial::constant(local, ctx.val(3)));
        let space = SetSpace::<isl::Dyn>::try_from_space(runtime).unwrap();
        let piecewise = PwQPolynomial::empty(space.clone());
        let fold = QPolynomialFold::empty(isl::FoldKind::Min, space);
        let _ = (polynomial, piecewise, fold);
    });
}
