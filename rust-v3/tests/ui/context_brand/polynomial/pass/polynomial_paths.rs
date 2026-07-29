use isl::{
    BoundAlgorithm, Context, ContextOptions, LocalSpace, PwQPolynomial, QPolynomial,
    QPolynomialFold, QPolynomialNodeKind, SetSpace,
};

fn preserve<'id>(value: QPolynomial<'id>) -> QPolynomial<'id> {
    value
}

fn main() {
    Context::with(|ctx| {
        let _algorithm: BoundAlgorithm = ctx.bound_algorithm();
        let _ = ctx.set_bound_algorithm(BoundAlgorithm::Range);
        let _ = ContextOptions::default().with_bound_algorithm(BoundAlgorithm::Range);
        let runtime = ctx.set_space(0, 1);
        let local = LocalSpace::from(runtime.clone());
        let polynomial = preserve(QPolynomial::constant(local, ctx.val(3)));
        assert_eq!(polynomial.node_kind(), QPolynomialNodeKind::Constant);
        let space = SetSpace::try_from_space(runtime).unwrap();
        let piecewise = PwQPolynomial::empty(space.clone());
        let fold = QPolynomialFold::empty(isl::FoldKind::Min, space);
        let _ = (polynomial, piecewise, fold);
    });
}
