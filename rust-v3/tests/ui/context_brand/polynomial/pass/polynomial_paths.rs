use isl::{
    BernsteinRecurse, BoundAlgorithm, Context, ContextOptions, LocalSpace, PwQPolynomial,
    QPolynomial, QPolynomialFold, SetSpace,
};

fn preserve<'id>(value: QPolynomial<'id>) -> QPolynomial<'id> {
    value
}

fn main() {
    let options = ContextOptions::default()
        .with_bound_algorithm(BoundAlgorithm::Range)
        .with_bernstein_recurse(BernsteinRecurse::Full)
        .with_bernstein_triangulate(false);
    Context::with_options(options, |ctx| {
        assert_eq!(ctx.bound_algorithm(), BoundAlgorithm::Range);
        assert_eq!(ctx.bernstein_recurse(), BernsteinRecurse::Full);
        assert!(!ctx.bernstein_triangulate());
        ctx.set_bound_algorithm(BoundAlgorithm::Bernstein);
        ctx.set_bernstein_recurse(BernsteinRecurse::Factors);
        ctx.set_bernstein_triangulate(true);
        assert_eq!(ctx.bound_algorithm(), BoundAlgorithm::Bernstein);
        assert_eq!(ctx.bernstein_recurse(), BernsteinRecurse::Factors);
        assert!(ctx.bernstein_triangulate());
        let runtime = ctx.set_space(0, 1);
        let local = LocalSpace::from(runtime.clone());
        let polynomial = preserve(QPolynomial::constant(local, ctx.val(3)));
        let space = SetSpace::try_from_space(runtime).unwrap();
        let piecewise = PwQPolynomial::empty(space.clone());
        let fold = QPolynomialFold::empty(isl::FoldKind::Min, space);
        let _ = (polynomial, piecewise, fold);
    });
}
