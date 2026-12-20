use super::{FoldKind, PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold};
use super::{UnionPwQPolynomial, UnionPwQPolynomialFold};
use crate::{Context, LocalSpace, Set, SetDim, SetSpace};

#[path = "c_oracle.rs"]
mod c_oracle;

#[test]
fn stage3a_polynomial_coalescing_matches_c() {
    let ctx = Context::new();
    let space = SetSpace::anonymous(&ctx, 0, 1);
    let local = LocalSpace::from(space.clone().into_space());
    let interval = |lo, hi| {
        Set::universe(space.clone())
            .lower_bound_val(SetDim::Set, 0, lo)
            .unwrap()
            .upper_bound_val(SetDim::Set, 0, hi)
    };
    let a = interval(0, 2);
    let b = interval(3, 5);
    let full = interval(0, 5);
    let x = QPolynomial::variable(local.clone(), 0);
    let piecewise = PwQPolynomial::empty(space.clone())
        .add_piece(a.clone().unwrap(), x.clone())
        .add_piece(b.clone().unwrap(), x.clone());
    let union = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise.clone());
    let expected = PwQPolynomial::empty(space.clone()).add_piece(full.clone().unwrap(), x.clone());
    for actual in [
        piecewise.coalesce().unwrap(),
        union.coalesce().unwrap().entries().next().unwrap(),
    ] {
        let counts = format!("{} {} 1", actual.len(), actual.domain().n_basic_set());
        assert!(actual.plain_is_equal(&expected));
        assert_eq!(
            c_oracle::run_oracle(&[
                "STAGE3A-CONTAINER".into(),
                "pw-qpolynomial".into(),
                "{ [x] -> x : 0 <= x <= 2; [x] -> x : 3 <= x <= 5 }".into(),
                "{ [x] -> x : 0 <= x <= 5 }".into(),
            ]),
            counts
        );
    }

    let fold = QPolynomialFold::empty(FoldKind::Max, space.clone())
        .add_piece(x)
        .add_piece(QPolynomial::constant(local, ctx.val(4)));
    let piecewise = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
        .add_piece(a.unwrap(), fold.clone())
        .add_piece(b.unwrap(), fold.clone());
    let union = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
        .add_piece(piecewise.clone());
    let expected = PwQPolynomialFold::empty(FoldKind::Max, space).add_piece(full.unwrap(), fold);
    for actual in [
        piecewise.coalesce().unwrap(),
        union.coalesce().unwrap().entries().next().unwrap(),
    ] {
        let counts = format!("{} {} 1", actual.len(), actual.domain().n_basic_set());
        assert!(actual.plain_is_equal(&expected));
        assert_eq!(
            c_oracle::run_oracle(&[
                "STAGE3A-CONTAINER".into(),
                "pw-qpolynomial-fold".into(),
                "{ [x] -> max(x,4) : 0 <= x <= 2; [x] -> max(x,4) : 3 <= x <= 5 }".into(),
                "{ [x] -> max(x,4) : 0 <= x <= 5 }".into(),
            ]),
            counts
        );
    }
}
