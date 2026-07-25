use isl::{
    Dyn, PwQPolynomial, PwQPolynomialFold, QPolynomialFold, UnionPwQPolynomial,
    UnionPwQPolynomialFold,
};

fn old<'id>(
    fold: &QPolynomialFold<'id, Dyn>,
    piecewise: &PwQPolynomial<'id, Dyn>,
    piecewise_fold: &PwQPolynomialFold<'id, Dyn>,
    union: &UnionPwQPolynomial<'id>,
    union_fold: &UnionPwQPolynomialFold<'id>,
) {
    let _ = fold.at(0);
    let _ = piecewise.piece(0);
    let _ = piecewise_fold.piece(0);
    let _ = union.entry(0);
    let _ = union_fold.entry(0);
}

fn main() {}
