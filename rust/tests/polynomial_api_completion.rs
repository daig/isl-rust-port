use isl::space::SetDim;
use isl::{
    Context, FoldType, Point, PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, Set,
    UnionPwQPolynomial, UnionPwQPolynomialFold, Val,
};
use std::collections::BTreeMap;

fn point(ctx: &Context, source: &str) -> Point {
    let singleton: Set = ctx.parse(source).unwrap();
    singleton.sample_point().unwrap()
}

#[test]
fn qpolynomial_construction_arithmetic_eval_and_terms_are_exact() {
    let ctx = Context::new();
    let domain: Set = ctx.parse("{ [i, j] }").unwrap();
    let space = domain.space();
    let i = QPolynomial::variable_on_domain(space.clone(), 0);
    let j = QPolynomial::variable_on_domain(space.clone(), 1);
    let three = QPolynomial::constant_on_domain(space, 3);
    let polynomial = i.clone() * i.clone() + j.scale(2) + three;
    let at = point(&ctx, "{ [4, 5] }");

    assert_eq!(polynomial.eval(&at).to_i64(), Some(29));
    assert_eq!(
        polynomial
            .clone()
            .scale(3)
            .scale_down(2)
            .eval(&at)
            .to_string(),
        "87/2"
    );
    assert_eq!(
        polynomial.clone().substitute_dim(1, &i).eval(&at).to_i64(),
        Some(27)
    );

    let terms = polynomial.terms().collect::<Vec<_>>();
    let by_exponents = terms
        .iter()
        .map(|term| (term.exponents.clone(), term.coefficient.to_string()))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(by_exponents.get(&vec![2, 0]).map(String::as_str), Some("1"));
    assert_eq!(by_exponents.get(&vec![0, 1]).map(String::as_str), Some("2"));
    assert_eq!(by_exponents.get(&vec![0, 0]).map(String::as_str), Some("3"));
    assert!(terms.iter().all(|term| term.dim(SetDim::Set) == 2));
}

#[test]
fn qpolynomial_terms_preserve_local_divisions() {
    let ctx = Context::new();
    let polynomial: QPolynomial = ctx.parse("{ [i] -> 3 * [(i + 1) / 2] + 2 * i }").unwrap();
    assert_eq!(polynomial.eval(&point(&ctx, "{ [4] }")).to_i64(), Some(14));
    let terms = polynomial.terms().collect::<Vec<_>>();

    assert_eq!(terms.len(), 2);
    assert!(terms.iter().all(|term| term.division_count() == 1));
    let local = terms
        .iter()
        .find(|term| term.division_exponent(0) == Some(1))
        .expect("local-division term");
    assert_eq!(local.coefficient().to_i64(), Some(-3));
    assert_eq!(local.dim(SetDim::Set), 1);
    assert_eq!(local.exponent(SetDim::Set, 0), Some(0));
    let definition = local.division(0).expect("local-division definition");
    assert_eq!(definition.eval(&point(&ctx, "{ [4] }")).to_string(), "2");

    let linear = terms
        .iter()
        .find(|term| term.exponent(SetDim::Set, 0) == Some(1))
        .expect("linear term");
    assert_eq!(linear.coefficient().to_i64(), Some(5));
    assert_eq!(linear.division_exponent(0), Some(0));
}

#[test]
fn qpolynomial_dimension_transforms_preserve_variable_meaning() {
    let ctx = Context::new();
    let polynomial: QPolynomial = ctx.parse("[n, unused] -> { [i, j] -> n + i }").unwrap();

    let polynomial = polynomial.drop_params(1..2).rename_param(0, "size");
    assert_eq!(polynomial.dim(SetDim::Param), 1);
    assert_eq!(polynomial.find_dim_by_name(SetDim::Param, "size"), Some(0));

    let dropped = polynomial.clone().drop_domain_dims(1..2);
    assert_eq!(dropped.dim(SetDim::Set), 1);
    assert_eq!(
        dropped
            .eval(&point(&ctx, "[size] -> { [4] : size = 7 }"))
            .to_i64(),
        Some(11)
    );

    let inserted = dropped.insert_domain_dims(0, 1);
    assert_eq!(inserted.dim(SetDim::Set), 2);
    assert_eq!(
        inserted
            .eval(&point(&ctx, "[size] -> { [99, 4] : size = 7 }"))
            .to_i64(),
        Some(11)
    );
}

#[test]
fn piecewise_domain_arithmetic_and_extrema_are_observable() {
    let ctx = Context::new();
    let polynomial: PwQPolynomial = ctx
        .parse("{ [i] -> i : 0 <= i <= 2; [i] -> 10 - i : 3 <= i <= 4 }")
        .unwrap();

    assert_eq!(polynomial.n_pieces(), 2);
    assert_eq!(polynomial.eval(&point(&ctx, "{ [2] }")).to_i64(), Some(2));
    assert_eq!(polynomial.eval(&point(&ctx, "{ [4] }")).to_i64(), Some(6));
    assert_eq!(polynomial.min().to_i64(), Some(0));
    assert_eq!(polynomial.max().to_i64(), Some(7));

    let restricted: Set = ctx.parse("{ [i] : 1 <= i <= 3 }").unwrap();
    let restricted = polynomial.clone().intersect_domain(restricted);
    assert!(restricted.eval(&point(&ctx, "{ [0] }")).is_nan());
    assert_eq!(restricted.eval(&point(&ctx, "{ [3] }")).to_i64(), Some(7));

    let removed: Set = ctx.parse("{ [i] : i = 2 }").unwrap();
    let removed = polynomial.clone().subtract_domain(removed);
    assert!(removed.eval(&point(&ctx, "{ [2] }")).is_nan());
    assert_eq!(removed.eval(&point(&ctx, "{ [1] }")).to_i64(), Some(1));

    let left: PwQPolynomial = ctx.parse("{ [i] -> i : 0 <= i <= 1 }").unwrap();
    let right: PwQPolynomial = ctx.parse("{ [i] -> 10 + i : 2 <= i <= 3 }").unwrap();
    let joined = left.add_disjoint(right);
    assert_eq!(joined.n_pieces(), 2);
    assert_eq!(joined.eval(&point(&ctx, "{ [3] }")).to_i64(), Some(13));

    let left: PwQPolynomial = ctx.parse("{ [i] -> i * i : 0 <= i <= 5 }").unwrap();
    let right: PwQPolynomial = ctx.parse("{ [i] -> 2 * i : 2 <= i <= 7 }").unwrap();
    let difference = left - right;
    assert_eq!(difference.eval(&point(&ctx, "{ [1] }")).to_i64(), Some(1));
    assert_eq!(difference.eval(&point(&ctx, "{ [3] }")).to_i64(), Some(3));
    assert_eq!(difference.eval(&point(&ctx, "{ [6] }")).to_i64(), Some(-12));
}

#[test]
fn folds_and_unions_preserve_choice_and_tuple_domains() {
    let ctx = Context::new();
    let low: QPolynomial = ctx.parse("{ [i] -> i }").unwrap();
    let high: QPolynomial = ctx.parse("{ [i] -> 5 }").unwrap();
    let fold =
        QPolynomialFold::new(FoldType::Min, low).fold(QPolynomialFold::new(FoldType::Min, high));
    assert_eq!(fold.values().len(), 2);
    assert_eq!(fold.eval(&point(&ctx, "{ [3] }")).to_i64(), Some(3));
    assert_eq!(fold.eval(&point(&ctx, "{ [8] }")).to_i64(), Some(5));

    let union: UnionPwQPolynomial = ctx
        .parse("{ A[i] -> i : 0 <= i <= 2; B[j] -> 2 * j : 0 <= j <= 2 }")
        .unwrap();
    assert_eq!(union.n_pw_qpolynomials(), 2);
    assert_eq!(union.domain().sets().len(), 2);
    assert_eq!(union.eval(&point(&ctx, "{ A[2] }")).to_i64(), Some(2));
    assert_eq!(union.eval(&point(&ctx, "{ B[2] }")).to_i64(), Some(4));

    let union_fold = UnionPwQPolynomialFold::from_union_pw_qpolynomial(FoldType::Max, union);
    assert_eq!(union_fold.n_pw_qpolynomial_folds(), 2);
    assert_eq!(union_fold.eval(&point(&ctx, "{ B[2] }")).to_i64(), Some(4));

    let bounded: PwQPolynomial = ctx.parse("{ [i] -> i : 0 <= i <= 2 }").unwrap();
    let constant: PwQPolynomial = ctx.parse("{ [i] -> 1 : 0 <= i <= 2 }").unwrap();
    let sum = PwQPolynomialFold::from_pw_qpolynomial(FoldType::Max, bounded).add(
        PwQPolynomialFold::from_pw_qpolynomial(FoldType::Max, constant),
    );
    assert_eq!(sum.eval(&point(&ctx, "{ [2] }")).to_i64(), Some(3));

    let nan = QPolynomial::nan_on_domain(ctx.parse::<Set>("{ [i] }").unwrap().space());
    assert!(nan.is_nan());
    assert!(nan.eval(&point(&ctx, "{ [0] }")).is_nan());
    assert!(Val::nan(&ctx).is_nan());

    let infinity = QPolynomial::infinity_on_domain(ctx.parse::<Set>("{ [i] }").unwrap().space());
    let neg_infinity =
        QPolynomial::neg_infinity_on_domain(ctx.parse::<Set>("{ [i] }").unwrap().space());
    assert!(infinity.is_infinity());
    assert!(infinity.eval(&point(&ctx, "{ [0] }")).is_pos_infinity());
    assert_eq!(infinity.signum(), Some(1));
    assert!(neg_infinity.is_neg_infinity());
    assert!(neg_infinity.eval(&point(&ctx, "{ [0] }")).is_neg_infinity());
    assert_eq!(neg_infinity.signum(), Some(-1));
}

#[test]
fn quasipolynomial_gist_bounds_and_special_extrema_match_isl_contracts() {
    let ctx = Context::new();
    let polynomial: PwQPolynomial = ctx.parse("[n] -> { [i] -> n + i : 0 <= i <= 2 }").unwrap();
    let context: Set = ctx.parse("[n] -> { [] : n = 2 }").unwrap();
    let simplified = polynomial.clone().gist_params(context);
    let expected: PwQPolynomial = ctx.parse("[n] -> { [i] -> 2 + i : 0 <= i <= 2 }").unwrap();
    assert!(simplified.plain_is_equal(&expected));

    let minimum = polynomial.bound(FoldType::Min);
    let maximum = polynomial.bound(FoldType::Max);
    let parameters = point(&ctx, "[n] -> { [] : n = 5 }");
    assert_eq!(minimum.eval(&parameters).to_i64(), Some(5));
    assert_eq!(maximum.eval(&parameters).to_i64(), Some(7));

    let local_division: PwQPolynomial = ctx
        .parse("[n] -> { [i] -> [(n + i) / 2] : 0 <= i <= 2 }")
        .unwrap();
    let five: Val = ctx.parse("5").unwrap();
    assert_eq!(
        local_division.min_at_params(&[five.clone()]).to_i64(),
        Some(2)
    );
    assert_eq!(local_division.max_at_params(&[five]).to_i64(), Some(3));
    let local_context: Set = ctx.parse("[n] -> { [] : n = 5 }").unwrap();
    let local_gist = local_division.clone().gist_params(local_context);
    assert_eq!(
        local_gist
            .eval(&point(&ctx, "[n] -> { [i] : n = 5 and i = 1 }"))
            .to_i64(),
        Some(3)
    );
    assert_eq!(
        local_gist
            .eval(&point(&ctx, "[n] -> { [i] : n = 5 and i = 2 }"))
            .to_i64(),
        Some(3)
    );

    let rational: PwQPolynomial = ctx
        .parse("[n] -> { [i] -> (n + i) / 2 : 0 <= i <= 2 }")
        .unwrap();
    assert_eq!(
        rational.bound(FoldType::Min).eval(&parameters).to_string(),
        "5/2"
    );
    assert_eq!(
        rational.bound(FoldType::Max).eval(&parameters).to_string(),
        "7/2"
    );

    let half_line: PwQPolynomial = ctx.parse("[n] -> { [i] -> i : i >= n }").unwrap();
    let negative_parameters = point(&ctx, "[n] -> { [] : n = -3 }");
    assert_eq!(
        half_line
            .bound(FoldType::Min)
            .eval(&negative_parameters)
            .to_i64(),
        Some(-3)
    );
    assert!(
        half_line
            .bound(FoldType::Max)
            .eval(&negative_parameters)
            .is_infinite()
    );

    let bounded: PwQPolynomial = ctx.parse("{ [i] -> i * i : -2 <= i <= 3 }").unwrap();
    let bound = bounded.bound(FoldType::Max);
    assert_eq!(bound.dim(SetDim::Set), 0);
    assert_eq!(bound.eval(&point(&ctx, "{ [] }")).to_i64(), Some(9));

    let affine: PwQPolynomial = ctx.parse("{ [i] -> 3 * i + 1 : -4 <= i <= 4 }").unwrap();
    assert_eq!(affine.bound(FoldType::Min).to_string(), "{ min(-11) }");

    let empty: PwQPolynomial = ctx.parse("{ [i] -> i : false }").unwrap();
    assert!(empty.min().is_zero());
    assert!(empty.max().is_zero());

    let finite: PwQPolynomial = ctx.parse("{ [i] -> i : i = 1 }").unwrap();
    let nan: PwQPolynomial = ctx.parse("{ [i] -> NaN : i = 0 }").unwrap();
    assert!(nan.add_disjoint(finite).max().is_nan());

    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = polynomial.scale_down(0);
        }))
        .is_err()
    );
}

#[test]
fn quasipolynomial_gist_substitutes_lifted_equalities_and_reduces_divisions() {
    let ctx = Context::new();
    let polynomial: PwQPolynomial = ctx
        .parse("[n, m] -> { [i] -> n * n + floor((i + 1) / 2) }")
        .unwrap();
    let context: Set = ctx
        .parse("[n, m] -> { [i] : i = m + 1 and n = 2 * m }")
        .unwrap();
    let simplified = polynomial.gist(&context);

    assert_eq!(
        simplified
            .eval(&point(
                &ctx,
                "[n, m] -> { [i] : n = 6 and m = 3 and i = 4 }",
            ))
            .to_i64(),
        Some(38)
    );
    assert_eq!(
        simplified
            .eval(&point(
                &ctx,
                "[n, m] -> { [i] : n = 1 and m = 0 and i = 0 }",
            ))
            .to_string(),
        "5/2"
    );
}
