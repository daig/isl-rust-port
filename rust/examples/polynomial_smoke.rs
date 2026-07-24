use isl::{Aff, Context, FoldType, PwAff, PwQPolynomial, QPolynomial, QPolynomialFold, Set};

fn main() {
    let ctx = Context::new();
    let polynomial: QPolynomial = ctx.parse("{ [i] -> i^2 + 2 * i + 1 }").unwrap();
    let point_set: Set = ctx.parse("{ [3] }").unwrap();
    let point = point_set.sample_point().unwrap();
    assert_eq!(polynomial.eval(&point).to_i64(), Some(16));

    let shifted: QPolynomial = ctx.parse("{ [i] -> i + 1 }").unwrap();
    let squared = shifted.clone() * shifted;
    assert_eq!(squared.eval(&point).to_i64(), Some(16));
    let lower: QPolynomial = ctx.parse("{ [i] -> i - 1 }").unwrap();
    let fold = QPolynomialFold::new(FoldType::Max, lower)
        .fold(QPolynomialFold::new(FoldType::Max, squared.clone()));
    assert_eq!(fold.eval(&point).to_i64(), Some(16));

    let piecewise: PwQPolynomial = ctx
        .parse("{ [i] -> i^2 : 0 <= i <= 3; [i] -> -i : -2 <= i < 0 }")
        .unwrap();
    assert_eq!(piecewise.min().to_i64(), Some(0));
    assert_eq!(piecewise.max().to_i64(), Some(9));
    assert_eq!(piecewise.eval(&point).to_i64(), Some(9));

    let interval: Set = ctx.parse("{ [i] : -3 <= i <= 5 }").unwrap();
    let objective: Aff = ctx.parse("{ [i] -> [2 * i + 1] }").unwrap();
    assert_eq!(interval.min_val(&objective).to_i64(), Some(-5));
    assert_eq!(interval.max_val(&objective).to_i64(), Some(11));
    assert_eq!(interval.dim_min_val(0).to_i64(), Some(-3));
    assert_eq!(interval.dim_max_val(0).to_i64(), Some(5));

    let absolute: PwAff = ctx
        .parse("{ [i] -> [-i] : -3 <= i < 0; [i] -> [i] : 0 <= i <= 5 }")
        .unwrap();
    assert_eq!(absolute.min_val().to_i64(), Some(0));
    assert_eq!(absolute.max_val().to_i64(), Some(5));
    let roundtrip: PwQPolynomial = ctx.parse(&piecewise.to_string()).unwrap();
    assert_eq!(roundtrip.min().to_i64(), Some(0));
}
