use isl::{Context, Val};
use std::cmp::Ordering;

fn val(ctx: &Context, source: &str) -> Val {
    ctx.parse(source).unwrap()
}

#[test]
fn negative_rational_predicates_conversions_and_truncation() {
    let ctx = Context::new();
    let negative = val(&ctx, "-7/3");

    assert!(negative.is_rat());
    assert!(!negative.is_int());
    assert_eq!(negative.signum(), Some(-1));
    assert_eq!(negative.cmp_i64(-3), Some(Ordering::Greater));
    assert_eq!(negative.cmp_i64(-2), Some(Ordering::Less));
    assert_eq!(negative.numerator_i64(), Some(-7));
    assert_eq!(negative.denominator_i64(), Some(3));
    assert!(negative.abs_eq(&val(&ctx, "7/3")));
    assert!(!negative.abs_eq(&val(&ctx, "8/3")));
    assert_eq!(negative.clone().trunc().to_string(), "-2");
    assert_eq!(negative.floor().to_string(), "-3");

    let positive = val(&ctx, "7/3");
    assert_eq!(positive.trunc().to_string(), "2");
}

#[test]
fn infinities_and_nan_keep_their_exact_special_semantics() {
    let ctx = Context::new();
    let positive = Val::infinity(&ctx);
    let negative = Val::neg_infinity(&ctx);
    let nan = Val::nan(&ctx);

    assert_eq!(positive.signum(), Some(1));
    assert_eq!(negative.signum(), Some(-1));
    assert_eq!(nan.signum(), None);
    assert_eq!(positive.cmp_i64(i64::MAX), Some(Ordering::Greater));
    assert_eq!(negative.cmp_i64(i64::MIN), Some(Ordering::Less));
    assert_eq!(nan.cmp_i64(0), None);

    assert!(positive.abs_eq(&negative));
    assert!(!nan.abs_eq(&nan));
    assert_eq!(positive.clone().trunc().to_string(), "infty");
    assert_eq!(negative.clone().trunc().to_string(), "-infty");
    assert!(nan.clone().trunc().is_nan());

    for special in [&positive, &negative, &nan] {
        assert_eq!(special.numerator_i64(), None);
        assert_eq!(special.denominator_i64(), None);
        assert_eq!(special.is_divisible_by(&Val::one(&ctx)), None);
    }
}

#[test]
fn arbitrary_precision_values_are_not_narrowed_during_operations() {
    let ctx = Context::new();
    let two_to_64 = val(&ctx, "18446744073709551616");
    let two_to_32 = val(&ctx, "4294967296");

    assert!(two_to_64.is_rat());
    assert!(two_to_64.is_int());
    assert_eq!(two_to_64.numerator_i64(), None);
    assert_eq!(two_to_64.denominator_i64(), Some(1));
    assert_eq!(two_to_64.cmp_i64(i64::MAX), Some(Ordering::Greater));
    assert_eq!(two_to_64.is_divisible_by(&two_to_32), Some(true));
    assert_eq!(
        two_to_64.is_divisible_by(&val(&ctx, "4294967297")),
        Some(false)
    );

    let tiny = val(&ctx, "1/18446744073709551616");
    assert_eq!(tiny.numerator_i64(), Some(1));
    assert_eq!(tiny.denominator_i64(), None);
    assert_eq!(tiny.clone().trunc(), Val::zero(&ctx));
    assert_eq!(tiny.is_divisible_by(&Val::one(&ctx)), None);
}

#[test]
fn integer_conversion_and_divisibility_failures_are_explicit() {
    let ctx = Context::new();
    let integer = val(&ctx, "-42");
    let six = val(&ctx, "6");
    let zero = Val::zero(&ctx);

    assert_eq!(integer.numerator_i64(), Some(-42));
    assert_eq!(integer.denominator_i64(), Some(1));
    assert_eq!(integer.is_divisible_by(&six), Some(true));
    assert_eq!(val(&ctx, "-43").is_divisible_by(&six), Some(false));
    assert_eq!(integer.is_divisible_by(&zero), Some(false));
    assert_eq!(zero.is_divisible_by(&zero), Some(true));

    let rational = val(&ctx, "3/2");
    assert_eq!(rational.to_i64(), None);
    assert_eq!(rational.is_divisible_by(&six), None);
    assert_eq!(six.is_divisible_by(&rational), None);
}
