use isl::{Aff, Context, LimitError, LimitResult, LocalSpace, MultiAff, SetDim};
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn linear_arithmetic_records_work_without_interruption() {
    let ctx = Context::new();
    let space = ctx.set_space(1, 1);
    let local = LocalSpace::from(space.clone());
    let i = Aff::var_on_domain(local.clone(), SetDim::Set, 0);
    let n = Aff::var_on_domain(local, SetDim::Param, 0);
    let point = isl::Point::new(space.clone(), 1, ctx.int_vec([5, 3]));
    ctx.abort();
    let before = ctx.operations();
    let value: Aff = 2 * &i + &n - 1;
    assert_eq!(value.eval(&point), ctx.val(10));
    let difference: Aff = 1 - &i;
    assert_eq!(difference.eval(&point), ctx.val(-2));
    let identity = MultiAff::identity_on_domain(space.clone());
    assert!(((&identity + &identity) / 2).plain_is_equal(&identity));
    assert_eq!((value % 4).eval(&point), ctx.val(2));
    assert!(ctx.operations() > before);
    assert_eq!(i.clone().zero_basic_set().unwrap_err(), LimitError::Aborted);
    assert!(catch_unwind(AssertUnwindSafe(|| &i / 0)).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| &i % -2)).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| i.div(0))).is_err());
    let pw = isl::PwAff::from_aff(i.clone());
    assert_eq!(pw.neg().unwrap_err(), LimitError::Aborted);
    let left = isl::Set::universe(space.clone());
    let right = isl::Set::universe(ctx.set_space(1, 2));
    assert!(catch_unwind(AssertUnwindSafe(|| left.intersect(right))).is_err());
    let other = Aff::zero_on_domain(LocalSpace::from(ctx.set_space(1, 2)));
    assert!(catch_unwind(AssertUnwindSafe(|| &i + other)).is_err());
}

#[test]
fn scoped_limits_preserve_copyable_errors() {
    fn copy<T: Copy>(v: T) -> (T, T) {
        (v, v)
    }
    assert!(!std::mem::needs_drop::<LimitError>());
    let ctx = Context::new();
    let result: LimitResult<()> = ctx.with_max_operations(1, |ctx| {
        ctx.check()?;
        ctx.check()
    });
    let (a, b) = copy(result.unwrap_err());
    assert_eq!(a, LimitError::QuotaExceeded { max_operations: 1 });
    assert_eq!(b, a);
    let parsed: Result<(), isl::ParseError> = ctx.with_max_operations(1, |ctx| {
        ctx.check()?;
        ctx.check()?;
        Ok(())
    });
    assert_eq!(parsed, Err(isl::ParseError::Limit(a)));
    let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
    let inverse = ctx.with_max_operations(1, |_| matrix.right_inverse());
    assert_eq!(inverse.unwrap_err(), isl::MatrixError::Limit(a));
}

#[cfg(feature = "stream")]
#[test]
fn substitution_pulls_back_local_divisions_on_the_common_domain() -> LimitResult<()> {
    let ctx = Context::new();
    let outer = ctx
        .read_pw_multi_aff("{ [i] -> [(i), (floor((i+1)/3))] : -5 <= i <= 9 }")
        .unwrap();
    let sub = ctx
        .read_pw_aff("{ [i] -> [(floor(i/2))] : -9 <= i <= 6 }")
        .unwrap();
    let actual = outer.substitute(0, &sub)?;
    let expected = ctx
        .read_pw_multi_aff("{ [i] -> [(floor(i/2)), (floor((i+2)/6))] : -5 <= i <= 6 }")
        .unwrap();
    assert!(actual.is_equal(expected)?);
    Ok(())
}

#[cfg(feature = "stream")]
#[test]
fn partial_results_are_distinct_from_contract_violations() -> LimitResult<()> {
    let ctx = Context::new();
    let relation = ctx.read_map("{ [i] -> [j] : j >= i }").unwrap();
    assert!(MultiAff::from_basic_map(relation.basic_maps().next().unwrap())?.is_none());
    assert!(isl::PwMultiAff::from_map(&relation)?.is_none());
    assert_eq!(relation.lexmax().unwrap_err(), isl::LexOptError::Unbounded);
    let set = ctx.read_set("{ [i] : i>=0 }").unwrap();
    assert!(matches!(set.points(), Err(isl::ScanError::Unbounded)));
    assert!(
        ctx.read_set("{ [i] : false }")
            .unwrap()
            .sample_point()?
            .is_none()
    );
    assert!(catch_unwind(AssertUnwindSafe(|| set.count_upto(-1))).is_err());
    assert!(matches!(
        ctx.read_union_pw_multi_aff("{ A[i] -> X[i]; A[i] -> Y[i] }"),
        Err(isl::ParseError::Syntax { .. })
    ));
    for text in [
        "{ [i] -> [(i/0)] }",
        "{ [i] -> [(i mod -2)] }",
        "{ [i] -> [(floord(i,0))] }",
    ] {
        assert!(
            matches!(ctx.read_pw_aff(text), Err(isl::ParseError::Syntax { .. })),
            "{text}"
        );
    }
    Ok(())
}
