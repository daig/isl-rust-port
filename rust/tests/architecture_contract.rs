use isl::{
    CancelToken, Context, Dyn, Exact, Fixed, Format, Map, Pair, PrintError, Printer, Role, Set,
    SetSpace, Space, SpaceTuple, TupleSchema, UnionSet, Val,
};
use static_assertions::{assert_impl_all, assert_not_impl_any};
use std::io::{self, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};

struct Statement;
struct Array;
struct S;
struct T;
struct A;

impl TupleSchema for S {
    type Role = Statement;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("S") && space.tuple_dim(tuple) == 2
    }
}

impl TupleSchema for T {
    type Role = Statement;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("T") && space.tuple_dim(tuple) == 1
    }
}

impl TupleSchema for A {
    type Role = Array;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("A") && space.tuple_dim(tuple) == 1
    }
}

fn expect<T>(_: T) {}

#[test]
fn context_is_thread_confined() {
    assert_not_impl_any!(Context: Send, Sync);
    assert_not_impl_any!(Set: Send, Sync);
    assert_not_impl_any!(Map: Send, Sync);
}

#[test]
fn exact_and_fixed_refinements_validate_runtime_spaces() {
    let ctx = Context::new();
    let exact: Set<Exact<S>> = ctx.parse("{ S[i, j] : i <= j }").unwrap();
    let role: Set<Role<Statement>> = exact.widen_roles();
    let fixed: Set<Fixed<Statement, 2>> = role.try_fix_arity::<2>().unwrap();
    assert_eq!(fixed.dim(isl::SetDim::Set), 2);

    let wrong_schema = ctx.parse::<Set<Exact<S>>>("{ T[i] }");
    assert!(wrong_schema.is_err());

    let dynamic: Set<Dyn> = ctx.parse("{ T[i] }").unwrap();
    let mismatch = dynamic.try_exact::<S>().unwrap_err();
    assert_eq!(mismatch.actual_name.as_deref(), Some("T"));
    assert_eq!(mismatch.actual_arity, 1);
    assert_eq!(mismatch.value.dim(isl::SetDim::Set), 1);

    let wrong_arity = ctx
        .parse::<Set>("{ S[i, j] }")
        .unwrap()
        .assume_role::<Statement>()
        .try_fix_arity::<1>();
    assert!(wrong_arity.is_err());
}

#[test]
fn tuple_equations_preserve_rearrange_and_combine_types() {
    let ctx = Context::new();
    let map: Map<Exact<S>, Exact<A>> = ctx.parse("{ S[i, j] -> A[x] : x = i + j }").unwrap();

    expect::<Set<Exact<S>>>(map.clone().domain());
    expect::<Set<Exact<A>>>(map.clone().range());
    expect::<Map<Exact<A>, Exact<S>>>(map.clone().reverse());

    let next: Map<Exact<A>, Exact<T>> = ctx.parse("{ A[x] -> T[y] : y = x }").unwrap();
    expect::<Map<Exact<S>, Exact<T>>>(map.clone().apply_range(next));

    let product = map.clone().product(map.clone());
    expect::<Map<Pair<Exact<S>, Exact<S>>, Pair<Exact<A>, Exact<A>>>>(product);

    let wrapped: Set<Pair<Exact<S>, Exact<A>>> = map.clone().wrap();
    assert!(wrapped.space().tuple_pair(SpaceTuple::Set).is_some());
    let unwrapped: Map<Exact<S>, Exact<A>> = wrapped.unwrap();
    assert!(unwrapped.is_equal(&map));
}

#[test]
fn typed_empty_values_require_an_explicit_space_witness() {
    let ctx = Context::new();
    let space: SetSpace<Fixed<Statement, 2>> = SetSpace::new(&ctx, 0, 2)
        .assume_role::<Statement>()
        .try_fix_arity::<2>()
        .unwrap();
    let empty = Set::empty(space);
    assert!(empty.is_empty());
}

#[test]
fn operation_quota_cancels() {
    let ctx = Context::new();
    let cancelled = ctx.with_max_operations(0, |_| Val::one(&ctx).add(Val::one(&ctx)));
    assert!(cancelled.is_err());
}

#[test]
fn cow_clone_isolation() {
    let ctx = Context::new();
    let original: Set = ctx.parse("{ S[i] : 0 <= i <= 2 }").unwrap();
    let expanded = original
        .clone()
        .union(ctx.parse("{ S[i] : i = 3 }").unwrap());
    assert!(!original.is_equal(&expanded));
    assert!(original.is_equal(&ctx.parse("{ S[i] : 0 <= i <= 2 }").unwrap()));
}

#[test]
fn cancel_token_cross_thread() {
    assert_impl_all!(CancelToken: Send, Sync);
    let ctx = Context::new();
    let token = ctx.cancel_token();
    let worker_token = token.clone();
    std::thread::spawn(move || worker_token.cancel())
        .join()
        .unwrap();
    let result = ctx.with_cancellation(&token, |scope| scope.check());
    assert!(result.is_err());
}

#[test]
fn parse_error_is_result() {
    let ctx = Context::new();
    let parsed: Result<Set, _> = ctx.parse("{ S[i] : i < }");
    assert!(parsed.is_err());
}

#[test]
fn space_mismatch_panics() {
    let ctx = Context::new();
    let left: Set = ctx.parse("{ S[i] }").unwrap();
    let right: Set = ctx.parse("{ S[i, j] }").unwrap();
    assert!(catch_unwind(AssertUnwindSafe(|| left.union(right))).is_err());
}

#[test]
fn fallible_callback_error_roundtrips() {
    let ctx = Context::new();
    let finite: Set = ctx.parse("{ S[i] : 0 <= i <= 3 }").unwrap();
    let result = ctx
        .with_max_operations(100, |scope| {
            finite.try_for_each_point(scope, |_| Err::<(), _>("stop"))
        })
        .unwrap();
    assert_eq!(result, Err("stop"));
}

#[test]
fn borrowed_callback_needs_no_static() {
    let ctx = Context::new();
    let finite: Set = ctx.parse("{ S[i] : 0 <= i <= 2 }").unwrap();
    let mut coordinates = Vec::new();
    ctx.with_max_operations(100, |scope| {
        finite
            .try_for_each_point(scope, |point| {
                coordinates.push(point.coordinate(0).to_i64().unwrap());
                Ok::<_, ()>(())
            })
            .unwrap();
    })
    .unwrap();
    assert_eq!(coordinates, [0, 1, 2]);
}

#[test]
fn iterator_early_exit() {
    let ctx = Context::new();
    let finite: Set = ctx.parse("{ S[i] : 0 <= i <= 100 }").unwrap();
    let count = ctx
        .with_max_operations(10, |scope| finite.points(scope).take(2).count())
        .unwrap();
    assert_eq!(count, 2);
}

#[test]
fn space_equality_matches_reference() {
    let ctx = Context::new();
    let left = Space::set(&ctx, 2, 3);
    let same = Space::set(&ctx, 2, 3);
    let different = Space::set(&ctx, 2, 4);
    assert_eq!(left, same);
    assert_ne!(left, different);
}

#[test]
fn typed_tuple_mismatch_compile_fail() {
    trybuild::TestCases::new().compile_fail("tests/ui/typed_tuple_mismatch.rs");
}

#[test]
fn typed_widening_is_explicit() {
    let ctx = Context::new();
    let exact: Set<Exact<S>> = ctx.parse("{ S[i, j] }").unwrap();
    let widened: Set<Role<Statement>> = exact.widen_roles();
    assert_eq!(widened.dim(isl::SetDim::Set), 2);
}

#[test]
fn dimension_selectors_preserve_other_tuple() {
    let ctx = Context::new();
    let map: Map<Exact<S>, Exact<A>> = ctx.parse("{ S[i, j] -> A[x] : x = i }").unwrap();
    let projected: Map<Role<Statement>, Exact<A>> = map.project_out_domain(1..2);
    assert_eq!(projected.dim(isl::MapDim::In), 1);
    assert_eq!(projected.dim(isl::MapDim::Out), 1);
}

struct FailingWriter;

impl Write for FailingWriter {
    fn write(&mut self, _buffer: &[u8]) -> io::Result<usize> {
        Err(io::Error::other("intentional write failure"))
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[test]
fn printer_io_error_roundtrips() {
    let ctx = Context::new();
    let set: Set = ctx.parse("{ S[i] }").unwrap();
    let result = Printer::to_writer(&ctx, FailingWriter)
        .format(Format::Isl)
        .print(&set);
    assert!(matches!(result, Err(PrintError::Write(_))));
}

#[test]
fn integer_backend_is_private() {
    trybuild::TestCases::new().compile_fail("tests/ui/private_integer_backend.rs");
}

#[test]
fn rug_large_coefficients() {
    let ctx = Context::new();
    let value: Val = ctx
        .parse("1234567890123456789012345678901234567890")
        .unwrap();
    let sum = value.add(Val::one(&ctx));
    assert_eq!(sum.to_string(), "1234567890123456789012345678901234567891");
}

#[test]
fn heterogeneous_union_arities() {
    let ctx = Context::new();
    let union: UnionSet = ctx
        .parse("{ A[i] : 0 <= i <= 2; B[i, j] : i = j; C[] }")
        .unwrap();
    let arities = union
        .iter()
        .map(|set| set.dim(isl::SetDim::Set))
        .collect::<Vec<_>>();
    assert_eq!(arities, [1, 2, 0]);
}

#[test]
fn reference_parse_corpus() {
    let ctx = Context::new();
    let sets = [
        "[n] -> { S[i, j] : 0 <= i < n and j = 2i + 1 }",
        "{ S[i] : i % 3 = 0 }",
        "{ S[i, j] : j = floor((3i + 1)/4) }",
        "{ [i, j] : exists k : i = 2k and j >= i }",
    ];
    for source in sets {
        let value: Set = ctx.parse(source).unwrap();
        let _: Set = ctx.parse(&value.to_string()).unwrap();
    }
    let maps = [
        "{ A[i] -> B[j] : j = i + 1 }",
        "[n] -> { A[i, j] -> B[k] : 0 <= i < n and k = i + j }",
        "{ [i] -> [j] : j >= i and j <= i + 4 }",
    ];
    for source in maps {
        let value: Map = ctx.parse(source).unwrap();
        let _: Map = ctx.parse(&value.to_string()).unwrap();
    }
}

#[test]
fn ported_reference_regressions() {
    let ctx = Context::new();
    let relation: Map = ctx
        .parse("{ A[i] -> A[j] : 0 <= i <= 4 and j = i + 1 }")
        .unwrap();
    let (closure, exact) = relation.transitive_closure();
    let expected: Map = ctx.parse("{ A[i] -> A[j] : 0 <= i < j <= 5 }").unwrap();
    assert!(exact);
    assert!(closure.is_equal(&expected));
}
