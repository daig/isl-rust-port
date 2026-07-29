use isl::{
    Context, Dyn, Exact, Fixed, Map, Pair, Role, Set, SetSpace, Space, SpaceTuple, TupleSchema,
};

struct Statement;
struct Array;
struct S;
struct A;

impl TupleSchema for S {
    type Role = Statement;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("S") && space.tuple_dim(tuple) == 2
    }
}

impl TupleSchema for A {
    type Role = Array;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("A") && space.tuple_dim(tuple) == 1
    }
}

fn main() {
    let ctx = Context::new();

    let dynamic: Set = ctx.parse("{ S[i, j] : 0 <= i < j }").unwrap();
    let exact: Set<Exact<S>> = dynamic.try_exact::<S>().unwrap();
    let parsed_exact: Set<Exact<S>> = ctx.parse("{ S[i, j] }").unwrap();
    assert_eq!(parsed_exact.dim(isl::SetDim::Set), 2);
    assert!(ctx.parse::<Set<Exact<S>>>("{ A[i] }").is_err());

    let role: Set<Role<Statement>> = exact.widen_roles();
    let fixed: Set<Fixed<Statement, 2>> = role.try_fix_arity::<2>().unwrap();
    assert_eq!(fixed.dim(isl::SetDim::Set), 2);

    let wrong: Set = ctx.parse("{ A[i] }").unwrap();
    let mismatch = wrong.try_exact::<S>().unwrap_err();
    assert_eq!(mismatch.actual_name.as_deref(), Some("A"));
    assert_eq!(mismatch.actual_arity, 1);
    assert_eq!(mismatch.value.dim(isl::SetDim::Set), 1);

    let dynamic_map: Map = ctx.parse("{ S[i, j] -> A[x] : x = i + j }").unwrap();
    let exact_map: Map<Exact<S>, Exact<A>> = dynamic_map.try_exact::<S, A>().unwrap();
    let role_map: Map<Role<Statement>, Role<Array>> = exact_map.widen_roles();
    let fixed_map: Map<Fixed<Statement, 2>, Fixed<Array, 1>> =
        role_map.try_fix_arities::<2, 1>().unwrap();
    let reversed: Map<Fixed<Array, 1>, Fixed<Statement, 2>> = fixed_map.reverse();
    let wrapped: Set<Pair<Fixed<Array, 1>, Fixed<Statement, 2>>> = reversed.wrap();
    assert!(wrapped.space().tuple_pair(SpaceTuple::Set).is_some());
    let _: Map<Fixed<Array, 1>, Fixed<Statement, 2>> = wrapped.unwrap();

    let typed_space: SetSpace<Fixed<Statement, 2>> = SetSpace::new(&ctx, 0, 2)
        .assume_role::<Statement>()
        .try_fix_arity::<2>()
        .unwrap();
    let empty = Set::empty(typed_space);
    assert!(empty.is_empty());

    let _: Set<Dyn> = fixed.erase();
}
