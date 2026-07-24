use isl::{Context, Exact, Map, Space, SpaceTuple, TupleSchema};

struct S;
struct T;
struct A;

impl TupleSchema for S {
    type Role = ();
    fn matches(_: &Space, _: SpaceTuple) -> bool { true }
}
impl TupleSchema for T {
    type Role = ();
    fn matches(_: &Space, _: SpaceTuple) -> bool { true }
}
impl TupleSchema for A {
    type Role = ();
    fn matches(_: &Space, _: SpaceTuple) -> bool { true }
}

fn main() {
    let ctx = Context::new();
    let first: Map<Exact<S>, Exact<A>> = ctx.parse("{ S[i] -> A[j] }").unwrap();
    let wrong_next: Map<Exact<T>, Exact<A>> = ctx.parse("{ T[i] -> A[j] }").unwrap();
    let _ = first.apply_range(wrong_next);
}
