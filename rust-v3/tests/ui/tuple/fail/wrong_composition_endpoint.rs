use isl::{Map, Role};

struct A;
struct B;
struct C;
struct D;

fn compose<'id, X, Y, Z>(_: Map<'id, X, Y>, _: Map<'id, Y, Z>) {}

fn wrong_endpoints<'id>(
    left: Map<'id, Role<A>, Role<B>>,
    right: Map<'id, Role<C>, Role<D>>,
) {
    compose(left, right);
}

fn main() {}
