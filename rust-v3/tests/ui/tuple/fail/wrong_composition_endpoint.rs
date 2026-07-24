use isl::{Map, Role};

struct A;
struct B;
struct C;
struct D;

fn compose<X, Y, Z>(_: Map<X, Y>, _: Map<Y, Z>) {}

fn wrong_endpoints(left: Map<Role<A>, Role<B>>, right: Map<Role<C>, Role<D>>) {
    compose(left, right);
}

fn main() {}
