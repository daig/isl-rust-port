use isl::{Fixed, Map, MapSpace, Pair, Role, Set};
use std::marker::PhantomData;

struct Statement;
struct Array;
struct Time;
struct Value;

type Statement2 = Fixed<Statement, 2>;
type Array1 = Fixed<Array, 1>;
type Time1 = Fixed<Time, 1>;
type Value1 = Fixed<Value, 1>;

fn preserve<D, R>(value: PhantomData<Map<D, R>>) -> PhantomData<Map<D, R>> {
    value
}

fn reverse<D, R>(_: PhantomData<Map<D, R>>) -> PhantomData<Map<R, D>> {
    PhantomData
}

fn compose<A, B, C>(
    _: PhantomData<(Map<A, B>, Map<B, C>)>,
) -> PhantomData<Map<A, C>> {
    PhantomData
}

fn product<A, B, C, D>(
    _: PhantomData<(Map<A, B>, Map<C, D>)>,
) -> PhantomData<Map<Pair<A, C>, Pair<B, D>>> {
    PhantomData
}

fn wrap<A, B>(_: PhantomData<Map<A, B>>) -> PhantomData<Set<Pair<A, B>>> {
    PhantomData
}

fn unwrap<A, B>(_: PhantomData<Set<Pair<A, B>>>) -> PhantomData<Map<A, B>> {
    PhantomData
}

fn side_specific_weakening(
    access: MapSpace<Statement2, Array1>,
) -> MapSpace<Role<Statement>, Array1> {
    access.drop_input_dims(0, 0)
}

fn main() {
    let access = PhantomData::<Map<Statement2, Array1>>;
    let schedule = PhantomData::<Map<Statement2, Time1>>;
    let values = PhantomData::<Map<Time1, Value1>>;

    let _: PhantomData<Map<Statement2, Array1>> = preserve(access);
    let _: PhantomData<Map<Array1, Statement2>> = reverse(access);
    let _: PhantomData<Map<Statement2, Value1>> = compose(PhantomData::<(
        Map<Statement2, Time1>,
        Map<Time1, Value1>,
    )>);
    let _: PhantomData<Map<Pair<Statement2, Statement2>, Pair<Array1, Time1>>> =
        product(PhantomData::<(
            Map<Statement2, Array1>,
            Map<Statement2, Time1>,
        )>);
    let wrapped: PhantomData<Set<Pair<Statement2, Array1>>> = wrap(access);
    let _: PhantomData<Map<Statement2, Array1>> = unwrap(wrapped);

    let _ = schedule;
    let _ = values;
    let _ = side_specific_weakening;
}
