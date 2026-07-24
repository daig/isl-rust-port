use isl::{Context, Fixed, Map, MapSpace, Pair, Role, Set};
use std::marker::PhantomData;

struct Statement;
struct Array;
struct Time;
struct Value;

type Statement2 = Fixed<Statement, 2>;
type Array1 = Fixed<Array, 1>;
type Time1 = Fixed<Time, 1>;
type Value1 = Fixed<Value, 1>;

fn preserve<'id, D, R>(
    value: PhantomData<Map<'id, D, R>>,
) -> PhantomData<Map<'id, D, R>> {
    value
}

fn reverse<'id, D, R>(_: PhantomData<Map<'id, D, R>>) -> PhantomData<Map<'id, R, D>> {
    PhantomData
}

fn compose<'id, A, B, C>(
    _: PhantomData<(Map<'id, A, B>, Map<'id, B, C>)>,
) -> PhantomData<Map<'id, A, C>> {
    PhantomData
}

fn product<'id, A, B, C, D>(
    _: PhantomData<(Map<'id, A, B>, Map<'id, C, D>)>,
) -> PhantomData<Map<'id, Pair<A, C>, Pair<B, D>>> {
    PhantomData
}

fn wrap<'id, A, B>(
    _: PhantomData<Map<'id, A, B>>,
) -> PhantomData<Set<'id, Pair<A, B>>> {
    PhantomData
}

fn unwrap<'id, A, B>(
    _: PhantomData<Set<'id, Pair<A, B>>>,
) -> PhantomData<Map<'id, A, B>> {
    PhantomData
}

fn side_specific_weakening<'id>(
    access: MapSpace<'id, Statement2, Array1>,
) -> MapSpace<'id, Role<Statement>, Array1> {
    access.drop_input_dims(0, 0)
}

fn check<'id>(_: &isl::Context<'id>) {
    let access = PhantomData::<Map<'id, Statement2, Array1>>;
    let schedule = PhantomData::<Map<'id, Statement2, Time1>>;
    let values = PhantomData::<Map<'id, Time1, Value1>>;

    let _: PhantomData<Map<'id, Statement2, Array1>> = preserve(access);
    let _: PhantomData<Map<'id, Array1, Statement2>> = reverse(access);
    let _: PhantomData<Map<'id, Statement2, Value1>> = compose(PhantomData::<(
        Map<'id, Statement2, Time1>,
        Map<'id, Time1, Value1>,
    )>);
    let _: PhantomData<Map<'id, Pair<Statement2, Statement2>, Pair<Array1, Time1>>> =
        product(PhantomData::<(
            Map<'id, Statement2, Array1>,
            Map<'id, Statement2, Time1>,
        )>);
    let wrapped: PhantomData<Set<'id, Pair<Statement2, Array1>>> = wrap(access);
    let _: PhantomData<Map<'id, Statement2, Array1>> = unwrap(wrapped);

    let _ = schedule;
    let _ = values;
    let _ = side_specific_weakening;
}

fn main() {
    Context::with(|ctx| check(&ctx));
}
