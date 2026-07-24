use isl::{
    Anonymous, Context, Dyn, Exact, Fixed, MapSpace, Pair, Role, SetSpace, Space, SpaceTuple,
    TupleSchema,
};
use std::mem::size_of;

struct Statement;
struct Array;

struct StatementSchema;
impl TupleSchema for StatementSchema {
    type Role = Statement;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_dim(tuple) == Some(2) && space.tuple_name(tuple) == Some("S")
    }
}

struct ArraySchema;
impl TupleSchema for ArraySchema {
    type Role = Array;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_dim(tuple) == Some(1) && space.tuple_name(tuple) == Some("A")
    }
}

const _: [(); 0] = [(); size_of::<Dyn>()];
const _: [(); 0] = [(); size_of::<Role<Statement>>()];
const _: [(); 0] = [(); size_of::<Fixed<Statement, 2>>()];
const _: [(); 0] = [(); size_of::<Exact<StatementSchema>>()];
const _: [(); 0] = [(); size_of::<Pair<Role<Statement>, Role<Array>>>()];
const _: [(); 0] = [(); size_of::<Anonymous>()];

fn main() {
    let ctx = Context::new();

    let dynamic = Space::set(&ctx, 0, 2)
        .set_tuple_name(SpaceTuple::Set, "S")
        .try_into_set()
        .expect("set-shaped space");
    let exact = dynamic
        .try_exact::<StatementSchema>()
        .expect("exact statement schema");
    let role: SetSpace<Role<Statement>> = exact.widen_roles();
    let fixed: SetSpace<Fixed<Statement, 2>> = role
        .try_fix_arity::<2>()
        .expect("two-dimensional statement");
    let weakened: SetSpace<Role<Statement>> = fixed.drop_set_dims(0, 0);
    let asserted: SetSpace<Role<Statement>> = weakened.erase().assume_role();
    let _: SetSpace<Dyn> = asserted.erase();

    let dynamic = Space::map(&ctx, 0, 2, 1)
        .set_tuple_name(SpaceTuple::In, "S")
        .set_tuple_name(SpaceTuple::Out, "A")
        .try_into_map()
        .expect("map-shaped space");
    let exact = dynamic
        .try_exact::<StatementSchema, ArraySchema>()
        .expect("exact access schema");
    let roles: MapSpace<Role<Statement>, Role<Array>> = exact.widen_roles();
    let fixed: MapSpace<Fixed<Statement, 2>, Fixed<Array, 1>> = roles
        .try_fix_arities::<2, 1>()
        .expect("known access arities");
    let domain_weakened: MapSpace<Role<Statement>, Fixed<Array, 1>> =
        fixed.drop_input_dims(0, 0);
    let asserted: MapSpace<Role<Statement>, Role<Array>> =
        domain_weakened.erase().assume_roles();
    let _: MapSpace<Dyn, Dyn> = asserted.erase();

    let anonymous: SetSpace<Anonymous> =
        SetSpace::try_from_space(Space::set(&ctx, 0, 1)).expect("anonymous tuple");
    let _: SetSpace<Dyn> = anonymous.erase();

    let wrapped = Space::map(&ctx, 0, 2, 1).wrap();
    let _: SetSpace<Pair<Dyn, Dyn>> =
        SetSpace::try_from_space(wrapped).expect("wrapped pair tuple");
}
