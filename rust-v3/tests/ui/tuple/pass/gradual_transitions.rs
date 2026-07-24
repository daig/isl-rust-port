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

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool {
        space.tuple_dim(tuple) == Some(2) && space.tuple_name(tuple) == Some("S")
    }
}

struct ArraySchema;
impl TupleSchema for ArraySchema {
    type Role = Array;

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool {
        space.tuple_dim(tuple) == Some(1) && space.tuple_name(tuple) == Some("A")
    }
}

const _: [(); 0] = [(); size_of::<Dyn>()];
const _: [(); 0] = [(); size_of::<Role<Statement>>()];
const _: [(); 0] = [(); size_of::<Fixed<Statement, 2>>()];
const _: [(); 0] = [(); size_of::<Exact<StatementSchema>>()];
const _: [(); 0] = [(); size_of::<Pair<Role<Statement>, Role<Array>>>()];
const _: [(); 0] = [(); size_of::<Anonymous>()];

fn check<'id>(ctx: &Context<'id>) { let dynamic = ctx.set_space(0, 2)
    .set_tuple_name(SpaceTuple::Set, "S")
    .try_into_set()
    .expect("set-shaped space");
let exact = dynamic
    .try_exact::<StatementSchema>()
    .expect("exact statement schema");
let role: SetSpace<'id, Role<Statement>> = exact.widen_roles();
let fixed: SetSpace<'id, Fixed<Statement, 2>> = role
    .try_fix_arity::<2>()
    .expect("two-dimensional statement");
let weakened: SetSpace<'id, Role<Statement>> = fixed.drop_set_dims(0, 0);
let asserted: SetSpace<'id, Role<Statement>> = weakened.erase().assume_role();
let _: SetSpace<'id, Dyn> = asserted.erase();

let dynamic = ctx.map_space(0, 2, 1)
    .set_tuple_name(SpaceTuple::In, "S")
    .set_tuple_name(SpaceTuple::Out, "A")
    .try_into_map()
    .expect("map-shaped space");
let exact = dynamic
    .try_exact::<StatementSchema, ArraySchema>()
    .expect("exact access schema");
let roles: MapSpace<'id, Role<Statement>, Role<Array>> = exact.widen_roles();
let fixed: MapSpace<'id, Fixed<Statement, 2>, Fixed<Array, 1>> = roles
    .try_fix_arities::<2, 1>()
    .expect("known access arities");
let domain_weakened: MapSpace<'id, Role<Statement>, Fixed<Array, 1>> =
    fixed.drop_input_dims(0, 0);
let asserted: MapSpace<'id, Role<Statement>, Role<Array>> =
    domain_weakened.erase().assume_roles();
let _: MapSpace<'id, Dyn, Dyn> = asserted.erase();

let anonymous: SetSpace<'id, Anonymous> =
    SetSpace::try_from_space(ctx.set_space(0, 1)).expect("anonymous tuple");
let _: SetSpace<'id, Dyn> = anonymous.erase();

let wrapped = ctx.map_space(0, 2, 1).wrap();
let _: SetSpace<'id, Pair<Dyn, Dyn>> =
    SetSpace::try_from_space(wrapped).expect("wrapped pair tuple"); }

fn main() {
    Context::with(|ctx| check(&ctx));
}
