use isl::{Context, Dyn, Fixed, Map, MapSpace, Pair, Role, Set, SetSpace};

struct Statement;
struct Array;

fn preserve<'id>(map: Map<'id, Fixed<Statement, 2>, Fixed<Array, 1>>) -> Map<'id, Dyn, Dyn> {
    map.erase()
}

fn main() {
    Context::with(|ctx| {
        let map_space = MapSpace::<Dyn, Dyn>::try_from_space(ctx.map_space(0, 2, 1)).unwrap();
        let typed = Map::universe(
            map_space
                .assume_roles::<Statement, Array>()
                .try_fix_arities::<2, 1>()
                .unwrap(),
        );
        let _: Map<'_, Dyn, Dyn> = preserve(typed);
        let wrapped: SetSpace<'_, Pair<Dyn, Dyn>> =
            SetSpace::try_from_space(ctx.map_space(0, 2, 1).wrap()).unwrap();
        let _ = wrapped;

        let set = SetSpace::<Dyn>::try_from_space(ctx.set_space(0, 2)).unwrap();
        let role: SetSpace<'_, Role<Statement>> = set.assume_role();
        let fixed: SetSpace<'_, Fixed<Statement, 2>> = role.try_fix_arity::<2>().unwrap();
        let _: SetSpace<'_, Dyn> = fixed.erase();
    });
}
