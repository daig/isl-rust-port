use isl::{
    Aff, AstBuild, AstExpr, AstNode, BasicSet, Context, Dyn, LocalSpace, PwAff, Schedule, Set,
    SetSpace, UnionAccessInfo, UnionMap, UnionSet,
};

fn main() {
    Context::with(|ctx| {
        let value = ctx.val_fraction(3, 2);
        let id = ctx.id("i");
        let vector = ctx.int_vec([1, 2, 3]);
        let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
        let runtime_space = ctx.set_space(0, 1).set_dim_id(isl::SpaceDim::Set, 0, id);
        let set_space = SetSpace::<Dyn>::try_from_space(runtime_space.clone()).unwrap();
        let local = LocalSpace::from_space(runtime_space);
        let basic = BasicSet::from_local_space(local.clone());
        let set = Set::from_basic_set(basic);
        let union = UnionSet::empty(ctx.params_space(0)).add_set(set.clone());
        let affine = Aff::<Dyn>::zero_on_domain(local);
        let piecewise = PwAff::from_aff(affine);
        let schedule = Schedule::from_domain(union);
        let expression = AstExpr::integer(value);
        let user = AstNode::user(expression);
        let block = ctx.ast_block(vec![user]);
        let build = AstBuild::from_context(set);
        let print_options = ctx.ast_print_options();
        let access: UnionAccessInfo<'_, Dyn, Dyn> =
            UnionAccessInfo::from_sink(UnionMap::<Dyn, Dyn>::empty(ctx.params_space(0)));

        let _ = (
            vector,
            matrix,
            set_space,
            piecewise,
            schedule,
            block,
            build,
            print_options,
            access,
        );
    });
}
