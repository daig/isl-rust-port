use isl::{AstExpr, AstExprView, AstNode, Context, Schedule, Set, SetSpace, UnionSet};

fn inspect<'id>(expression: &AstExpr<'id>) {
    let _: AstExprView<'id, '_> = expression.view();
    let _ = expression.clone().into_owned();
}

fn main() {
    Context::with(|ctx| {
        let expression = AstExpr::integer(ctx.val(1));
        inspect(&expression);
        let node = AstNode::user(expression);
        let _ = node.view();
        let _ = node.clone().into_owned();

        let set = Set::universe(
            SetSpace::<isl::Dyn>::try_from_space(ctx.set_space(0, 0)).unwrap(),
        );
        let schedule = Schedule::from_domain(UnionSet::empty(ctx.params_space(0)).add_set(set));
        let root = schedule.root();
        let _ = root.view();
        let _ = root.into_owned();
    });
}
