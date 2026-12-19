use isl::{
    AstExpr, AstExprView, AstNode, AstNodeView, Context, Schedule, ScheduleNode, Set, SetSpace,
    UnionSet,
};

fn inspect<'id>(expression: &AstExpr<'id>) {
    let _: AstExprView<'id, '_> = expression.view();
    assert!(expression.integer_val().is_some());
}

fn navigate<'id>(root: ScheduleNode<'id>) {
    let leaf = root.child_at(0);
    let _ = leaf.clone().parent();
    let _ = leaf.clone().ancestor(1);
    let _ = leaf.clone().root();
    let _ = root.first_child();
}

fn main() {
    Context::with(|ctx| {
        let expression = AstExpr::integer(ctx.val(1));
        inspect(&expression);
        let node = AstNode::user(expression);
        assert!(matches!(node.view(), AstNodeView::User { .. }));

        let set = Set::universe(
            SetSpace::try_from_space(ctx.set_space(0, 0)).unwrap(),
        );
        let schedule = Schedule::from_domain(UnionSet::empty(ctx.params_space(0)).add_set(set));
        let root = schedule.root();
        let _ = root.view();
        assert_eq!(root.domain_set().len(), 1);
        navigate(root);
    });
}
