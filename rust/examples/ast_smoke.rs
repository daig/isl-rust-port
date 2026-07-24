use isl::{
    AstBuild, AstExpr, AstNodeKind, AstOp, Context, Format, Id, Printer, ScheduleConstraints,
    UnionMap, UnionSet,
};

fn main() {
    let ctx = Context::new();
    let domain: UnionSet = ctx
        .parse("[N] -> { S[i] : 0 <= i < N; T[i] : 0 <= i < N }")
        .unwrap();
    let schedule = ScheduleConstraints::on_domain(domain)
        .compute_schedule()
        .unwrap();
    let ast = AstBuild::new(&ctx).node_from_schedule(schedule);
    assert_eq!(ast.kind(), AstNodeKind::Block);
    let isl::AstNodeView::Block(block) = ast.view() else {
        unreachable!()
    };
    assert_eq!(block.children().len(), 2);
    assert!(block.children().next().unwrap().as_for().is_some());
    assert_eq!(ast.children().len(), 2);
    let c = ast.to_c_string();
    assert!(c.contains("for (int c0 = 0; c0 <= N - 1; c0 += 1)"));
    assert!(c.contains("S(c0);"));
    assert!(c.contains("T(c0);"));

    let printed = Printer::to_string(&ctx)
        .format(Format::C)
        .print(&ast)
        .unwrap()
        .finish()
        .unwrap();
    assert_eq!(printed, c);
    let x = AstExpr::from_id(Id::new(&ctx, "x"));
    let expression = AstExpr::operation(AstOp::Mul, [x.clone() + AstExpr::integer(&ctx, 1), x]);
    assert_eq!(expression.to_c_string(), "(x + 1) * x");
    assert_eq!(expression.as_op().unwrap().n_args(), 2);
    let rewritten_expression = expression
        .clone()
        .try_into_op()
        .unwrap()
        .set_arg(1, AstExpr::integer(&ctx, 2))
        .into_expr();
    assert_eq!(rewritten_expression.to_c_string(), "(x + 1) * 2");

    let reverse_domain: UnionSet = ctx.parse("{ S[]; T[] }").unwrap();
    let reverse_validity: UnionMap = ctx.parse("{ T[] -> S[] }").unwrap();
    let reverse = ScheduleConstraints::on_domain(reverse_domain)
        .set_validity(reverse_validity)
        .compute_schedule()
        .unwrap();
    let reverse_c = AstBuild::new(&ctx)
        .node_from_schedule(reverse)
        .to_c_string();
    assert!(reverse_c.find("T();").unwrap() < reverse_c.find("S();").unwrap());

    let user_domain: UnionSet = ctx.parse("{ U[i] : 0 <= i <= 1 }").unwrap();
    let rewritten = AstBuild::new(&ctx)
        .try_node_from_schedule(
            ScheduleConstraints::on_domain(user_domain)
                .compute_schedule()
                .unwrap(),
            |node, _| Ok::<_, ()>(node.with_annotation(Id::new(&ctx, "visited"))),
        )
        .unwrap();
    assert!(
        rewritten
            .descendants()
            .any(|node| node.annotation().is_some())
    );
}
