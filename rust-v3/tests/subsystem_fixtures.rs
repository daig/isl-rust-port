use isl::{
    AstExpr, AstExprKind, AstExprView, AstNode, AstNodeKind, AstNodeView, AstOp, Context,
    ExecutionOrder, Id, IdToken, Map, MapSpace, Schedule, ScheduleNodeView, Set, SetSpace,
    UnionAccessInfo, UnionMap, UnionSet,
};
use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

const AST_OPS: [AstOp; 26] = [
    AstOp::And,
    AstOp::AndThen,
    AstOp::Or,
    AstOp::OrElse,
    AstOp::Max,
    AstOp::Min,
    AstOp::Minus,
    AstOp::Add,
    AstOp::Sub,
    AstOp::Mul,
    AstOp::Div,
    AstOp::FloorDivQ,
    AstOp::PositiveDivQ,
    AstOp::PositiveDivR,
    AstOp::ZeroDivR,
    AstOp::Conditional,
    AstOp::Select,
    AstOp::Eq,
    AstOp::Le,
    AstOp::Lt,
    AstOp::Ge,
    AstOp::Gt,
    AstOp::Call,
    AstOp::Access,
    AstOp::Member,
    AstOp::AddressOf,
];

fn valid_arity(op: AstOp) -> usize {
    match op {
        AstOp::Minus | AstOp::AddressOf => 1,
        AstOp::Conditional | AstOp::Select => 3,
        AstOp::Max | AstOp::Min | AstOp::Call | AstOp::Access => 4,
        _ => 2,
    }
}

fn invalid_arity(op: AstOp) -> usize {
    match op {
        AstOp::Minus | AstOp::AddressOf | AstOp::Conditional | AstOp::Select => 2,
        AstOp::Max | AstOp::Min | AstOp::Call | AstOp::Access => 0,
        _ => 1,
    }
}

fn integer<'id>(ctx: &Context<'id>, value: i64) -> AstExpr<'id> {
    AstExpr::integer(ctx.val(value))
}

fn integer_value(expression: &AstExpr<'_>) -> i64 {
    let AstExprView::Integer(value) = expression.view() else {
        panic!("expected integer expression");
    };
    value.to_i64().expect("integer AST value")
}

#[test]
fn ast_operation_matrix_covers_every_kind_arity_and_persistent_edit() {
    Context::with(|ctx| {
        for op in AST_OPS {
            let arguments = (0..valid_arity(op))
                .map(|position| {
                    integer(
                        &ctx,
                        i64::try_from(position).expect("AST operation arity fits i64"),
                    )
                })
                .collect::<Vec<_>>();
            let expression = AstExpr::operation(op, arguments);
            assert_eq!(expression.kind(), AstExprKind::Operation);
            let AstExprView::Operation {
                op: viewed_op,
                arguments,
            } = expression.view()
            else {
                panic!("expected operation");
            };
            assert_eq!(viewed_op, op);
            assert_eq!(expression.op(), Some(op));
            assert_eq!(arguments.len(), valid_arity(op));
            assert!(std::ptr::eq(arguments, expression.arguments().unwrap()));
            assert!(expression.integer_val().is_none());
            assert!(expression.identifier_id().is_none());

            let changed = expression.clone().replace_argument(0, integer(&ctx, 99));
            assert_eq!(integer_value(&arguments[0]), 0);
            assert_eq!(integer_value(&changed.arguments().unwrap()[0]), 99);
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = changed
                        .clone()
                        .replace_argument(arguments.len(), integer(&ctx, 99));
                }))
                .is_err()
            );

            let invalid = (0..invalid_arity(op))
                .map(|position| {
                    integer(
                        &ctx,
                        i64::try_from(position).expect("AST operation arity fits i64"),
                    )
                })
                .collect::<Vec<_>>();
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = AstExpr::operation(op, invalid);
                }))
                .is_err()
            );
        }

        let integer_expression = integer(&ctx, 7);
        let AstExprView::Integer(value) = integer_expression.view() else {
            panic!("integer did not borrow as integer");
        };
        assert_eq!(value.to_i64(), Some(7));
        assert_eq!(integer_expression.kind(), AstExprKind::Integer);
        assert!(std::ptr::eq(
            value,
            integer_expression.integer_val().unwrap()
        ));
        assert!(integer_expression.op().is_none());
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = integer_expression.replace_argument(0, integer(&ctx, 99));
            }))
            .is_err()
        );

        let id = ctx.id("name");
        let identifier = AstExpr::identifier(id.clone());
        let AstExprView::Identifier(value) = identifier.view() else {
            panic!("expected identifier");
        };
        assert_eq!(value, &id);
        assert_eq!(identifier.kind(), AstExprKind::Identifier);
        assert_eq!(identifier.identifier_id(), Some(&id));
        assert!(identifier.arguments().is_none());
    });
}

fn user_value(node: &AstNode<'_>) -> i64 {
    let AstNodeView::User { expr } = node.view() else {
        panic!("expected user node");
    };
    integer_value(expr)
}

fn assert_node_kind_contracts<'id>(ctx: &Context<'id>, nodes: &[AstNode<'id>]) {
    for node in nodes {
        let kind = match node.view() {
            AstNodeView::Block { .. } => AstNodeKind::Block,
            AstNodeView::If { .. } => AstNodeKind::If,
            AstNodeView::For { .. } => AstNodeKind::For,
            AstNodeView::User { .. } => AstNodeKind::User,
            AstNodeView::Mark { .. } => AstNodeKind::Mark,
        };
        assert_eq!(kind, node.kind());

        let annotation = ctx.id(format!("annotation_{:?}", node.kind()));
        let changed = node.clone().set_annotation(Some(annotation.clone()));
        assert!(node.annotation().is_none());
        assert_eq!(changed.annotation(), Some(&annotation));
        assert_eq!(changed.kind(), node.kind());
    }
}

fn assert_block_and_if_cow<'id>(
    block: &AstNode<'id>,
    if_node: &AstNode<'id>,
    replacement: &AstNode<'id>,
) {
    let AstNodeView::Block {
        children: original_children,
    } = block.view()
    else {
        unreachable!();
    };
    let changed_block = block.clone().block_replace_child(0, replacement.clone());
    let AstNodeView::Block { children } = changed_block.view() else {
        unreachable!();
    };
    assert_eq!(user_value(&children[0]), 9);
    assert_eq!(user_value(&original_children[0]), 0);

    let AstNodeView::If {
        guard,
        then_node,
        else_node: original_else,
    } = if_node.view()
    else {
        unreachable!();
    };
    assert_eq!(integer_value(guard), 1);
    assert_eq!(user_value(then_node), 0);
    let changed_if = if_node.clone().if_set_else(Some(replacement.clone()));
    let AstNodeView::If {
        else_node: Some(else_node),
        ..
    } = changed_if.view()
    else {
        unreachable!();
    };
    assert_eq!(user_value(else_node), 9);
    assert!(original_else.is_none());
    assert!(matches!(
        changed_if.if_set_else(None).view(),
        AstNodeView::If {
            else_node: None,
            ..
        }
    ));
}

fn assert_for_and_mark_cow<'id>(
    normal_for: &AstNode<'id>,
    degenerate_for: &AstNode<'id>,
    mark: &AstNode<'id>,
    mark_id: &Id<'id>,
    replacement: &AstNode<'id>,
) {
    let AstNodeView::For {
        body: original_body,
        condition: Some(_),
        increment: Some(_),
        is_degenerate: false,
        ..
    } = normal_for.view()
    else {
        panic!("expected a nondegenerate for node");
    };
    let changed_for = normal_for.clone().for_set_body(replacement.clone());
    let AstNodeView::For { body, .. } = changed_for.view() else {
        unreachable!();
    };
    assert_eq!(user_value(body), 9);
    assert_eq!(user_value(original_body), 0);
    assert!(matches!(
        degenerate_for.view(),
        AstNodeView::For {
            condition: None,
            increment: None,
            is_degenerate: true,
            ..
        }
    ));

    let AstNodeView::Mark {
        id,
        node: original_child,
    } = mark.view()
    else {
        unreachable!();
    };
    assert_eq!(id, mark_id);
    let changed_mark = mark.clone().mark_set_node(replacement.clone());
    let AstNodeView::Mark { node, .. } = changed_mark.view() else {
        unreachable!();
    };
    assert_eq!(user_value(node), 9);
    assert_eq!(user_value(original_child), 0);
}

#[test]
fn ast_node_matrix_covers_views_optional_states_and_cow() {
    Context::with(|ctx| {
        let user = AstNode::user(integer(&ctx, 0));
        let replacement = AstNode::user(integer(&ctx, 9));
        let block = ctx.ast_block(vec![user.clone()]);
        let if_node = AstNode::if_node(integer(&ctx, 1), user.clone(), None);
        let normal_for = AstNode::for_node(
            ctx.id("i"),
            integer(&ctx, 0),
            integer(&ctx, 1),
            integer(&ctx, 1),
            user.clone(),
        );
        let degenerate_for = AstNode::degenerate_for(ctx.id("j"), integer(&ctx, 4), user.clone());
        let mark_id = ctx.id("mark");
        let mark = AstNode::mark(mark_id.clone(), user.clone());
        let nodes = [
            block.clone(),
            if_node.clone(),
            normal_for.clone(),
            user.clone(),
            mark.clone(),
        ];

        assert_node_kind_contracts(&ctx, &nodes);
        assert_block_and_if_cow(&block, &if_node, &replacement);
        assert_for_and_mark_cow(&normal_for, &degenerate_for, &mark, &mark_id, &replacement);

        let ast_owner = String::from("borrowed AST owner");
        let schedule_owner = String::from("borrowed schedule owner");
        let ast_token = IdToken::fresh();
        let schedule_token = IdToken::fresh();
        let payloads = HashMap::from([
            (ast_token, ast_owner.as_str()),
            (schedule_token, schedule_owner.as_str()),
        ]);
        let annotated = user
            .clone()
            .set_annotation(Some(ctx.id_with_token("AST metadata", ast_token)));
        assert_eq!(
            annotated
                .annotation()
                .and_then(Id::token)
                .and_then(|token| payloads.get(&token))
                .copied(),
            Some("borrowed AST owner")
        );

        let schedule_id = ctx.id_with_token("schedule metadata", schedule_token);
        let schedule_mark = statement_schedule(&ctx)
            .root()
            .child_at(0)
            .insert_mark(schedule_id);
        let ScheduleNodeView::Mark(mark) = schedule_mark.view() else {
            panic!("expected schedule mark")
        };
        assert_eq!(
            mark.token().and_then(|token| payloads.get(&token)).copied(),
            Some("borrowed schedule owner")
        );
    });
}

fn typed_map<'id>(ctx: &Context<'id>) -> UnionMap<'id> {
    let parameters = ctx.params_space(0);
    let space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map space");
    UnionMap::empty(parameters).add_map(Map::universe(space))
}

fn statement_schedule<'id>(ctx: &Context<'id>) -> Schedule<'id> {
    let parameters = ctx.params_space(0);
    let statement_space = SetSpace::try_from_space(ctx.set_space(0, 1)).expect("set-shaped space");
    let domain = UnionSet::empty(parameters).add_set(Set::universe(statement_space));
    Schedule::from_domain(domain)
}

#[test]
fn flow_fixture_matrix_preserves_all_access_classes_and_order_witnesses() {
    Context::with(|ctx| {
        let sink = typed_map(&ctx);
        let must = typed_map(&ctx);
        let may = typed_map(&ctx);
        let kill = typed_map(&ctx);
        let defaults = UnionAccessInfo::from_sink(sink.clone());
        assert!(defaults.must_source().is_empty());
        assert!(defaults.may_source().is_empty());
        assert!(defaults.kill().is_empty());
        assert!(matches!(
            defaults.execution_order(),
            ExecutionOrder::ScheduleMap(map) if map.is_empty()
        ));

        let configured = defaults
            .clone()
            .set_must_source(must.clone())
            .set_may_source(may.clone())
            .set_kill(kill.clone())
            .set_schedule(statement_schedule(&ctx));
        assert!(configured.sink().plain_is_equal(&sink));
        assert!(configured.must_source().plain_is_equal(&must));
        assert!(configured.may_source().plain_is_equal(&may));
        assert!(configured.kill().plain_is_equal(&kill));
        assert!(matches!(
            configured.execution_order(),
            ExecutionOrder::Schedule(_)
        ));
        assert!(defaults.must_source().is_empty());
        assert!(defaults.may_source().is_empty());
        assert!(defaults.kill().is_empty());

        let scheduled = configured.set_schedule_map(typed_map(&ctx));
        assert!(matches!(
            scheduled.execution_order(),
            ExecutionOrder::ScheduleMap(map) if map.len() == 1
        ));

        let preserved = scheduled.clone();
        let mismatched = UnionMap::empty(ctx.params_space(1));
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = scheduled.set_must_source(mismatched);
            }))
            .is_err()
        );
        assert!(preserved.must_source().plain_is_equal(&must));
    });
}
