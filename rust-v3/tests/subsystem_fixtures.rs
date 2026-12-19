use isl::{
    AstExpr, AstExprKind, AstExprOwned, AstExprView, AstNode, AstNodeKind, AstNodeOwned,
    AstNodeView, AstOp, Context, ExecutionOrder, Id, IdToken, Map, MapSpace, Schedule,
    ScheduleNodeView, Set, SetSpace, UnionAccessInfo, UnionMap, UnionSet,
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
    value.value().to_i64().expect("integer AST value")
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
            let AstExprView::Operation(view) = expression.view() else {
                panic!("operation did not borrow as an operation");
            };
            assert_eq!(view.op(), op);
            assert_eq!(view.arguments().len(), valid_arity(op));
            assert_eq!(view.as_expr().kind(), AstExprKind::Operation);

            let AstExprOwned::Operation(owned) = expression.clone().into_owned() else {
                panic!("operation did not own as an operation");
            };
            assert_eq!(owned.as_expr().kind(), AstExprKind::Operation);
            assert_eq!(owned.into_expr().kind(), AstExprKind::Operation);
            assert_eq!(
                expression
                    .clone()
                    .try_into_operation()
                    .expect("successful operation downcast")
                    .as_expr()
                    .kind(),
                AstExprKind::Operation
            );

            let changed = expression
                .clone()
                .try_into_operation()
                .expect("operation downcast")
                .replace_argument(0, integer(&ctx, 99))
                .into_expr();
            let AstExprView::Operation(original) = expression.view() else {
                unreachable!();
            };
            let AstExprView::Operation(changed) = changed.view() else {
                unreachable!();
            };
            assert_eq!(integer_value(&original.arguments()[0]), 0);
            assert_eq!(integer_value(&changed.arguments()[0]), 99);

            let Err(failure) = expression.clone().try_into_integer() else {
                panic!("operation unexpectedly downcast as integer")
            };
            assert_eq!(*failure.expected(), AstExprKind::Integer);
            assert_eq!(*failure.actual(), AstExprKind::Operation);
            assert_eq!(failure.into_value().kind(), AstExprKind::Operation);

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
        assert_eq!(value.value().to_i64(), Some(7));
        assert_eq!(value.as_expr().kind(), AstExprKind::Integer);
        let AstExprOwned::Integer(owned) = integer_expression.clone().into_owned() else {
            panic!("integer did not own as integer");
        };
        assert_eq!(owned.as_expr().kind(), AstExprKind::Integer);
        assert_eq!(owned.into_expr().kind(), AstExprKind::Integer);
        assert!(integer_expression.clone().try_into_integer().is_ok());

        let id = ctx.id("name");
        let identifier = AstExpr::identifier(id.clone());
        let AstExprView::Identifier(value) = identifier.view() else {
            panic!("identifier did not borrow as identifier");
        };
        assert_eq!(value.id(), &id);
        assert_eq!(value.as_expr().kind(), AstExprKind::Identifier);
        let AstExprOwned::Identifier(owned) = identifier.clone().into_owned() else {
            panic!("identifier did not own as identifier");
        };
        assert_eq!(owned.as_expr().kind(), AstExprKind::Identifier);
        assert_eq!(owned.into_expr().kind(), AstExprKind::Identifier);
        assert!(identifier.clone().try_into_identifier().is_ok());
    });
}

fn user_value(node: &AstNode<'_>) -> i64 {
    let AstNodeView::User(user) = node.view() else {
        panic!("expected user node");
    };
    integer_value(user.expression())
}

fn assert_node_kind_contracts<'id>(ctx: &Context<'id>, nodes: &[AstNode<'id>]) {
    for node in nodes {
        let borrowed_kind = match node.view() {
            AstNodeView::Block(view) => view.as_node().kind(),
            AstNodeView::If(view) => view.as_node().kind(),
            AstNodeView::For(view) => view.as_node().kind(),
            AstNodeView::User(view) => view.as_node().kind(),
            AstNodeView::Mark(view) => view.as_node().kind(),
        };
        assert_eq!(borrowed_kind, node.kind());

        let owned_kind = match node.clone().into_owned() {
            AstNodeOwned::Block(value) => value.as_node().kind(),
            AstNodeOwned::If(value) => value.as_node().kind(),
            AstNodeOwned::For(value) => value.as_node().kind(),
            AstNodeOwned::User(value) => value.as_node().kind(),
            AstNodeOwned::Mark(value) => value.as_node().kind(),
        };
        assert_eq!(owned_kind, node.kind());

        match node.kind() {
            AstNodeKind::Block => assert!(node.clone().try_into_block().is_ok()),
            AstNodeKind::If => assert!(node.clone().try_into_if().is_ok()),
            AstNodeKind::For => assert!(node.clone().try_into_for().is_ok()),
            AstNodeKind::User => assert!(node.clone().try_into_user().is_ok()),
            AstNodeKind::Mark => assert!(node.clone().try_into_mark().is_ok()),
        }

        let failure = if node.kind() == AstNodeKind::Block {
            let Err(failure) = node.clone().try_into_user() else {
                panic!("block unexpectedly downcast as user")
            };
            failure
        } else {
            let Err(failure) = node.clone().try_into_block() else {
                panic!("non-block unexpectedly downcast as block")
            };
            failure
        };
        assert_eq!(failure.into_value().kind(), node.kind());

        let annotation = ctx.id(format!("annotation_{:?}", node.kind()));
        let changed = node.clone().with_annotation(Some(annotation.clone()));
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
    let AstNodeView::Block(original_block) = block.view() else {
        unreachable!();
    };
    assert_eq!(user_value(&original_block.children()[0]), 0);
    let changed_block = block
        .clone()
        .try_into_block()
        .expect("block downcast")
        .replace_child(0, replacement.clone())
        .into_node();
    let AstNodeView::Block(changed) = changed_block.view() else {
        unreachable!();
    };
    assert_eq!(user_value(&changed.children()[0]), 9);
    assert_eq!(user_value(&original_block.children()[0]), 0);

    let AstNodeView::If(original_if) = if_node.view() else {
        unreachable!();
    };
    assert!(original_if.else_node().is_none());
    let changed_if = if_node
        .clone()
        .try_into_if()
        .expect("if downcast")
        .set_else(Some(replacement.clone()))
        .into_node();
    let AstNodeView::If(changed) = changed_if.view() else {
        unreachable!();
    };
    assert_eq!(user_value(changed.else_node().expect("installed else")), 9);
    assert!(original_if.else_node().is_none());
}

fn assert_for_and_mark_cow<'id>(
    normal_for: &AstNode<'id>,
    degenerate_for: &AstNode<'id>,
    mark: &AstNode<'id>,
    mark_id: &Id<'id>,
    replacement: &AstNode<'id>,
) {
    let AstNodeView::For(normal) = normal_for.view() else {
        unreachable!();
    };
    assert!(!normal.is_degenerate());
    assert!(normal.condition().is_some());
    assert!(normal.increment().is_some());
    let changed_for = normal_for
        .clone()
        .try_into_for()
        .expect("for downcast")
        .set_body(replacement.clone())
        .into_node();
    let AstNodeView::For(changed) = changed_for.view() else {
        unreachable!();
    };
    assert_eq!(user_value(changed.body()), 9);
    assert_eq!(user_value(normal.body()), 0);

    let AstNodeView::For(degenerate) = degenerate_for.view() else {
        unreachable!();
    };
    assert!(degenerate.is_degenerate());
    assert!(degenerate.condition().is_none());
    assert!(degenerate.increment().is_none());

    let AstNodeView::Mark(original_mark) = mark.view() else {
        unreachable!();
    };
    assert_eq!(original_mark.mark(), mark_id);
    let changed_mark = mark
        .clone()
        .try_into_mark()
        .expect("mark downcast")
        .set_node(replacement.clone())
        .into_node();
    let AstNodeView::Mark(changed) = changed_mark.view() else {
        unreachable!();
    };
    assert_eq!(user_value(changed.node()), 9);
    assert_eq!(user_value(original_mark.node()), 0);
}

#[test]
fn ast_node_matrix_covers_views_downcasts_optional_states_and_cow() {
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
            .with_annotation(Some(ctx.id_with_token("AST metadata", ast_token)));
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
            .insert_mark(schedule_id)
            .into_node();
        let ScheduleNodeView::Mark(mark) = schedule_mark.view() else {
            panic!("expected schedule mark")
        };
        assert_eq!(
            mark.mark()
                .token()
                .and_then(|token| payloads.get(&token))
                .copied(),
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
            ExecutionOrder::Schedule(schedule)
                if schedule.domain().is_empty()
                    && schedule.domain().parameter_space() == sink.parameter_space()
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
