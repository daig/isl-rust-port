use super::{
    run_oracle,
    stage4b::{Tree, set, union_map},
};
use isl::{AstBuild, AstExpr, AstExprView, AstNode, AstNodeView, Context, Id};
use std::fmt::Write;
use std::path::{Path, PathBuf};

fn id(output: &mut String, id: Option<&Id>) {
    if let Some(id) = id {
        output.push('+');
        if let Some(name) = id.name() {
            for byte in name.bytes() {
                write!(output, "{byte:02x}").unwrap();
            }
        }
    } else {
        output.push('-');
    }
}

fn expr(output: &mut String, expression: &AstExpr) {
    match expression.view() {
        AstExprView::Integer(value) => {
            let magnitude = num_bigint::BigUint::from_bytes_le(&value.abs_num_chunks(1).unwrap());
            let sign = if value.is_negative() { "-" } else { "" };
            write!(output, " V{sign}{magnitude}").unwrap();
        }
        AstExprView::Identifier(identifier) => {
            output.push_str(" I");
            id(output, Some(identifier));
        }
        AstExprView::Operation { op, arguments } => {
            write!(output, " O{}/{}", op as u8, arguments.len()).unwrap();
            for argument in arguments {
                expr(output, argument);
            }
        }
    }
}

fn node(output: &mut String, ast: &AstNode) {
    let code = match ast.view() {
        AstNodeView::For { .. } => 1,
        AstNodeView::If { .. } => 2,
        AstNodeView::Block { .. } => 3,
        AstNodeView::Mark { .. } => 4,
        AstNodeView::User { .. } => 5,
    };
    write!(output, " N{code}").unwrap();
    id(output, ast.annotation());
    match ast.view() {
        AstNodeView::For {
            iterator,
            init,
            condition,
            increment,
            is_degenerate,
            body,
        } => {
            write!(output, " {} I", u8::from(is_degenerate)).unwrap();
            id(output, Some(iterator));
            expr(output, init);
            if let Some(condition) = condition {
                expr(output, condition);
            }
            if let Some(increment) = increment {
                expr(output, increment);
            }
            node(output, body);
        }
        AstNodeView::If {
            guard,
            then_node,
            else_node,
        } => {
            write!(output, " {}", u8::from(else_node.is_some())).unwrap();
            expr(output, guard);
            node(output, then_node);
            if let Some(else_node) = else_node {
                node(output, else_node);
            }
        }
        AstNodeView::Block { children } => {
            write!(output, " {}", children.len()).unwrap();
            for child in children {
                node(output, child);
            }
        }
        AstNodeView::Mark {
            id: mark,
            node: child,
        } => {
            output.push_str(" I");
            id(output, Some(mark));
            node(output, child);
        }
        AstNodeView::User { expr: expression } => expr(output, expression),
    }
}

pub(super) fn collect_paths(root: &Path, paths: &mut Vec<PathBuf>) {
    for entry in root.read_dir().unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            collect_paths(&path, paths);
        } else if matches!(
            path.extension().and_then(std::ffi::OsStr::to_str),
            Some("st" | "in")
        ) {
            paths.push(path);
        }
    }
}

fn compare_paths(paths: &[PathBuf]) -> Vec<(PathBuf, String)> {
    let mut args = vec!["STAGE4D".into(), "benchmarks".into()];
    args.extend(paths.iter().map(|path| path.to_str().unwrap().to_owned()));
    let serialized = run_oracle(&args);
    let mut lines = serialized.lines();
    let mut errors = Vec::new();
    for path in paths {
        let ctx = Context::new();
        ctx.set_ast_build_detect_min_max(true);
        let actual = match lines.next() {
            Some("tree") => {
                let schedule = Tree::read(&ctx, &mut lines).schedule();
                AstBuild::new(&ctx).node_from_schedule(schedule)
            }
            Some("map") => {
                let schedule = union_map(&ctx, &mut lines);
                let context = set(&ctx, &mut lines);
                let options = union_map(&ctx, &mut lines);
                Ok::<_, isl::CodegenError>(AstBuild::from_context(context))
                    .and_then(|build| build.set_options(options).node_from_schedule_map(schedule))
            }
            item => panic!("unexpected benchmark type {item:?}"),
        };
        let expected = lines.next().unwrap().trim_start();
        let actual = match actual {
            Err(error) => {
                errors.push((path.clone(), error.to_string()));
                continue;
            }
            Ok(actual) => actual,
        };
        let mut dump = String::new();
        node(&mut dump, &actual);
        if dump.trim_start() != expected {
            let observed: Vec<_> = dump.split_whitespace().collect();
            let wanted: Vec<_> = expected.split_whitespace().collect();
            let first = observed
                .iter()
                .zip(&wanted)
                .take_while(|(a, b)| a == b)
                .count();
            let start = first.saturating_sub(4);
            let common_end = first + 16;
            errors.push((
                path.clone(),
                format!(
                    "token {first}\nRust {:?}\nC    {:?}",
                    &observed[start..observed.len().min(common_end)],
                    &wanted[start..wanted.len().min(common_end)],
                ),
            ));
        }
    }
    assert!(lines.next().is_none());
    errors
}

#[test]
fn stage4d_upstream_codegen_benchmarks_match_c() {
    let source = std::env::var_os("ISL_SOURCE_ROOT").map_or_else(
        || PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(".."),
        PathBuf::from,
    );
    let mut paths = Vec::new();
    collect_paths(&source.join("test_inputs/codegen"), &mut paths);
    paths.sort();
    assert_eq!(paths.len(), 350);
    assert_eq!(
        paths
            .iter()
            .filter(|path| path.extension().unwrap() == "st")
            .count(),
        177
    );
    assert_eq!(
        paths
            .iter()
            .filter(|path| path.extension().unwrap() == "in")
            .count(),
        173
    );
    let mut errors = Vec::new();
    for batch in paths.chunks(35) {
        errors.extend(compare_paths(batch));
    }
    assert!(
        errors.is_empty(),
        "{} of {} Stage 4D codegen fixtures differ from C\n{:#?}",
        errors.len(),
        paths.len(),
        errors,
    );
}

fn configure(ctx: &Context, flags: u16) {
    ctx.set_ast_build_allow_else(flags & 1 == 0);
    ctx.set_ast_build_allow_or(flags & 2 == 0);
    ctx.set_ast_build_atomic_upper_bound(flags & 4 == 0);
    ctx.set_ast_build_detect_min_max(flags & 8 == 0);
    ctx.set_ast_build_exploit_nested_bounds(flags & 16 == 0);
    ctx.set_ast_build_group_coscheduled(flags & 32 != 0);
    ctx.set_ast_build_prefer_pdiv(flags & 64 == 0);
    ctx.set_ast_build_scale_strides(flags & 128 == 0);
    ctx.set_ast_build_separation_bounds(if flags & 256 == 0 {
        isl::SeparationBounds::Explicit
    } else {
        isl::SeparationBounds::Implicit
    });
}

fn oracle_case(mode: &str, flags: u16, operands: &[&str]) -> String {
    let mut args = vec!["STAGE4D".into(), mode.into(), flags.to_string()];
    args.extend(operands.iter().map(|operand| (*operand).to_owned()));
    run_oracle(&args)
}

const EXPRESSION_CASES: &[(&str, u16, &[&str])] = &[
    ("set", 0, &["{ : }", "{ : 1 = 0 }"]),
    ("set", 0, &["{ : }", "{ : }"]),
    (
        "set",
        0,
        &["{ [i] }", "{ [i] : 0 <= i <= 9 and (i mod 3) = 0 }"],
    ),
    (
        "restrict",
        0,
        &["{ [i] }", "{ [i] : i >= 0 }", "{ [i] : 0 <= i <= 9 }"],
    ),
    (
        "pw-aff",
        0,
        &[
            "{ : }",
            "[n] -> { [n/2] : n <= 0 and n % 2 = 0; [0] : n > 0 }",
        ],
    ),
    (
        "pw-aff",
        0,
        &["{ [i] : i <= 0 }", "{ [i] -> [floor(i / 3)] }"],
    ),
    (
        "pw-aff",
        64,
        &["{ [i] : i <= 0 }", "{ [i] -> [floor(i / 3)] }"],
    ),
    (
        "pw-aff",
        0,
        &["{ [i] : i >= -2 }", "{ [i] -> [floor(i / 3) + 2] }"],
    ),
    (
        "access-pma",
        0,
        &["{ [i] }", "{ [i] -> [A[i] -> f[i + 1]] }"],
    ),
    (
        "access-mpa",
        0,
        &["{ [i] }", "{ [i] -> [A[i] -> f[i + 1]] }"],
    ),
    ("call-pma", 0, &["{ [i] }", "{ [i] -> f[i, i + 1] }"]),
    ("call-mpa", 0, &["{ [i] }", "{ [i] -> f[i, i + 1] }"]),
];

#[test]
fn stage4d_expression_builders_match_c() {
    use isl::{MultiPwAff, PwAff, PwMultiAff};
    for &(operation, flags, operands) in EXPRESSION_CASES {
        let ctx = Context::new();
        configure(&ctx, flags);
        let serialized = oracle_case(operation, flags, operands);
        let mut lines = serialized.lines();
        let build = AstBuild::from_context(set(&ctx, &mut lines));
        let actual = match operation {
            "set" => build.expr_from_set(set(&ctx, &mut lines)),
            "restrict" => build
                .restrict(set(&ctx, &mut lines))
                .unwrap()
                .expr_from_set(set(&ctx, &mut lines)),
            "pw-aff" => {
                let count: usize = lines.next().unwrap().parse().unwrap();
                let mut value: Option<PwAff> = None;
                for _ in 0..count {
                    let domain = set(&ctx, &mut lines);
                    let affine = super::stage3c_aff(domain.space().clone(), lines.next().unwrap());
                    let piece = PwAff::from_piece(domain, affine);
                    value = Some(match value {
                        None => piece.unwrap(),
                        Some(value) => value.add_disjoint(piece.unwrap()).unwrap(),
                    });
                }
                build.expr_from_pw_aff(value.unwrap())
            }
            _ => {
                let graph = union_map(&ctx, &mut lines).as_map();
                let mapping = PwMultiAff::from_map(graph.unwrap()).unwrap().unwrap();
                match operation {
                    "access-pma" => build.access_from_pw_multi_aff(mapping),
                    "access-mpa" => build
                        .access_from_multi_pw_aff(MultiPwAff::from_pw_multi_aff(mapping).unwrap()),
                    "call-pma" => build.call_from_pw_multi_aff(mapping),
                    "call-mpa" => build
                        .call_from_multi_pw_aff(MultiPwAff::from_pw_multi_aff(mapping).unwrap()),
                    _ => unreachable!(),
                }
            }
        }
        .unwrap_or_else(|error| panic!("{operation} {operands:?}: {error}"));
        let mut observed = String::new();
        expr(&mut observed, &actual);
        assert_eq!(
            observed.trim_start(),
            lines.next().unwrap().trim_start(),
            "{operation} {operands:?}"
        );
        assert!(lines.next().is_none());
    }
}

type MapCase = (isl::Set, isl::UnionMap, isl::UnionMap, String);

fn map_case(ctx: &Context, flags: u16, schedule: &str, context: &str, options: &str) -> MapCase {
    configure(ctx, flags);
    let serialized = oracle_case("map", flags, &[context, schedule, options]);
    let mut lines = serialized.lines();
    (
        set(ctx, &mut lines),
        union_map(ctx, &mut lines),
        union_map(ctx, &mut lines),
        lines.next().unwrap().trim_start().into(),
    )
}

#[test]
fn stage4d_build_option_matrix_matches_c() {
    let schedules = [
        (
            "[N,M] -> { A[i,j] -> [i,j] : 0 <= i <= N and 0 <= j <= M }",
            "{ }",
        ),
        ("[N,M] -> { A[i] -> [i] : 0 <= i < N and i < M }", "{ }"),
        ("{ A[i] -> [2i] : 0 <= i <= 8 }", "{ }"),
        (
            "{ A[i] -> [i, 0] : 0 <= i <= 6; B[i] -> [i, 1] : 3 <= i <= 8 }",
            "{ [i,j] -> separate[0] }",
        ),
        (
            "{ A[i] -> [i] : 0 <= i <= 5; B[i] -> [i] : 0 <= i <= 5 }",
            "{ }",
        ),
    ];
    let mut errors = Vec::new();
    for flags in [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] {
        for (schedule, options) in schedules {
            let ctx = Context::new();
            let (context, schedule_map, options, expected) =
                map_case(&ctx, flags, schedule, "{ : }", options);
            let mut actual = String::new();
            let result = AstBuild::from_context(context)
                .set_options(options)
                .node_from_schedule_map(schedule_map);
            match result {
                Ok(ast) => {
                    node(&mut actual, &ast);
                    if actual.trim_start() != expected {
                        errors.push(format!("{flags} {schedule}\nRust {actual}\nC {expected}"));
                    }
                }
                Err(error) => errors.push(format!("{flags} {schedule}: {error}")),
            }
        }
    }
    assert!(errors.is_empty(), "{}", errors.join("\n"));
}

#[test]
fn stage4d_upstream_callback_contracts() {
    run_oracle(&["STAGE4D".to_owned(), "upstream".to_owned()]);
    let ctx = Context::new();
    let (context, schedule, options, _) = map_case(
        &ctx,
        0,
        "{ A[i,j] -> [i,j] : 0 <= i,j <= 1 }",
        "{ : }",
        "{ [i,j] -> atomic[1] : i+j=1; [i,j] -> unroll[1] : i=j }",
    );
    let ast = AstBuild::from_context(context)
        .set_options(options)
        .node_from_schedule_map(schedule)
        .unwrap();
    assert_eq!(ast.kind(), isl::AstNodeKind::For);
}

#[test]
fn stage4d_for_callbacks_and_traversals() {
    use isl::AstNodeKind;
    use std::{cell::RefCell, rc::Rc};
    let ctx = Context::new();
    let (context, schedule, _, _) = map_case(
        &ctx,
        0,
        "[N] -> { A[i,j] -> S[8,i,3,j] : 0 <= i,j <= N; B[i,j] -> S[8,j,9,i] : 0 <= i,j <= N }",
        "[N] -> { : N >= 10 }",
        "{ }",
    );
    let events = Rc::new(RefCell::new(Vec::new()));
    let before = events.clone();
    let after = events.clone();
    let build = AstBuild::from_context(context)
        .set_before_each_for(move |build| {
            let space = build.schedule_space()?;
            let range = build.schedule()?.range()?.as_set()?;
            assert_eq!(&space, range.space());
            let depth = space.tuple_dim(isl::SpaceTuple::Set).unwrap();
            before.borrow_mut().push((true, depth));
            Ok(build.ctx().id(format!("d{depth}")))
        })
        .set_after_each_for(move |node, build| {
            let depth = build
                .schedule_space()?
                .tuple_dim(isl::SpaceTuple::Set)
                .unwrap();
            assert_eq!(
                node.annotation(),
                Some(&build.ctx().id(format!("d{depth}")))
            );
            after.borrow_mut().push((false, depth));
            Ok(node)
        });
    let ast = build.node_from_schedule_map(schedule).unwrap();
    assert_eq!(
        *events.borrow(),
        [
            (true, 1),
            (true, 2),
            (false, 2),
            (true, 2),
            (false, 2),
            (false, 1)
        ]
    );
    let mut kinds = Vec::new();
    let _ = ast.walk_top_down::<()>(|node| {
        kinds.push(node.kind());
        std::ops::ControlFlow::Continue(if node.kind() == AstNodeKind::Block {
            isl::Walk::SkipChildren
        } else {
            isl::Walk::Descend
        })
    });
    assert_eq!(kinds, [AstNodeKind::For, AstNodeKind::Block]);
    let selected = ast
        .map_descendant_bottom_up(|node| {
            Ok(match node.view() {
                AstNodeView::Block { children } => children[0].clone(),
                _ => node,
            })
        })
        .unwrap();
    let mut loops = 0;
    let _ = selected.walk_top_down::<()>(|node| {
        loops += usize::from(node.kind() == AstNodeKind::For);
        std::ops::ControlFlow::Continue(isl::Walk::Descend)
    });
    assert_eq!(loops, 2);
}

#[test]
fn stage4d_unroll_minimizes_callbacks_and_supports_nested_codegen() {
    use std::{cell::Cell, rc::Rc};
    let ctx = Context::new();
    let (context, schedule, options, _) = map_case(
        &ctx,
        0,
        "[n] -> { A[i] -> [i] : 0 <= i <= 100 and n <= i <= n + 2 }",
        "{ : }",
        "{ [i] -> unroll[0] }",
    );
    let calls = Rc::new(Cell::new(0));
    let count = calls.clone();
    AstBuild::from_context(context)
        .set_options(options)
        .set_at_each_domain(move |node, _| {
            count.set(count.get() + 1);
            Ok(node)
        })
        .node_from_schedule_map(schedule)
        .unwrap();
    assert_eq!(calls.get(), 3);

    let (context, schedule, options, _) = map_case(
        &ctx,
        0,
        "{ A[] -> [1,1,2]; B[i] -> [1,i,0] : 1 <= i <= 2 }",
        "{ : }",
        "{ [a,b,c] -> unroll[1] : exists (e = floor(a/4): -1+a-b <= 4e <= -2+a+b) }",
    );
    let build = AstBuild::from_context(context)
        .set_options(options)
        .set_create_leaf(|build| {
            assert!(build.options().is_empty().unwrap());
            let schedule = build.schedule()?;
            let extra = isl::UnionMap::from_domain(schedule.clone().domain()?)?;
            build.node_from_schedule_map(schedule.range_product(extra)?)
        });
    let ast = build.node_from_schedule_map(schedule).unwrap();
    let _ = ast.walk_top_down::<()>(|node| {
        assert_ne!(node.kind(), isl::AstNodeKind::For, "{node:?}");
        std::ops::ControlFlow::Continue(isl::Walk::Descend)
    });
}

#[test]
fn stage4d_mark_callbacks_and_algebra() {
    use isl::AstOp;
    use std::{cell::RefCell, rc::Rc};
    let ctx = Context::new();
    let (_, schedule, _, _) = map_case(&ctx, 0, "{ S[i] -> [i] : 0 <= i <= 2 }", "{ : }", "{ }");
    let partial = schedule.clone().as_multi_union_pw_aff();
    let tree = isl::Schedule::from_domain(schedule.domain().unwrap())
        .root()
        .child(0)
        .insert_partial_schedule(partial.unwrap().unwrap())
        .unwrap()
        .insert_mark(ctx.id("tag"))
        .unwrap()
        .schedule()
        .clone();
    let marks = Rc::new(RefCell::new(Vec::new()));
    let before = marks.clone();
    let after = marks.clone();
    let build = AstBuild::new(&ctx)
        .set_before_each_mark(move |id, _| {
            before
                .borrow_mut()
                .push((true, id.name().unwrap().to_owned()));
            Ok(())
        })
        .set_after_each_mark(move |node, _| {
            let AstNodeView::Mark { id, .. } = node.view() else {
                panic!("expected mark node");
            };
            after
                .borrow_mut()
                .push((false, id.name().unwrap().to_owned()));
            Ok(node)
        });
    assert_eq!(
        build.node_from_schedule(tree).unwrap().kind(),
        isl::AstNodeKind::Mark
    );
    assert_eq!(
        *marks.borrow(),
        [(true, "tag".into()), (false, "tag".into())]
    );

    let x = ctx.id("x");
    let y = ctx.id("y");
    let variable = AstExpr::identifier(x.clone());
    let replacement = AstExpr::identifier(y.clone());
    let zero = AstExpr::integer(ctx.val(0));
    let max = AstExpr::operation(AstOp::Max, vec![variable.clone(), zero.clone()]);
    let floor = AstExpr::operation(
        AstOp::FloorDivQ,
        vec![max.clone(), AstExpr::integer(ctx.val(2))],
    );
    let min = AstExpr::operation(AstOp::Min, vec![floor, max]);
    let substituted = variable
        .clone()
        .add(min.clone())
        .substitute_ids([(x.clone(), replacement.clone()), (y, zero.clone())]);
    assert!(substituted.arguments().unwrap()[0].is_equal(&replacement));
    assert!(!substituted.is_equal(&min));
    let mut ops = Vec::new();
    ops.extend(substituted.ops());
    assert_eq!(ops, [AstOp::Min, AstOp::Max, AstOp::FloorDivQ]);
    let degenerate = AstNode::degenerate_for(x, min, AstNode::user(zero));
    ops.clear();
    ops.extend(degenerate.ops());
    assert_eq!(ops, [AstOp::Min, AstOp::Max, AstOp::FloorDivQ]);
    assert_eq!(degenerate.for_condition().op(), Some(AstOp::Le));
    assert_eq!(
        degenerate.for_increment().integer_val().unwrap().to_i64(),
        Some(1)
    );
    assert_eq!(
        variable.clone().access([]).address_of().op(),
        Some(AstOp::AddressOf)
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| variable.address_of())).is_err()
    );
}

fn interrupted<T, E: From<isl::LimitError> + PartialEq>(
    ctx: &Context,
    mut run: impl FnMut() -> Result<T, E>,
) {
    assert!(matches!(
        ctx.with_max_operations(1, |_| run()),
        Err(e) if e==E::from(isl::LimitError::QuotaExceeded{max_operations:1})
    ));
    ctx.cancel_token().cancel();
    assert!(matches!(
        run(),
        Err(e) if e==E::from(isl::LimitError::Aborted)
    ));
    ctx.resume();
}

#[test]
fn stage4d_quota_cancellation_and_context_isolation() {
    use isl::{Aff, LocalSpace, MultiPwAff, PwAff, PwMultiAff, SetDim};
    use std::panic::{AssertUnwindSafe, catch_unwind};
    let ctx = Context::new();
    let (_, schedule, _, _) = map_case(&ctx, 0, "{ S[i] -> [i] : 0 <= i <= 8 }", "{ : }", "{ }");
    let tree = isl::Schedule::from_domain(schedule.clone().domain().unwrap())
        .root()
        .child(0)
        .insert_partial_schedule(schedule.clone().as_multi_union_pw_aff().unwrap().unwrap())
        .unwrap()
        .schedule()
        .clone();
    let (_, affine_graph, _, _) =
        map_case(&ctx, 0, "{ [i] -> A[i + 1] : 0 <= i <= 8 }", "{ : }", "{ }");
    let mapping = PwMultiAff::from_map(affine_graph.clone().as_map().unwrap())
        .unwrap()
        .unwrap();
    let multi = MultiPwAff::from_pw_multi_aff(mapping.clone());
    let context = affine_graph.domain().unwrap().as_set();
    let build = AstBuild::new(&ctx);
    let expression_build = AstBuild::from_context(context.clone().unwrap());
    let variable = Aff::var_on_domain(
        LocalSpace::from(context.as_ref().unwrap().space().clone()),
        SetDim::Set,
        0,
    );
    let value = PwAff::from_aff(variable);
    let id = ctx.id("x");
    let expression = AstExpr::identifier(id.clone()).add(AstExpr::integer(ctx.val(1)));
    let ast = ctx.ast_block(vec![AstNode::user(expression.clone())]);
    interrupted(&ctx, || build.node_from_schedule_map(schedule.clone()));
    interrupted(&ctx, || build.node_from_schedule(tree.clone()));
    interrupted(&ctx, || {
        expression_build.expr_from_set(context.clone().unwrap())
    });
    interrupted(&ctx, || expression_build.expr_from_pw_aff(value.clone()));
    interrupted(&ctx, || {
        expression_build.access_from_pw_multi_aff(mapping.clone())
    });
    interrupted(&ctx, || {
        expression_build.call_from_multi_pw_aff(multi.clone().unwrap())
    });
    ctx.cancel_token().cancel();
    let _ = expression
        .clone()
        .substitute_ids([(id.clone(), AstExpr::integer(ctx.val(1)))]);
    ctx.resume();
    interrupted(&ctx, || ast.clone().map_descendant_bottom_up(Ok));

    let other = Context::new();
    let (other_context, other_schedule, _, _) =
        map_case(&other, 0, "{ S[i] -> [i] : 0 <= i <= 8 }", "{ : }", "{ }");
    let other_node = AstNode::user(AstExpr::identifier(other.id("S")).call([]));
    let other_id = other.id("foreign");
    let foreign_leaf = other_node.clone();
    let foreign_iterator = other_id.clone();
    let foreign_build = build.clone().set_at_each_domain(move |_, context| {
        context.ctx().cancel_token().cancel();
        Ok(foreign_leaf.clone())
    });
    let foreign_loop = build.clone().set_before_each_for(move |context| {
        context.ctx().cancel_token().cancel();
        Ok(foreign_iterator.clone())
    });
    assert!(catch_unwind(AssertUnwindSafe(|| foreign_build.node_from_schedule(tree))).is_err());
    ctx.resume();
    assert!(
        catch_unwind(AssertUnwindSafe(
            || foreign_loop.node_from_schedule_map(schedule)
        ))
        .is_err()
    );
    ctx.resume();
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            ast.map_descendant_bottom_up(|_| {
                ctx.cancel_token().cancel();
                Ok(other_node.clone())
            })
        }))
        .is_err()
    );
    assert!(
        catch_unwind(AssertUnwindSafe(
            || build.node_from_schedule_map(other_schedule)
        ))
        .is_err()
    );
    assert!(catch_unwind(AssertUnwindSafe(|| build.expr_from_set(other_context))).is_err());
    assert!(
        catch_unwind(AssertUnwindSafe(
            || expression.substitute_ids([(other_id, AstExpr::identifier(id))])
        ))
        .is_err()
    );
    ctx.resume();
}

#[test]
fn stage4d_context_resolves_defined_existential_divisions() {
    use isl::{BasicSet, LocalSpace, Set};
    let ctx = Context::new();
    let local = LocalSpace::from(ctx.set_space(0, 1)).add_unknown();
    let existential = BasicSet::from_constraints(
        local.clone(),
        vec![isl::Constraint::equality(local, ctx.int_vec([0, -1, 2]))],
    );
    let build = AstBuild::from_context(Set::from_basic_set(existential));
    assert!(
        build
            .context()
            .basic_sets()
            .all(|set| set.local_space().divs_known())
    );
}
