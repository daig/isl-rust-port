use super::{
    run_oracle,
    stage4b::{Tree, set, union_map},
    stage4d::collect_paths,
};
use isl::{
    AstBuild, AstExpr, AstNode, AstOp, AstPrintOptions, Context, OutputFormat, PrintError,
    PrintResult, Printer, YamlStyle,
};
use std::path::PathBuf;

fn oracle(args: &[&str]) -> String {
    run_oracle(
        &std::iter::once("STAGE5A")
            .chain(args.iter().copied())
            .map(str::to_owned)
            .collect::<Vec<_>>(),
    )
}

fn source() -> PathBuf {
    std::env::var_os("ISL_SOURCE_ROOT").map_or_else(
        || PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(".."),
        PathBuf::from,
    )
}

fn decode(line: &str) -> Option<String> {
    if line == "-" {
        return None;
    }
    let hex = line.strip_prefix('+').expect("hex record");
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect();
    Some(String::from_utf8(bytes).unwrap())
}

#[test]
fn stage5a_all_upstream_ast_printers_match_c() {
    let mut paths = Vec::new();
    collect_paths(&source().join("test_inputs/codegen"), &mut paths);
    paths.sort();
    assert_eq!(paths.len(), 350);
    assert_eq!(
        paths
            .iter()
            .filter(|p| p.extension().unwrap() == "st")
            .count(),
        177
    );
    assert_eq!(
        paths
            .iter()
            .filter(|p| p.extension().unwrap() == "in")
            .count(),
        173
    );
    let mut goldens = std::collections::BTreeSet::new();
    for batch in paths.chunks(25) {
        let mut args = vec!["codegen"];
        args.extend(batch.iter().map(|path| path.to_str().unwrap()));
        let response = oracle(&args);
        let mut lines = response.lines();
        for path in batch {
            let ctx = Context::new();
            ctx.set_ast_build_detect_min_max(true);
            ctx.set_ast_print_outermost_block(false);
            let ast = match lines.next() {
                Some("tree") => {
                    let schedule = Tree::read(&ctx, &mut lines).schedule();
                    AstBuild::new(&ctx).node_from_schedule(schedule).unwrap()
                }
                Some("map") => {
                    let schedule = union_map(&ctx, &mut lines);
                    let context = set(&ctx, &mut lines);
                    let options = union_map(&ctx, &mut lines);
                    AstBuild::from_context(context)
                        .set_options(options)
                        .node_from_schedule_map(schedule)
                        .unwrap()
                }
                kind => panic!("unexpected fixture kind {kind:?}"),
            };
            let code = Printer::to_str(&ctx)
                .set_output_format(OutputFormat::C)
                .print_ast_node(&ast)
                .unwrap()
                .get_str();
            let macros = ast
                .print_macros(&mut Printer::to_str(&ctx))
                .unwrap()
                .get_str();
            let flow = ast.to_string();
            let block = Printer::to_str(&ctx)
                .set_yaml_style(YamlStyle::Block)
                .print_ast_node(&ast)
                .unwrap()
                .get_str();
            for (label, actual) in [
                ("C", &code),
                ("macros", &macros),
                ("flow", &flow),
                ("block", &block),
            ] {
                let expected = decode(lines.next().unwrap()).unwrap();
                assert_eq!(actual, &expected, "{} ({label})", path.display());
            }
            let golden = path.with_extension("c");
            if golden.is_file() {
                goldens.insert(golden.clone());
                assert_eq!(
                    code,
                    std::fs::read_to_string(&golden).unwrap(),
                    "{}",
                    golden.display()
                );
            }
        }
        assert!(lines.next().is_none());
    }
    assert_eq!(goldens.len(), 347);
}

fn matrix(
    ctx: &Context,
    kind: &str,
    repr: &str,
    arg: Option<&str>,
    print: impl Fn(&mut Printer) -> PrintResult<&mut Printer>,
) {
    let mut args = vec!["matrix", kind, repr];
    args.extend(arg);
    let response = oracle(&args);
    let mut expected = response.lines().map(decode);
    for format in [
        OutputFormat::Isl,
        OutputFormat::Polylib,
        OutputFormat::PolylibConstraints,
        OutputFormat::Omega,
        OutputFormat::C,
        OutputFormat::Latex,
        OutputFormat::ExtPolylib,
    ] {
        for style in [YamlStyle::Block, YamlStyle::Flow] {
            for decorated in [false, true] {
                let mut printer = Printer::to_str(ctx);
                printer.set_output_format(format).set_yaml_style(style);
                if decorated {
                    printer
                        .set_indent(3)
                        .set_indent_prefix(Some("|"))
                        .set_prefix(Some(">"))
                        .set_suffix(Some("<"))
                        .set_int_width(4);
                }
                let expected = expected.next().unwrap();
                let actual = match print(&mut printer) {
                    Ok(printer) => Some(printer.get_str()),
                    Err(PrintError::UnsupportedFormat { .. }) => None,
                    Err(e) => panic!("{kind}: {e}"),
                };
                assert_eq!(
                    actual, expected,
                    "{kind} {repr}, {format:?}, {style:?}, decorated={decorated}"
                );
            }
        }
    }
    assert!(expected.next().is_none());
}

fn c_set(ctx: &Context, repr: &str) -> isl::Set {
    let result = oracle(&["set-input", repr]);
    set(ctx, &mut result.lines())
}

fn c_map(ctx: &Context, repr: &str) -> isl::UnionMap {
    let result = run_oracle(&["STAGE4B".into(), "map".into(), repr.into()]);
    union_map(ctx, &mut result.lines())
}

#[test]
fn stage5a_upstream_output_cases() {
    let ctx = Context::new();
    for repr in oracle(&["upstream"]).lines() {
        let value = c_set(&ctx, repr);
        let printed = value.to_string();
        let expected = oracle(&["matrix", "set", repr]);
        assert_eq!(
            printed,
            decode(expected.lines().nth(2).unwrap()).unwrap(),
            "{repr}"
        );
    }
    let repr = "[x] -> { [1] : x % 4 <= 2; [2] : x = 3 }";
    let value = c_pw_aff(&ctx, repr);
    assert_eq!(
        Printer::to_str(&ctx)
            .set_output_format(OutputFormat::C)
            .print_pw_aff(&value)
            .unwrap()
            .get_str(),
        "4 * floord(x, 4) + 2 >= x ? 1 : 2"
    );
}

#[test]
fn stage5a_printer_matrix() {
    let ctx = Context::new();
    let id = ctx.id("i");
    matrix(&ctx, "id", "i", None, |p| p.print_id(&id));
    for (repr, val) in [
        ("-2/3", ctx.val_fraction(-2, 3)),
        ("infty", ctx.val_infty()),
        ("-infty", ctx.val_neg_infty()),
        ("NaN", ctx.val_nan()),
    ] {
        matrix(&ctx, "val", repr, None, |p| p.print_val(&val));
    }
    let vector = ctx.int_vec([9, -2, 1337]);
    matrix(&ctx, "vec", "", None, |p| p.print_vec(&vector));

    let repr = "[N] -> { S[i] : 0 <= i < N }";
    let value = c_set(&ctx, repr);
    matrix(&ctx, "space", "[N] -> { S[i] }", None, |p| {
        p.print_space(value.space())
    });
    matrix(&ctx, "set", repr, None, |p| p.print_set(&value));
    let basic = value.basic_sets().next().unwrap();
    matrix(&ctx, "basic_set", repr, None, |p| p.print_basic_set(&basic));
    matrix(&ctx, "local_space", repr, None, |p| {
        p.print_local_space(basic.local_space())
    });
    let equality = "{ [i] : i = 7 }";
    let singleton = c_set(&ctx, equality);
    let constraint = singleton
        .basic_sets()
        .next()
        .unwrap()
        .constraints()
        .remove(0);
    matrix(&ctx, "constraint", equality, None, |p| {
        p.print_constraint(&constraint)
    });
    let point = singleton.sample_point().unwrap().unwrap();
    matrix(&ctx, "point", equality, None, |p| p.print_point(&point));
    let void = isl::Point::void(point.set_space());
    matrix(&ctx, "point", "{ [i] : false }", None, |p| {
        p.print_point(&void)
    });

    let repr = "{ A[i] -> B[j] : j = 1 + i and i >= 0 }";
    let union = c_map(&ctx, repr);
    let value = union.entries().next().unwrap();
    matrix(&ctx, "map", repr, None, |p| p.print_map(&value));
    let basic = value.basic_maps().next().unwrap();
    matrix(&ctx, "basic_map", repr, None, |p| p.print_basic_map(&basic));

    let a = AstExpr::identifier(ctx.id("A"));
    let b = AstExpr::identifier(ctx.id("B"));
    let add = AstExpr::operation(AstOp::Add, vec![a, b]);
    let neg = AstExpr::operation(AstOp::Minus, vec![add.clone()]);
    let sub = AstExpr::operation(AstOp::Sub, vec![AstExpr::identifier(ctx.id("C")), add]);
    for expr in [neg, sub] {
        matrix(&ctx, "ast_expr", &expr.to_string(), None, |p| {
            p.print_ast_expr(&expr)
        });
    }
    let user = AstNode::user(AstExpr::operation(
        AstOp::Call,
        vec![AstExpr::identifier(ctx.id("A"))],
    ));
    matrix(&ctx, "ast_node", &user.to_string(), None, |p| {
        p.print_ast_node(&user)
    });
}

#[test]
fn stage5a_operations_and_context_isolation() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let ctx = Context::new();
    let foreign = Context::new();
    let key = ctx.id("key");
    let unrelated = foreign.id("note");
    let set = isl::Set::universe(isl::SetSpace::anonymous(&foreign, 0, 1));
    let node = AstNode::user(AstExpr::identifier(ctx.id("x")));
    let printer = || {
        let mut p = Printer::to_str(&ctx);
        p.set_output_format(OutputFormat::C);
        p
    };
    let options = || AstPrintOptions::new(&ctx);

    ctx.reset_operations();
    let panic_first = |operation: &dyn Fn()| {
        let start = ctx.operations();
        assert!(catch_unwind(AssertUnwindSafe(operation)).is_err());
        assert_eq!(ctx.operations(), start);
    };
    panic_first(&|| {
        let _ = printer().print_set(&set);
    });
    panic_first(&|| {
        let _ = printer().set_note(key.clone(), unrelated.clone());
    });
    panic_first(&|| {
        let _ = printer().has_note(&unrelated);
    });
    panic_first(&|| {
        let _ = printer().get_note(&unrelated);
    });
    panic_first(&|| {
        let _ = node.print(&mut Printer::to_str(&foreign), &options());
    });
    panic_first(&|| {
        let _ = node.print(&mut printer(), &AstPrintOptions::new(&foreign));
    });

    let cancel = options().set_print_user(|_, options, _| {
        options.ctx().cancel_token().cancel();
        Ok(())
    });
    assert!(matches!(
        node.print(&mut printer(), &cancel),
        Err(PrintError::Limit(isl::LimitError::Aborted))
    ));
    assert!(ctx.is_aborted());
    assert_eq!(
        node.to_c_str(),
        Err(PrintError::Limit(isl::LimitError::Aborted))
    );
    assert_eq!(node.to_str(), Err(isl::LimitError::Aborted));
    assert!(matches!(
        printer().print_ast_node(&node).map(|_| ()),
        Err(PrintError::Limit(isl::LimitError::Aborted))
    ));
    ctx.resume();
    assert_eq!(
        ctx.with_max_operations(1, |_| node.to_str()),
        Err(isl::LimitError::QuotaExceeded { max_operations: 1 })
    );
    assert_eq!(
        ctx.with_max_operations(1, |_| node.to_c_str()),
        Err(PrintError::Limit(isl::LimitError::QuotaExceeded {
            max_operations: 1
        }))
    );
    assert!(matches!(
        ctx.with_max_operations(1, |_| printer().print_ast_node(&node).map(|_| ())),
        Err(PrintError::Limit(isl::LimitError::QuotaExceeded {
            max_operations: 1
        }))
    ));
}

fn c_pw_aff(ctx: &Context, repr: &str) -> isl::PwAff {
    let result = oracle(&["pw-aff-input", repr]);
    let mut lines = result.lines();
    let count: usize = lines.next().unwrap().parse().unwrap();
    let mut result: Option<isl::PwAff> = None;
    for _ in 0..count {
        let domain = set(ctx, &mut lines);
        let aff = super::stage3c_aff(domain.space().clone(), lines.next().unwrap());
        let piece = isl::PwAff::from_piece(domain, aff);
        result = Some(match result {
            None => piece.unwrap(),
            Some(previous) => previous.add_disjoint(piece.unwrap()).unwrap(),
        });
    }
    assert!(lines.next().is_none());
    result.unwrap()
}

fn roundtrip(kind: &str, source: &str, output: &str) {
    assert_eq!(
        oracle(&["roundtrip", kind, source, output]),
        "1",
        "{kind}\noriginal {source}\nprinted {output}"
    );
}

fn fixtures(directory: &str, extension: &str, count: usize) -> Vec<PathBuf> {
    let mut paths: Vec<_> = source()
        .join("test_inputs")
        .join(directory)
        .read_dir()
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == extension))
        .collect();
    paths.sort();
    assert_eq!(paths.len(), count);
    paths
}

#[test]
fn stage5a_union_roundtrips() {
    let ctx = Context::new();
    let repr = "[n] -> { A[i] -> B[i + n] : 0 <= i < n; C[j] -> D[2j] }";
    let maps = c_map(&ctx, repr);
    roundtrip("union_map", repr, &maps.to_string());
    let sets = maps.clone().domain().unwrap();
    roundtrip(
        "union_set",
        "[n] -> { A[i] : 0 <= i < n; C[j] }",
        &sets.to_string(),
    );
    let multi = maps.as_union_pw_multi_aff();
    roundtrip(
        "union_pw_multi_aff",
        repr,
        &multi.unwrap().unwrap().to_string(),
    );

    let expr = "[n] -> { A[i] -> [i + n] : 0 <= i < n; C[j] -> [2j] }";
    let union = c_map(&ctx, expr).as_multi_union_pw_aff().unwrap().unwrap();
    roundtrip("union_pw_aff", expr, &union.at(0).to_string());
    let expected = "[n] -> [{ A[i] -> [i + n] : 0 <= i < n; C[j] -> [2j] }]";
    roundtrip("multi_union_pw_aff", expected, &union.to_string());

    let params = ctx.params_space(0);
    let domain = isl::UnionSet::empty(params)
        .add_set(c_set(&ctx, "{ : }"))
        .add_set(c_set(&ctx, "{ A[i] }"));
    let empty_tuple = isl::SetSpace::anonymous(&ctx, 0, 0);
    let expr = isl::MultiUnionPwAff::new(empty_tuple, Vec::new(), Some(domain));
    assert_eq!(expr.to_string(), "([] : {  : ; A[i] })");
    let domain = isl::UnionSet::empty(ctx.params_space(0)).add_set(c_set(&ctx, "{ A[i] }"));
    let expr = isl::MultiUnionPwAff::new(
        isl::SetSpace::anonymous(&ctx, 0, 0),
        Vec::new(),
        Some(domain),
    );
    roundtrip("multi_union_pw_aff", "([] : { A[i] })", &expr.to_string());
}

#[test]
fn stage5a_upstream_flow_roundtrips() {
    for path in fixtures("flow", "ai", 35) {
        let repr = std::fs::read_to_string(&path).unwrap();
        let data = run_oracle(&[
            "STAGE4B".into(),
            "file".into(),
            path.to_str().unwrap().into(),
            path.with_extension("flow").to_str().unwrap().into(),
        ]);
        let ctx = Context::new();
        let access = super::stage4b::input(&ctx, &mut data.lines());
        let flow = access.clone().compute_flow().unwrap();
        for style in [YamlStyle::Flow, YamlStyle::Block] {
            let printer = || {
                let mut p = Printer::to_str(&ctx);
                p.set_yaml_style(style);
                p
            };
            let ai = printer()
                .print_union_access_info(&access)
                .unwrap()
                .get_str();
            let result = printer().print_union_flow(&flow).unwrap().get_str();
            assert_eq!(
                oracle(&["flow-roundtrip", &repr, &ai, &result]),
                "1",
                "{} {style:?}\n{ai}\n{result}",
                path.display()
            );
        }
    }
}

#[test]
fn stage5a_upstream_schedule_roundtrips() {
    for path in fixtures("schedule", "sc", 21) {
        let repr = std::fs::read_to_string(&path).unwrap();
        let ctx = Context::new();
        let data = oracle(&["constraints-input", &repr]);
        let value = super::stage4c::read_constraints(&ctx, &mut data.lines());
        for style in [YamlStyle::Flow, YamlStyle::Block] {
            let text = Printer::to_str(&ctx)
                .set_yaml_style(style)
                .print_schedule_constraints(&value)
                .unwrap()
                .get_str();
            assert_eq!(
                oracle(&["constraints-roundtrip", &repr, &text]),
                "1",
                "{} {style:?}\n{text}",
                path.display()
            );
        }
    }
    for path in fixtures("schedule", "st", 21) {
        let repr = std::fs::read_to_string(&path).unwrap();
        let ctx = Context::new();
        let data = oracle(&["tree-input", &repr]);
        let value = Tree::read(&ctx, &mut data.lines()).schedule();
        for style in [YamlStyle::Flow, YamlStyle::Block] {
            let text = Printer::to_str(&ctx)
                .set_yaml_style(style)
                .print_schedule(&value)
                .unwrap()
                .get_str();
            roundtrip("schedule", &repr, &text);
        }
    }
}

#[cfg(feature = "polynomial")]
#[test]
fn stage5a_upstream_bound_roundtrips() {
    use super::stage4a::{oracle as polynomial_oracle, read_union, read_union_fold};
    let ctx = Context::new();
    for path in fixtures("", "pwqp", 24) {
        let repr = std::fs::read_to_string(&path).unwrap();
        let data = polynomial_oracle("union-input", &repr, &[]);
        let value = read_union(&ctx, &mut data.lines());
        roundtrip("union_pw_qpolynomial", &repr, &value.to_string());
    }
    let repr = "{ A[i] -> max(i, i^2) : 0 <= i <= 8; B[j] -> max(j, 1) }";
    let data = polynomial_oracle("union-fold", repr, &[]);
    let value = read_union_fold(&ctx, &mut data.lines());
    roundtrip("union_pw_qpolynomial_fold", repr, &value.to_string());
}

#[test]
fn stage5a_primitives_and_writer() {
    use std::{cell::RefCell, io::Write, rc::Rc};

    #[derive(Clone, Default)]
    struct Sink(Rc<RefCell<(Vec<u8>, usize)>>);

    impl Write for Sink {
        fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
            self.0.borrow_mut().0.extend_from_slice(data);
            Ok(data.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            self.0.borrow_mut().1 += 1;
            Ok(())
        }
    }

    let ctx = Context::new();
    let expected = decode(&oracle(&["primitives"])).unwrap();
    macro_rules! emit {
        ($p:expr) => {{
            let p = &mut $p;
            p.set_yaml_style(YamlStyle::Block)
                .set_indent(3)
                .set_indent_prefix(Some("|"))
                .set_prefix(Some(">"))
                .set_suffix(Some("<"))
                .set_int_width(4)
                .start_line()
                .unwrap()
                .yaml_start_mapping()
                .unwrap()
                .print_str("empty")
                .unwrap()
                .yaml_next()
                .unwrap()
                .yaml_start_sequence()
                .unwrap()
                .yaml_end_sequence()
                .unwrap()
                .yaml_next()
                .unwrap()
                .print_str("numbers")
                .unwrap()
                .yaml_next()
                .unwrap()
                .yaml_start_sequence()
                .unwrap();
            for n in [
                -0.0,
                123_456.7,
                0.000_099_999_95,
                0.000_012_345_6,
                1.0e75,
                -1.2345,
                999_999.9,
            ] {
                p.print_double(n).unwrap().yaml_next().unwrap();
            }
            p.print_int(-42)
                .unwrap()
                .yaml_end_sequence()
                .unwrap()
                .yaml_end_mapping()
                .unwrap();
        }};
    }
    let mut string = Printer::to_str(&ctx);
    emit!(string);
    assert_eq!(string.get_str(), expected);
    assert_eq!(string.flush().unwrap().get_str(), "");
    let sink = Sink::default();
    let mut writer = Printer::to_writer(&ctx, sink.clone());
    emit!(writer);
    writer.flush().unwrap();

    assert_eq!(*sink.0.borrow(), (expected.into_bytes(), 1));
    assert!(matches!(
        Printer::to_str(&ctx).yaml_next(),
        Err(PrintError::InvalidYamlState(_))
    ));
    let key = ctx.id("key");
    let note = ctx.id("note");
    let mut p = Printer::to_str(&ctx);
    p.set_note(key.clone(), note.clone());
    assert!(p.has_note(&key));
    assert_eq!(p.get_note(&key), Some(note));
}

#[test]
fn stage5a_ast_callbacks_and_options() {
    let ctx = Context::new();
    let i = AstExpr::identifier(ctx.id("i"));
    let x = AstExpr::identifier(ctx.id("x"));
    let integer = |value| AstExpr::integer(ctx.val(value));
    let floor = AstExpr::operation(AstOp::FloorDivQ, vec![x.clone(), integer(3)]);
    let min = AstExpr::operation(AstOp::Min, vec![floor, x.clone()]);
    let init = integer(0);
    let condition = AstExpr::operation(AstOp::Lt, vec![i.clone(), min]);
    let body = AstNode::user(AstExpr::operation(
        AstOp::Call,
        vec![AstExpr::identifier(ctx.id("S")), i],
    ));
    let node = AstNode::for_node(ctx.id("i"), init, condition, integer(1), body);
    let root = ctx.ast_block(vec![node]);
    let expected = decode(&oracle(&["ast-options", &root.to_string()])).unwrap();
    ctx.set_ast_iterator_type("long");
    ctx.set_ast_print_outermost_block(false);
    ctx.set_ast_always_print_block(true);
    ctx.set_ast_print_macro_once(true);
    let options = AstPrintOptions::new(&ctx)
        .set_print_user(|p, _, node| {
            let isl::AstNodeView::User { expr } = node.view() else {
                unreachable!()
            };
            p.start_line()?
                .print_str("emit(")?
                .print_ast_expr(expr)?
                .print_str(");")?
                .end_line()?;
            Ok(())
        })
        .set_print_for(|p, options, node| {
            node.for_print(p.start_line()?.print_str("// loop")?.end_line()?, options)?;
            Ok(())
        });
    let mut output = Printer::to_str(&ctx);
    let printer = output
        .set_output_format(OutputFormat::C)
        .set_indent(3)
        .set_indent_prefix(Some("|"))
        .set_prefix(Some(">"))
        .set_suffix(Some("<"))
        .set_int_width(4)
        .set_ast_op_print_name(AstOp::Min, "imin")
        .set_ast_op_print_name(AstOp::FloorDivQ, "divide_floor");
    let printer = root
        .print_macros(root.print_macros(printer).unwrap())
        .unwrap();
    assert_eq!(root.print(printer, &options).unwrap().get_str(), expected);
}

#[test]
fn stage5a_affine_matrix() {
    let ctx = Context::new();
    let val_space = isl::SetSpace::anonymous(&ctx, 0, 2)
        .into_space()
        .set_tuple_name(isl::SpaceTuple::Set, "T");
    let val_space = isl::SetSpace::try_from_space(val_space).unwrap();
    let vals = isl::MultiVal::from_iter(val_space.clone(), [ctx.val(1), ctx.val_fraction(-2, 3)]);
    matrix(&ctx, "multi_val", "{ T[1, -2/3] }", None, |p| {
        p.print_multi_val(&vals)
    });
    let ids = isl::MultiId::from_iter(val_space, [ctx.id("i"), ctx.id("j")]);
    matrix(&ctx, "multi_id", "{ T[i, j] }", None, |p| {
        p.print_multi_id(&ids)
    });

    let repr = "{ A[i] -> [(i) mod 5] }";
    let pw = c_pw_aff(&ctx, repr);
    let (_, aff) = pw.pieces().next().unwrap();
    matrix(&ctx, "aff", repr, None, |p| p.print_aff(&aff));
    matrix(&ctx, "pw_aff", repr, None, |p| p.print_pw_aff(&pw));
    let ma = isl::MultiAff::new_in_space(pw.space().clone(), vec![aff]);
    matrix(&ctx, "multi_aff", repr, None, |p| p.print_multi_aff(&ma));
    let pma = isl::PwMultiAff::from_pw_aff(pw);
    matrix(&ctx, "pw_multi_aff", repr, None, |p| {
        p.print_pw_multi_aff(&pma)
    });
    let mpa = isl::MultiPwAff::from_pw_multi_aff(pma).unwrap();
    matrix(&ctx, "multi_pw_aff", repr, None, |p| {
        p.print_multi_pw_aff(&mpa)
    });

    let repr = "{ A[i] -> B[j] : i <= j <= i + 3 }";
    let map = c_map(&ctx, repr).as_map();
    let value = map.unwrap().range_simple_fixed_box_hull().unwrap();
    matrix(&ctx, "fixed_box", &value.to_string(), None, |p| {
        p.print_fixed_box(&value)
    });
}

#[test]
fn stage5a_schedule_and_cursor_matrix() {
    let ctx = Context::new();
    let examples = [
        r#"{ domain: "{ A[i] : 0 <= i < 10; B[i] : 0 <= i < 10 }", child: { sequence: [ { filter: "{ A[i] }", child: { schedule: "[{ A[i] -> [(i)] }]", permutable: 1, coincident: [1], child: { guard: "{ : }", child: { mark: "tag", child: { leaf } } } } }, { filter: "{ B[i] }", child: { context: "{ : }" } } ] } }"#,
        r#"{ domain: "{ A[i] }", child: { contraction: "{ B[i] -> A[i] }", expansion: "{ A[i] -> B[i] }" } }"#,
        r#"{ extension: "{ [] -> A[] }" }"#,
    ];
    for repr in examples {
        let data = oracle(&["tree-input", repr]);
        let schedule = Tree::read(&ctx, &mut data.lines()).schedule();
        matrix(&ctx, "schedule", repr, None, |p| {
            p.print_schedule(&schedule)
        });
        let mut cursors = vec![(String::new(), schedule.root())];
        while let Some((path, node)) = cursors.pop() {
            matrix(&ctx, "schedule_node", repr, Some(&path), |p| {
                p.print_schedule_node(&node)
            });
            assert!(node.to_string().contains("# YOU ARE HERE"));
            for position in 0..node.child_count() {
                cursors.push((format!("{path}{position}"), node.child_at(position)));
            }
        }
    }
}

#[cfg(feature = "polynomial")]
#[test]
fn stage5a_polynomial_matrix() {
    use super::stage4a::{oracle as polynomial_oracle, read_fold, read_pwqp};
    let ctx = Context::new();
    let repr = "[n] -> { [i] -> 1/2 * i^2 - i + n : 0 <= i < n }";
    let data = polynomial_oracle("input", repr, &[]);
    let pw = read_pwqp(&ctx, &mut data.lines());
    let (_, qp) = pw.pieces().next().unwrap();
    let term = isl::Term::new(
        qp.local_space().clone(),
        ctx.val_fraction(-1, 2),
        vec![1, 2],
    );
    let monomial = isl::QPolynomial::from_term(term.clone());
    assert_eq!(term.to_string(), monomial.to_string());
    let c = || {
        let mut p = Printer::to_str(&ctx);
        p.set_output_format(OutputFormat::C);
        p
    };
    assert_eq!(
        c().print_term(&term).unwrap().get_str(),
        c().print_qpolynomial(&monomial).unwrap().get_str()
    );

    matrix(&ctx, "qpolynomial", repr, None, |p| {
        p.print_qpolynomial(&qp)
    });
    matrix(&ctx, "pw_qpolynomial", repr, None, |p| {
        p.print_pw_qpolynomial(&pw)
    });

    let repr = "{ [i] -> max(i^2, 2i) : 0 <= i <= 8 }";
    let data = polynomial_oracle("fold", repr, &[]);
    let pw = read_fold(&ctx, &mut data.lines());
    let (_, fold) = pw.pieces().next().unwrap();
    matrix(&ctx, "qpolynomial_fold", repr, None, |p| {
        p.print_qpolynomial_fold(&fold)
    });
    matrix(&ctx, "pw_qpolynomial_fold", repr, None, |p| {
        p.print_pw_qpolynomial_fold(&pw)
    });
}

#[test]
fn stage5a_flow_and_constraints_matrix() {
    let ctx = Context::new();
    let repr = r#"{ domain: "{ A[i] : 0 <= i <= 10 }", validity: "{ A[i] -> A[i+1] }" }"#;
    let data = oracle(&["constraints-input", repr]);
    let constraints = super::stage4c::read_constraints(&ctx, &mut data.lines());
    matrix(&ctx, "schedule_constraints", repr, None, |p| {
        p.print_schedule_constraints(&constraints)
    });

    let path = source().join("test_inputs/flow/loop.ai");
    let repr = std::fs::read_to_string(&path).unwrap();
    let data = run_oracle(&[
        "STAGE4B".into(),
        "file".into(),
        path.to_str().unwrap().into(),
        path.with_extension("flow").to_str().unwrap().into(),
    ]);
    let access = super::stage4b::input(&ctx, &mut data.lines());
    matrix(&ctx, "union_access_info", &repr, None, |p| {
        p.print_union_access_info(&access)
    });
    let flow = access.compute_flow().unwrap();
    matrix(&ctx, "union_flow", &repr, None, |p| {
        p.print_union_flow(&flow)
    });
}
