use isl::{
    AstBuild, AstNode, Context, MultiVal, OutputFormat, ParseError, Printer, ScheduleConstraints,
    ScheduleNodeKind, UnionAccessInfo, YamlStyle,
};

#[test]
fn recurrence_dependences_to_tiled_c_and_yaml() {
    let ctx = Context::new();
    let domain = ctx
        .read_union_set("[L, N] -> { Update[i] : L <= i < N }")
        .unwrap();
    let reads = ctx
        .read_union_map("[L, N] -> { Update[i] -> A[i-1] : L <= i < N }")
        .unwrap();
    let writes = ctx
        .read_union_map("[L, N] -> { Update[i] -> A[i] : L <= i < N }")
        .unwrap();
    let order = ctx
        .read_union_map("[L, N] -> { Update[i] -> [i] }")
        .unwrap();
    let access = UnionAccessInfo::from_sink(reads)
        .set_must_source(writes)
        .set_schedule_map(order);
    let flow = ctx
        .read_union_access_info(&access.to_string())
        .unwrap()
        .compute_flow()
        .unwrap();
    let expected = ctx
        .read_union_map("[L, N] -> { Update[i] -> Update[i+1] : L <= i < N-1 }")
        .unwrap();
    assert!(flow.must_dependence().is_equal(&expected).unwrap());

    let constraints = ScheduleConstraints::on_domain(domain).set_validity(flow.must_dependence());
    let schedule = ctx
        .read_schedule_constraints(&constraints.to_string())
        .unwrap()
        .compute_schedule()
        .unwrap();
    let band = ctx
        .read_schedule(&schedule.to_string())
        .unwrap()
        .root()
        .first_child();
    assert_eq!(band.kind(), ScheduleNodeKind::Band);
    assert_eq!(band.band_n_member(), 1);

    let tile_space = band.band_partial_schedule().set_space();
    let values = |text| MultiVal::new(tile_space.clone(), vec![ctx.read_val(text).unwrap()]);
    let total = values("3") + values("2");
    let one = values("1");
    let tile_sizes = &total - &one;
    assert_eq!(tile_sizes.at(0).to_i64(), Some(4));
    assert!((-tile_sizes.clone()).is_equal(values("-4")));
    let negative_one = -&one;
    assert!((&total + &negative_one).is_equal(&tile_sizes));
    assert!((&total - &one).is_equal(&tile_sizes));
    let tiled = band.band_tile(&tile_sizes).unwrap();
    assert_eq!(tiled.child_at(0).kind(), ScheduleNodeKind::Band);

    let ast = AstBuild::new(&ctx)
        .node_from_schedule(tiled.schedule())
        .unwrap();
    let code = ast.to_c_str().unwrap();
    assert_eq!(code.matches("for (").count(), 2, "{code}");
    assert!(code.contains("Update("), "{code}");
    let c_printer = || {
        let mut p = Printer::to_str(&ctx);
        p.set_output_format(OutputFormat::C);
        p
    };
    let macros = ast.print_macros(&mut c_printer()).unwrap().get_str();
    assert!(macros.contains("#define floord"), "{macros}\n{code}");

    let yaml = Printer::to_str(&ctx)
        .set_yaml_style(YamlStyle::Block)
        .print_ast_node(&ast)
        .unwrap()
        .get_str();
    let restored = AstNode::read_from_str(&ctx, &yaml).unwrap();
    assert_eq!(restored.to_c_str().unwrap(), code);
    assert_eq!(
        restored.print_macros(&mut c_printer()).unwrap().get_str(),
        macros
    );
}

#[test]
fn context_readers_report_invalid_text_and_interruption() {
    let ctx = Context::new();
    assert!(matches!(
        ctx.read_val("3 4"),
        Err(isl::ParseError::Syntax { .. })
    ));
    assert_eq!(
        ctx.with_max_operations(1, |ctx| ctx.read_set("{ S[i] : 0 <= i <= 3 }"))
            .unwrap_err(),
        ParseError::Limit(isl::LimitError::QuotaExceeded { max_operations: 1 })
    );
    ctx.cancel_token().cancel();
    assert_eq!(
        ctx.read_val("3").unwrap_err(),
        ParseError::Limit(isl::LimitError::Aborted)
    );
}

#[cfg(feature = "stream")]
#[test]
fn context_stream_reads_objects_incrementally() {
    let mut stream = Context::new().stream_str("3 4");
    assert_eq!(stream.read_val().unwrap().to_i64(), Some(3));
    assert_eq!(stream.read_val().unwrap().to_i64(), Some(4));
    assert!(stream.is_empty().unwrap());
}
