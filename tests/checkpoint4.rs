use isl::{AstBuild, AstExpr, Context, LimitError, ParseError, PrintError, ScheduleError};

#[test]
fn inconsistent_reader_inputs() {
    let ctx = Context::new();
    for text in ["{ [i]; [i,j] }", "{ [i] : i % 0 = 0 }"] {
        assert!(
            matches!(ctx.read_set(text), Err(ParseError::Syntax { .. })),
            "{text}"
        );
    }
    for text in [
        "{ [i] -> [i]; [i,j] -> [i] }",
        "{ [i] -> [floor(i/0)] }",
        "{ [i] -> [i/0] }",
    ] {
        assert!(
            matches!(ctx.read_pw_aff(text), Err(ParseError::Syntax { .. })),
            "{text}"
        );
    }
    assert!(matches!(
        ctx.read_schedule("{ domain: \"{ S[i] }\", unknown: 1 }"),
        Err(ParseError::Syntax { .. })
    ));
    #[cfg(feature = "polynomial")]
    {
        assert!(ctx.read_qpolynomial("{ [i] -> i : i > 0 }").is_err());
        assert!(
            ctx.read_pw_qpolynomial_fold("{ [i] -> max(i); [i] -> min(i) }")
                .is_err()
        );
    }
}

#[test]
fn structural_work_preserves_cancellation() {
    let ctx = Context::new();
    let expr = AstExpr::identifier(ctx.anonymous_id());
    assert_eq!(expr.to_c_str(), Err(PrintError::UnnamedIdentifier));
    let schedule = ctx.read_schedule("{ domain: \"{ S[i] }\" }").unwrap();
    ctx.cancel_token().cancel();
    let build = AstBuild::new(&ctx);
    let schedule = schedule.align_params(ctx.params_space(0));
    assert!(matches!(
        build.node_from_schedule(&schedule),
        Err(isl::CodegenError::Limit(LimitError::Aborted))
    ));
    assert_eq!(
        schedule.try_walk_top_down::<(), ScheduleError>(|_| unreachable!()),
        Err(ScheduleError::Limit(LimitError::Aborted))
    );
    assert_eq!(expr.to_str(), Err(LimitError::Aborted));
    #[cfg(feature = "polynomial")]
    {
        let x = isl::QPolynomial::var_on_domain(ctx.set_space(0, 1), isl::SetDim::Set, 0);
        assert!(x.clone().add_dims(isl::SetDim::Set, 1).as_aff().is_some());
        assert!(matches!(x.clone().mul(x), Err(LimitError::Aborted)));
    }
}
