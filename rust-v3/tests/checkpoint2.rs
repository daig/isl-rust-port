use isl::{
    AstBuild, AstExpr, AstNode, AstPrintOptions, BandSpec, Context, MultiUnionPwAff, Printer,
    Schedule, ScheduleNodeKind, ScheduleSpec as Spec, Walk,
};
use std::ops::ControlFlow::{Break, Continue};

#[test]
fn borrowed_writer_and_dynamic_callbacks() {
    let ctx = Context::new();
    let user = AstNode::user(AstExpr::identifier(ctx.id("stmt")));
    let options = AstPrintOptions::new(&ctx).set_print_user(|p, _, _| {
        p.print_str("body")?;
        Ok(())
    });
    let mut bytes = Vec::new();
    let mut p = Printer::to_writer(&ctx, &mut bytes);
    p.writer_mut().push(b'<');
    user.print(&mut p, &options)
        .unwrap()
        .print_str(">")
        .unwrap();
    assert_eq!(p.writer().as_slice(), b"<body>");
    assert!(p.yaml_next().is_err());
    p.print_str("!").unwrap();
    assert_eq!(p.into_writer(), b"<body>!");
    let mut text = Printer::to_str(&ctx);
    user.print(&mut text, &options).unwrap();
    assert_eq!(text.as_str(), "body");
    assert_eq!(text.into_string(), "body");
}

#[test]
fn sequence_of_bands() {
    let ctx = Context::new();
    let domain = ctx
        .read_union_set("{ A[i,j]:0<=i<3 and 0<=j<2; B[i]:0<=i<3 }")
        .unwrap();
    let first_filter = ctx.read_union_set("{ A[i,j] }").unwrap();
    let second_filter = ctx.read_union_set("{ B[i] }").unwrap();
    let partial = |s| MultiUnionPwAff::from_union_map(ctx.read_union_map(s).unwrap());
    let i = partial("{ A[i,j]->[i] }");
    let j = partial("{ A[i,j]->[j] }");
    let k = partial("{ B[i]->[i] }");
    let spec = Spec::sequence([
        (
            first_filter,
            Spec::band_with_options(
                i.clone().unwrap().unwrap(),
                BandSpec {
                    permutable: true,
                    coincident: vec![true],
                    ..BandSpec::default()
                },
                Spec::band(j.unwrap().unwrap(), Spec::leaf()),
            ),
        ),
        (second_filter, Spec::band(k.unwrap().unwrap(), Spec::leaf())),
    ]);
    let schedule = Schedule::from_spec(&domain, spec).unwrap();
    let second = schedule.at([0, 1, 0]);
    assert_eq!(second.kind(), ScheduleNodeKind::Band);
    assert_eq!(
        second.ancestors().map(|n| n.kind()).collect::<Vec<_>>(),
        [
            ScheduleNodeKind::Domain,
            ScheduleNodeKind::Sequence,
            ScheduleNodeKind::Filter
        ]
    );
    let first = schedule.at([0]).at([0, 0]);
    assert!(first.band_is_permutable() && first.band_member_is_coincident(0));
    let ast = AstBuild::new(&ctx).node_from_schedule(&schedule).unwrap();
    let code = ast.to_c_str().unwrap();
    assert!(code.contains("A(") && code.contains("B("), "{code}");
    let mut seen = 0;
    let result = schedule.walk_top_down(|node| {
        if node.kind() == ScheduleNodeKind::Band {
            seen += 1;
            if seen == 2 {
                return Break(node.depth());
            }
            return Continue(Walk::SkipChildren);
        }
        Continue(Walk::Descend)
    });
    assert_eq!(result, Break(3));
    assert_eq!(ast.walk_top_down(|n| Break(n.kind())), Break(ast.kind()));
    assert!(Schedule::from_spec(&domain, Spec::set([])).is_err());
    assert!(
        Schedule::from_spec(
            &domain,
            Spec::band_with_options(
                i.unwrap().unwrap(),
                BandSpec {
                    coincident: vec![true, false],
                    ..BandSpec::default()
                },
                Spec::leaf()
            )
        )
        .is_err()
    );
}

#[test]
fn filter_guard_and_mark() {
    let ctx = Context::new();
    let domain = ctx.read_union_set("[N]->{ A[i]:0<=i<N }").unwrap();
    let guard = ctx.read_set("[N]->{ []:N>=1 }").unwrap();
    let spec = Spec::filter(
        &domain,
        Spec::guard(&guard, Spec::mark(ctx.id("inside"), Spec::leaf())),
    );
    let schedule = Schedule::from_spec(&domain, spec).unwrap();
    assert_eq!(schedule.at([0, 0]).kind(), ScheduleNodeKind::Guard);
    assert!(
        AstBuild::new(&ctx)
            .node_from_schedule(&schedule)
            .unwrap()
            .to_c_str()
            .unwrap()
            .contains("A(")
    );
}

#[test]
fn shared_iterators_and_borrowed_algebra() {
    let ctx = Context::new();
    let left = ctx.read_set("{ [i]:0<=i<=3 }").unwrap();
    let right = ctx.read_set("{ [i]:2<=i<=5 }").unwrap();
    let shared = left.intersect(&right).unwrap();
    let basic = (&shared).into_iter().next().unwrap();
    assert_eq!(
        basic
            .points()
            .unwrap()
            .collect::<isl::LimitResult<Vec<_>>>()
            .unwrap()
            .len(),
        2
    );
    let vertices = basic.compute_vertices();
    assert_eq!(vertices.clone().unwrap().vertices().count(), 2);
    assert_eq!(
        vertices.clone().unwrap().cells().count(),
        vertices.unwrap().n_cell()
    );
    assert!(right.is_equal(isl::Set::from(&right)).unwrap());
    let unbounded = ctx.read_set("{ [i]:i>=100 or i=0 }").unwrap();
    assert!(unbounded.points().is_err());
    let expr = AstExpr::operation(
        isl::AstOp::Min,
        vec![AstExpr::integer(ctx.val(2)), AstExpr::integer(ctx.val(3))],
    );
    assert!(expr.ops().eq([isl::AstOp::Min]));
    assert!(AstNode::user(expr).ops().eq([isl::AstOp::Min]));
}

#[cfg(feature = "polynomial")]
#[test]
fn borrowed_polynomial_terms() {
    let ctx = Context::new();
    let x = isl::QPolynomial::var_on_domain(ctx.set_space(0, 1), isl::SetDim::Set, 0);
    let sum = isl::QPolynomial::from(&x).mul(&x).unwrap().add(&x).unwrap();
    assert_eq!(sum.terms().unwrap().len(), 2);
}

#[test]
fn single_output_mapping() {
    let ctx = Context::new();
    let mapping = ctx.read_pw_multi_aff("{ [7] }").unwrap();
    let build = AstBuild::new(&ctx);
    assert_eq!(
        build
            .expr_from_pw_multi_aff(&mapping)
            .unwrap()
            .to_c_str()
            .unwrap(),
        "7"
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(
            || build.expr_from_pw_multi_aff(ctx.read_pw_multi_aff("{ [7, 8] }").unwrap())
        ))
        .is_err()
    );
}
