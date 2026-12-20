#[cfg(feature = "polynomial")]
use isl::QPolynomial;
use isl::{
    Aff, BasicMap, BasicSet, Constraint, ConstraintKind, Context, ConvexHullAlgorithm, Id, IntMat,
    IntVec, LocalSpace, LocalSpaceDim, Map, MapDim, MapSpace, MultiAff, MultiId, MultiVal, Point,
    PwAff, PwMultiAff, Schedule, ScheduleNode, ScheduleNodeKind, Set, SetDim, SetSpace, Space,
    SpaceDim, SpaceTuple, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet, component_sccs_by,
    sccs_by,
};
use std::process::Command;

#[path = "support/c_oracle.rs"]
mod c_oracle;
use c_oracle::{oracle_binary, run_oracle};

fn local_div_matrix_i64(local_space: &LocalSpace) -> (usize, usize, Vec<Vec<i64>>) {
    let total_dim = local_space.space().total_dim();
    let columns = 2 + total_dim + local_space.n_div();
    let rows = (0..local_space.n_div())
        .map(|position| {
            let Some((denominator, coefficients)) = local_space.division(position) else {
                return vec![0; columns];
            };
            let mut coefficients = (0..coefficients.len())
                .map(|position| {
                    coefficients
                        .element(position)
                        .to_i64()
                        .expect("small division coefficient")
                })
                .collect::<Vec<_>>();
            coefficients.insert(1 + total_dim + position, 0);
            let mut row = Vec::with_capacity(columns);
            row.push(denominator.to_i64().expect("small division denominator"));
            row.extend(coefficients);
            assert_eq!(row.len(), columns);
            row
        })
        .collect::<Vec<_>>();
    (rows.len(), columns, rows)
}

#[test]
fn context_option_defaults_match_c() {
    let mut arguments = vec!["OPTIONS".to_owned()];
    if cfg!(feature = "polynomial") {
        arguments.push("polynomial".to_owned());
    }
    let c = run_oracle(&arguments);
    Context::with(|ctx| {
        let values = [
            i32::from(ctx.ast_always_print_block()),
            i32::from(ctx.ast_build_allow_else()),
            i32::from(ctx.ast_build_allow_or()),
            i32::from(ctx.ast_build_atomic_upper_bound()),
            i32::from(ctx.ast_build_detect_min_max()),
            i32::from(ctx.ast_build_exploit_nested_bounds()),
            i32::from(ctx.ast_build_group_coscheduled()),
            i32::from(ctx.ast_build_prefer_pdiv()),
            i32::from(ctx.ast_build_scale_strides()),
            i32::from(ctx.ast_print_macro_once()),
            i32::from(ctx.ast_print_outermost_block()),
            i32::from(ctx.coalesce_bounded_wrapping()),
            i32::from(ctx.coalesce_preserve_locals()),
            i32::from(ctx.gbr_only_first()),
            i32::from(ctx.pip_symmetry()),
            i32::from(ctx.schedule_carry_self_first()),
            i32::from(ctx.schedule_maximize_band_depth()),
            i32::from(ctx.schedule_maximize_coincidence()),
            i32::from(ctx.schedule_outer_coincidence()),
            i32::from(ctx.schedule_separate_components()),
            i32::from(ctx.schedule_serialize_sccs()),
            i32::from(ctx.schedule_split_scaled()),
            i32::from(ctx.schedule_treat_coalescing()),
            i32::from(ctx.schedule_whole_component()),
            i32::from(ctx.tile_scale_tile_loops()),
            i32::from(ctx.tile_shift_point_loops()),
            ctx.ast_build_separation_bounds() as i32,
            ctx.schedule_algorithm() as i32,
            ctx.schedule_max_coefficient(),
            ctx.schedule_max_constant_term(),
            ctx.pip_context() as i32,
            ctx.gbr() as i32,
            ctx.closure() as i32,
            ctx.convex_hull() as i32,
            i32::from(ctx.schedule_parametric()),
            ctx.on_error() as i32,
            i32::from(ctx.print_stats()),
        ];
        #[cfg(feature = "polynomial")]
        let polynomial = [
            ctx.bound_algorithm() as i32,
            ctx.bernstein_recurse() as i32,
            i32::from(ctx.bernstein_triangulate()),
        ];
        #[cfg(not(feature = "polynomial"))]
        let polynomial = [];
        let rust = format!(
            "OPTIONS|{}|{}|{}",
            values
                .into_iter()
                .chain(polynomial)
                .map(|value| value.to_string())
                .collect::<Vec<_>>()
                .join(","),
            ctx.max_operations(),
            ctx.ast_iterator_type()
        );
        assert_eq!(rust, c);
    });
}

#[test]
fn same_source_scc_groups_and_callback_order_match_c() {
    let mut cases = std::collections::BTreeSet::new();
    for len in 0_usize..=6 {
        let build = |predicate: &dyn Fn(usize, usize) -> bool| {
            (0..len)
                .flat_map(|i| (0..len).map(move |j| usize::from(predicate(i, j)).to_string()))
                .collect::<String>()
        };
        cases.insert((len, build(&|_, _| false)));
        cases.insert((len, build(&|i, j| i != j)));
        cases.insert((len, build(&|i, j| i == j + 1)));
        cases.insert((len, build(&|i, j| j == i + 1)));
        cases.insert((len, build(&|i, j| len > 1 && i != j && (i + 1) % len == j)));
        for seed in 0_usize..8 {
            cases.insert((
                len,
                build(&|i, j| i != j && (i * 31 + j * 17 + seed * 13 + len * 7) % 5 < 2),
            ));
        }
    }
    for len in 2_usize..=3 {
        let coordinates = (0..len)
            .flat_map(|i| (0..len).filter_map(move |j| (i != j).then_some((i, j))))
            .collect::<Vec<_>>();
        for mask in 0_usize..(1_usize << coordinates.len()) {
            let mut edges = vec![false; len * len];
            for (bit, &(i, j)) in coordinates.iter().enumerate() {
                edges[i * len + j] = mask & (1 << bit) != 0;
            }
            cases.insert((
                len,
                edges
                    .into_iter()
                    .map(|edge| if edge { '1' } else { '0' })
                    .collect(),
            ));
        }
    }

    for (len, encoded) in cases {
        assert_scc_matches_c(len, &encoded, None);
    }
}

#[test]
fn same_source_root_component_groups_and_callback_order_match_c() {
    let cases: [(usize, &[(usize, usize)]); 5] = [
        (1, &[]),
        (3, &[(0, 1), (1, 0)]),
        (7, &[(1, 2), (2, 1), (2, 3), (3, 4), (5, 1)]),
        (4, &[(1, 0), (2, 0), (3, 1), (3, 2)]),
        (5, &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
    ];
    for (len, edges) in cases {
        let encoded = (0..len)
            .flat_map(|i| (0..len).map(move |j| if edges.contains(&(i, j)) { '1' } else { '0' }))
            .collect::<String>();
        for root in 0..len {
            assert_scc_matches_c(len, &encoded, Some(root));
        }
    }
}

fn assert_scc_matches_c(len: usize, encoded: &str, root: Option<usize>) {
    let mut args = vec!["SCC".to_owned(), len.to_string(), encoded.to_owned()];
    if let Some(root) = root {
        args.push(root.to_string());
    }
    let c = run_oracle(&args);
    let edges = encoded.bytes().map(|edge| edge == b'1').collect::<Vec<_>>();
    let mut calls = Vec::new();
    let follows = |i: &usize, j: &usize| {
        calls.push((*i, *j));
        edges[*i * len + *j]
    };
    let groups = match root {
        Some(root) => component_sccs_by(0..len, root, follows),
        None => sccs_by(0..len, follows),
    };
    let groups = groups
        .iter()
        .map(|group| {
            group
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(",")
        })
        .collect::<Vec<_>>()
        .join(";");
    let calls = calls
        .iter()
        .map(|(i, j)| format!("{i},{j}"))
        .collect::<Vec<_>>()
        .join(";");
    let rust = if calls.is_empty() {
        format!("SCC|{groups}|LOG")
    } else {
        format!("SCC|{groups}|LOG|{calls}")
    };
    assert_eq!(rust, c, "len={len} root={root:?} edges={encoded}");
}

#[test]
fn same_source_space_helpers_match_rust_fixture() {
    // The crate-private Rust helpers are checked against this same fixture in
    // space::tests::space_helpers_match_c_fixture.
    assert_eq!(
        run_oracle(&["SPACEHELPERS".into()]),
        include_str!("fixtures/space_helpers.txt").trim_end()
    );
}

#[test]
fn same_source_parameter_space_set_shape_matches_c() {
    let c = run_oracle(&["PARAMSPACE".into()]);
    Context::with(|ctx| {
        use std::fmt::Write;

        let params = ctx
            .params_space(2)
            .set_dim_name(SpaceDim::Param, 0, "p")
            .set_dim_name(SpaceDim::Param, 1, "q");
        let other = ctx.params_space(1);
        let proper = SetSpace::set_from_params(params.clone()).into_space();
        // The parameter-independent tuple key hash law is also checked by the
        // private Space unit regression test.
        let equal_tuples = [
            params.has_equal_tuples(&other),
            params.has_equal_tuples(&proper),
            params.tuple_is_equal(SpaceTuple::Set, &other, SpaceTuple::Set),
            params.tuple_is_equal(SpaceTuple::Set, &proper, SpaceTuple::Set),
        ];
        let mut rust = String::from("TUPLES|");
        for equal in equal_tuples {
            write!(rust, "{}", u8::from(equal)).unwrap();
        }
        rust.push_str("1\n");
        let spaces = [
            Space::unit(&ctx),
            params.clone(),
            proper,
            params.clone().insert_dims(SpaceDim::Param, 1, 1),
            params.clone().insert_dims(SpaceDim::Set, 0, 2),
            params.clone().insert_dims(SpaceDim::Set, 0, 0),
            params.clone().drop_dims(SpaceDim::Set, 0, 0),
            params
                .clone()
                .move_dims(SpaceDim::Set, 0, SpaceDim::Param, 0, 1),
            params.clone().set_tuple_name(SpaceTuple::Set, "Z"),
            params.clone().set_tuple_id(SpaceTuple::Set, ctx.id("ID")),
            params.clone().reset_tuple_id(SpaceTuple::Set),
            LocalSpace::from(params).from_domain().space().clone(),
        ];
        for space in spaces {
            let checked = SetSpace::try_from_space(space.clone()).unwrap();
            assert_eq!(checked.is_params(), space.is_params());
            assert_eq!(checked.is_proper_set(), !space.is_params());
            assert!(MapSpace::try_from_space(space.clone()).is_err());
            write!(
                rust,
                "{}{}{}|{}|{}|",
                u8::from(space.is_set()),
                u8::from(space.is_params()),
                u8::from(space.is_map()),
                space.n_param(),
                space.dim(SpaceDim::Set).unwrap(),
            )
            .unwrap();
            if space.is_params() {
                rust.push_str("-\n");
            } else {
                writeln!(rust, "{}", render_space_tree(&space)).unwrap();
            }
        }
        assert_eq!(rust.trim_end(), c);
    });
}

#[test]
fn same_source_parameter_domain_objects_match_c() {
    let c = run_oracle(&["PARAMDOMAINS".into()]);
    Context::with(|ctx| {
        use isl::{AstBuild, MultiUnionPwAff, ScheduleConstraints};

        let params = ctx
            .params_space(2)
            .set_dim_name(SpaceDim::Param, 0, "p")
            .set_dim_name(SpaceDim::Param, 1, "q");
        let checked = SetSpace::try_from_space(params.clone()).unwrap();
        let basic = BasicSet::universe(checked.clone());
        let set = Set::from_basic_set(basic.clone());
        let union = UnionSet::empty(params.clone()).add_set(set.clone());
        let proper = Set::universe(SetSpace::set_from_params(params.clone()));
        let mixed = union.clone().add_set(proper);
        let point = Point::new(checked, 1, ctx.int_vec([2, -3]));
        let aff =
            Aff::from_coefficients(LocalSpace::from(params.clone()), 1, ctx.int_vec([5, 0, 1]));

        let domain = params
            .clone()
            .insert_dims(SpaceDim::Set, 0, 1)
            .set_tuple_name(SpaceTuple::Set, "S");
        let value = Aff::from_coefficients(LocalSpace::from(domain), 1, ctx.int_vec([0, 1, 0, 1]));
        let union_aff = UnionPwAff::empty(params.clone()).add_pw_aff(PwAff::from_aff(value));
        let result_space = params.clone().insert_dims(SpaceDim::Set, 0, 1);
        let multi = MultiUnionPwAff::new(
            SetSpace::try_from_space(result_space).unwrap(),
            vec![union_aff.unwrap()],
            None,
        )
        .drop_range_dims(..);
        let explicit = multi.explicit_domain().unwrap();
        let constraints = ScheduleConstraints::on_domain(mixed.clone());
        let build = AstBuild::from_context(set.clone());

        let aff_coeffs = aff.coefficients().unwrap();
        let rust = format!(
            "SET|{}|{}|{}|{}|{}|{}|{}\nPOINT|{}|{}/1|{}/1\nAFF|{}|{}/1|{}/1|{}/1\nMULTI|{}|{}|{}\nSCHEDULE|{}|{}\nAST|{}|{}",
            u8::from(basic.space() == &params),
            u8::from(basic.is_universe().unwrap()),
            u8::from(set.space().is_params()),
            set.n_basic_set(),
            u8::from(union.len() == 1 && union.entries().all(|entry| entry.space().is_params())),
            union.len(),
            mixed.len(),
            u8::from(point.space() == &params),
            point.coordinate(SetDim::Param, 0).to_i64().unwrap(),
            point.coordinate(SetDim::Param, 1).to_i64().unwrap(),
            u8::from(aff.local_space().space() == &params),
            aff_coeffs.element(0).to_i64().unwrap(),
            aff_coeffs.element(1).to_i64().unwrap(),
            aff_coeffs.element(2).to_i64().unwrap(),
            multi.len(),
            u8::from(
                explicit.len() == 1 && explicit.entries().all(|entry| entry.space().is_params())
            ),
            u8::from(explicit.plain_is_equal(&union)),
            u8::from(constraints.context().space().is_params()),
            u8::from(constraints.context().plain_is_equal(&set)),
            build.iterators().len(),
            u8::from(build.context().plain_is_equal(&set)),
        );
        assert_eq!(rust, c);
    });
}

#[cfg(feature = "polynomial")]
#[test]
fn same_source_parameter_polynomial_and_term_match_c() {
    let c = run_oracle(&["PARAMPOLY".into()]);
    Context::with(|ctx| {
        use isl::Term;

        let params = ctx.params_space(2);
        let local = LocalSpace::from(params.clone());
        let constant = QPolynomial::constant(local.clone(), ctx.val(3));
        let variable = QPolynomial::variable(local.clone(), 1);
        assert_eq!(variable.variable_position(), Some(1));
        assert!(variable.coefficient(0).is_zero());
        let coefficient = variable.coefficient(1).constant_value().unwrap();
        let term = Term::new(local, coefficient, vec![0, 1]);
        let rust = format!(
            "POLY|{}|{}|{}/1\nTERM|{}|{}|{}|{}|{}/1",
            u8::from(constant.local_space().space() == &params),
            u8::from(variable.local_space().space() == &params),
            constant.constant_value().unwrap().to_i64().unwrap(),
            term.local_space().space().n_param(),
            term.local_space().space().dim(SpaceDim::Set).unwrap(),
            term.exponents()[0],
            term.exponents()[1],
            term.coefficient().to_i64().unwrap(),
        );
        assert_eq!(rust, c);
    });
}

#[cfg(feature = "polynomial")]
#[test]
fn same_source_qpolynomial_folds_and_coefficient_match_c() {
    use isl::{FoldKind, QPolynomialFold};

    fn make_fold(kind: FoldKind, space: &SetSpace, items: &[&QPolynomial]) -> QPolynomialFold {
        items
            .iter()
            .fold(QPolynomialFold::empty(kind, space.clone()), |fold, qp| {
                fold.add_piece((*qp).clone())
            })
    }

    let c = run_oracle(&["QPFOLD".into()]);
    Context::with(|ctx| {
        let space = ctx.set_space(0, 1);
        let local = LocalSpace::from(space.as_space().clone());
        let one = QPolynomial::constant(local.clone(), ctx.val(1));
        let variable = QPolynomial::variable(local.clone(), 0);
        let div_two = QPolynomial::variable(local.clone().add_division(2, ctx.int_vec([0, 1])), 1);
        let div_three =
            QPolynomial::variable(local.clone().add_division(3, ctx.int_vec([0, 1])), 1);
        let fraction = QPolynomial::constant(local.clone(), ctx.val_fraction(-1, 3));
        let positive = QPolynomial::constant(local.clone(), ctx.val_infty());
        let negative = QPolynomial::constant(local.clone(), ctx.val_neg_infty());
        let nan = QPolynomial::constant(local, ctx.val_nan());
        let elements = [
            &one, &variable, &div_two, &div_three, &one, &fraction, &positive, &negative,
        ];
        let reordered = [
            &negative, &div_three, &fraction, &one, &positive, &variable, &div_two, &one,
        ];
        let different = [
            &negative, &div_three, &fraction, &variable, &positive, &variable, &div_two, &one,
        ];
        let left = make_fold(FoldKind::Max, &space, &elements);
        let right = make_fold(FoldKind::Max, &space, &reordered);
        let changed = make_fold(FoldKind::Max, &space, &different);
        let list = make_fold(FoldKind::List, &space, &reordered);
        let empty1 = QPolynomialFold::empty(FoldKind::Min, space);
        let empty2 = QPolynomialFold::empty(FoldKind::Max, ctx.set_space(0, 2));
        let collapsed = left
            .clone()
            .add_piece(nan.clone())
            .add_piece(variable.clone());
        let rust = format!(
            "COEFFICIENT|{}\nSPECIAL|{},{},{},{},{},{}\nFOLD|{},{},{},{},{},{}\nNANFOLD|{},{},{},{}",
            u8::from(variable.coefficient(1).plain_is_equal(&one)),
            u8::from(nan.constant_value().is_some()),
            u8::from(nan.is_nan()),
            u8::from(positive.constant_value().is_some()),
            u8::from(positive.is_infinite()),
            u8::from(negative.constant_value().is_some()),
            u8::from(negative.is_negative_infinite()),
            u8::from(left.plain_is_equal(&right)),
            u8::from(left.plain_is_equal(&changed)),
            u8::from(left.plain_is_equal(&list)),
            u8::from(list.kind() == FoldKind::List),
            u8::from(empty1.plain_is_equal(&empty2)),
            u8::from(left.plain_is_equal(&empty1)),
            collapsed.len(),
            u8::from(collapsed.iter().next().unwrap().is_nan()),
            u8::from(collapsed.plain_is_equal(&collapsed)),
            left.len(),
        );
        assert_eq!(rust, c);
    });
}

#[test]
fn same_source_parameter_vertex_activity_domain_matches_fixture() {
    // The corresponding Rust fixture is checked by
    // derived::tests::vertex_and_cell_activity_domains_require_parameter_space.
    assert_eq!(run_oracle(&["PARAMVERTEX".into()]), "VERTEX|1\nCELL|1");
}

#[test]
fn same_source_derived_geometry_matches_rust_fixture() {
    // The crate-private constructors are exercised by
    // derived::tests::derived_geometry_matches_c_fixture.
    assert_eq!(
        run_oracle(&["DERIVED".into()]),
        include_str!("fixtures/derived_geometry.txt").trim_end(),
    );
}

#[test]
fn same_source_flow_defaults_and_results_match_rust_fixture() {
    let oracle = run_oracle(&["FLOW".into()]);
    let (defaults, rest) = oracle.split_once('\n').unwrap();
    let (override_order, results) = rest.split_once('\n').unwrap();
    Context::with(|ctx| {
        let parameters = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
        let space = ctx
            .map_space(1, 0, 1)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "p")
            .set_tuple_name(SpaceTuple::In, "Rmust")
            .set_tuple_name(SpaceTuple::Out, "A");
        let sink = UnionMap::empty(parameters.clone())
            .add_map(Map::universe(MapSpace::try_from_space(space).unwrap()));
        let access = isl::UnionAccessInfo::from_sink(sink);
        let schedule_is_empty = matches!(
            access.execution_order(),
            isl::ExecutionOrder::Schedule(schedule)
                if schedule.root().kind() == ScheduleNodeKind::Domain
                    && schedule.domain().plain_is_empty()
                    && schedule.domain().parameter_space() == &parameters
        );
        assert_eq!(
            defaults,
            format!(
                "DEFAULT|{},{},{},{}",
                u8::from(schedule_is_empty),
                u8::from(access.must_source().plain_is_empty()),
                u8::from(access.may_source().plain_is_empty()),
                u8::from(access.kill().plain_is_empty()),
            )
        );
        let configured = access.set_schedule_map(UnionMap::empty(parameters));
        assert_eq!(
            override_order,
            format!(
                "OVERRIDE|{}",
                u8::from(matches!(
                    configured.execution_order(),
                    isl::ExecutionOrder::ScheduleMap(_)
                ))
            )
        );
    });
    // The internal producer constructor is exercised by
    // flow_model::tests::flow_results_match_c_fixture.
    assert_eq!(results, include_str!("fixtures/union_flow.txt").trim_end());
}

#[test]
fn same_source_space_unit_and_tuple_builders_match_c() {
    fn base(ctx: &Context, kind: &str) -> Space {
        let parameters = ctx
            .params_space(2)
            .set_dim_name(SpaceDim::Param, 0, "p")
            .set_dim_name(SpaceDim::Param, 1, "q");
        if kind == "params" {
            return parameters;
        }
        let set = SetSpace::set_from_params(parameters)
            .into_space()
            .insert_dims(SpaceDim::Set, 0, 2)
            .set_tuple_name(SpaceTuple::Set, "Base")
            .set_dim_name(SpaceDim::Set, 0, "x")
            .set_dim_name(SpaceDim::Set, 1, "y");
        if kind == "set" {
            set
        } else {
            set.add_unnamed_tuple(1)
        }
    }

    assert_eq!(
        run_oracle(&["SPACETUPLE".into(), "unit".into()]),
        "SPACETUPLE|P|0"
    );
    Context::with(|ctx| {
        let unit = Space::unit(&ctx);
        assert!(unit.is_params());
        assert_eq!(unit.n_param(), 0);
        assert_eq!(unit.total_dim(), 0);

        for kind in ["params", "set"] {
            for named in [false, true] {
                for arity in [0_usize, 1, 3] {
                    let c = run_oracle(&[
                        "SPACETUPLE".into(),
                        kind.into(),
                        u8::from(named).to_string(),
                        arity.to_string(),
                    ]);
                    let base = base(&ctx, kind);
                    let result = if named {
                        base.add_named_tuple(ctx.id("Added"), arity)
                    } else {
                        base.add_unnamed_tuple(arity)
                    };
                    assert_eq!(
                        format!("SPACETUPLE|{}", render_space_tree(&result)),
                        c,
                        "kind={kind} named={named} arity={arity}"
                    );
                }
            }
        }

        let c = Command::new(oracle_binary())
            .args(["SPACETUPLE", "map", "0", "1"])
            .output()
            .expect("run invalid C tuple builder");
        assert!(!c.status.success());
        for named in [false, true] {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let map = base(&ctx, "map");
                if named {
                    map.add_named_tuple(ctx.id("Added"), 1)
                } else {
                    map.add_unnamed_tuple(1)
                }
            }));
            assert!(result.is_err());
        }
    });
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Dimension {
    Param,
    Input,
    Output,
}

impl Dimension {
    const ALL: [Self; 3] = [Self::Param, Self::Input, Self::Output];

    fn code(self) -> usize {
        match self {
            Self::Param => 0,
            Self::Input => 1,
            Self::Output => 2,
        }
    }

    fn space_dim(self) -> SpaceDim {
        match self {
            Self::Param => SpaceDim::Param,
            Self::Input => SpaceDim::In,
            Self::Output => SpaceDim::Out,
        }
    }

    fn map_dim(self) -> MapDim {
        match self {
            Self::Param => MapDim::Param,
            Self::Input => MapDim::In,
            Self::Output => MapDim::Out,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct SurgeryCase {
    operation: &'static str,
    destination: Dimension,
    destination_position: usize,
    source: Dimension,
    source_position: usize,
    count: usize,
}

fn named_map_space(ctx: &Context, parameters: usize, input: usize, output: usize) -> MapSpace {
    let mut space = ctx
        .map_space(parameters, input, output)
        .set_domain_tuple_name("D")
        .set_range_tuple_name("R");
    for (dimension, size, prefix) in [
        (MapDim::Param, parameters, "p"),
        (MapDim::In, input, "i"),
        (MapDim::Out, output, "o"),
    ] {
        for position in 0..size {
            space = space.set_dim_name(dimension, position, format!("{prefix}{position}"));
        }
    }
    space
}

fn canonical_space(space: &Space) -> String {
    fn name(value: Option<&str>) -> &str {
        value.unwrap_or("-")
    }
    fn dimensions(space: &Space, dimension: SpaceDim) -> String {
        let count = space.dim(dimension).expect("applicable map dimension");
        (0..count)
            .map(|position| {
                space
                    .dim_id(dimension, position)
                    .and_then(Id::name)
                    .unwrap_or("-")
            })
            .collect::<Vec<_>>()
            .join(",")
    }
    format!(
        "{},{},{}|{},{}|{}|{}|{}",
        space.n_param(),
        space.dim(SpaceDim::In).expect("map input"),
        space.dim(SpaceDim::Out).expect("map output"),
        name(space.tuple_name(SpaceTuple::In)),
        name(space.tuple_name(SpaceTuple::Out)),
        dimensions(space, SpaceDim::Param),
        dimensions(space, SpaceDim::In),
        dimensions(space, SpaceDim::Out),
    )
}

fn named_set_space(
    ctx: &Context,
    parameters: usize,
    dimensions: usize,
    tuple: &str,
    prefix: &str,
    parameter_style: usize,
) -> SetSpace {
    let mut space = ctx.set_space(parameters, dimensions).set_tuple_name(tuple);
    if parameter_style != 2 {
        for position in 0..parameters {
            let label = if parameter_style == 1 {
                parameters - 1 - position
            } else {
                position
            };
            space = space.set_dim_name(SetDim::Param, position, format!("p{label}"));
        }
    }
    for position in 0..dimensions {
        space = space.set_dim_name(SetDim::Set, position, format!("{prefix}{position}"));
    }
    space
}

#[test]
fn same_source_multi_from_range_matches_c() {
    for (parameters, first, second, parameter_style) in [
        (2_usize, 3_usize, None, 1_usize),
        (2, 0, None, 2),
        (1, 0, None, 0),
        (1, 2, Some(1_usize), 0),
        (0, 0, Some(2_usize), 0),
    ] {
        for kind in ["val", "id"] {
            let c = run_oracle(&[
                "MULTIFROM".into(),
                kind.into(),
                parameters.to_string(),
                first.to_string(),
                second.map_or_else(|| "-1".to_owned(), |value| value.to_string()),
                parameter_style.to_string(),
            ]);
            Context::with(|ctx| {
                let range = if let Some(second) = second {
                    named_set_space(&ctx, parameters, first, "B", "b", parameter_style).product(
                        named_set_space(&ctx, parameters, second, "C", "c", parameter_style),
                    )
                } else {
                    named_set_space(&ctx, parameters, first, "R", "r", parameter_style)
                };
                let n = range.as_space().dim(SpaceDim::Set).expect("set dimension");
                let rust = if kind == "val" {
                    let multi = MultiVal::new(
                        range,
                        (0..n)
                            .map(|position| ctx.val(i64::try_from(position + 1).expect("small")))
                            .collect(),
                    )
                    .from_range();
                    format!(
                        "MULTIFROM|val|{}|{}|{}",
                        u8::from(multi.range_is_wrapping()),
                        canonical_space(multi.space()),
                        multi
                            .iter()
                            .map(|value| value.to_i64().expect("integer").to_string())
                            .collect::<Vec<_>>()
                            .join(","),
                    )
                } else {
                    let multi = MultiId::new(
                        range,
                        (0..n)
                            .map(|position| ctx.id(format!("id{position}")))
                            .collect(),
                    )
                    .from_range();
                    format!(
                        "MULTIFROM|id|{}|{}|{}",
                        u8::from(multi.range_is_wrapping()),
                        canonical_space(multi.space()),
                        multi
                            .iter()
                            .map(|id| id.name().unwrap_or("-").to_owned())
                            .collect::<Vec<_>>()
                            .join(","),
                    )
                };
                assert_eq!(
                    rust, c,
                    "kind={kind} parameters={parameters} first={first} second={second:?} parameter_style={parameter_style}"
                );
            });
        }
    }
}

#[test]
fn same_source_vector_matrix_products_match_c() {
    const TWO_TO_200: &str = "1606938044258990275541962092341162602522202993782792835301376";
    const TWO_TO_400: &str = "2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376";

    for rows in 0_usize..=3 {
        for columns in 0_usize..=4 {
            let vector = (0..rows)
                .map(|position| i64::try_from(position).expect("small") * 3 - 2)
                .collect::<Vec<_>>();
            let matrix = (0..rows)
                .flat_map(|row| {
                    (0..columns).map(move |column| {
                        i64::try_from(row).expect("small") * 7
                            + i64::try_from(column).expect("small") * 5
                            - 9
                    })
                })
                .collect::<Vec<_>>();
            let mut arguments = vec![
                "VECPROD".to_owned(),
                rows.to_string(),
                rows.to_string(),
                columns.to_string(),
            ];
            arguments.extend(vector.iter().map(ToString::to_string));
            arguments.extend(matrix.iter().map(ToString::to_string));
            let c = run_oracle(&arguments);

            Context::with(|ctx| {
                let mut rust_matrix = IntMat::zero(&ctx, rows, columns);
                for row in 0..rows {
                    for column in 0..columns {
                        rust_matrix =
                            rust_matrix.set_element(row, column, matrix[row * columns + column]);
                    }
                }
                let product = ctx.int_vec(vector.clone()).mul_matrix(rust_matrix);
                let values = (0..product.len())
                    .map(|position| {
                        product
                            .element(position)
                            .to_i64()
                            .expect("generated products fit i64")
                            .to_string()
                    })
                    .collect::<Vec<_>>()
                    .join(",");
                assert_eq!(
                    format!("VECPROD|{}|{values}", product.len()),
                    c,
                    "rows={rows} columns={columns}"
                );
            });
        }
    }

    let invalid = run_oracle(&[
        "VECPROD".into(),
        "3".into(),
        "2".into(),
        "2".into(),
        "1".into(),
        "2".into(),
        "3".into(),
        "1".into(),
        "2".into(),
        "3".into(),
        "4".into(),
    ]);
    assert_eq!(invalid, "VECPROD|invalid");
    Context::with(|ctx| {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = ctx
                    .int_vec([1, 2, 3])
                    .mul_matrix(ctx.int_mat(vec![vec![1, 2], vec![3, 4]]));
            }))
            .is_err()
        );
    });
    assert_eq!(
        run_oracle(&[
            "VECPROD".into(),
            "1".into(),
            "1".into(),
            "1".into(),
            TWO_TO_200.into(),
            TWO_TO_200.into(),
        ]),
        format!("VECPROD|1|{TWO_TO_400}")
    );
    Context::with(|ctx| {
        let huge = ctx.val(200).pow2();
        let product = IntVec::zero(&ctx, 1)
            .set_element(0, huge.clone())
            .mul_matrix(IntMat::zero(&ctx, 1, 1).set_element(0, 0, huge));
        assert_eq!(product.element(0), ctx.val(400).pow2());
    });
}

#[test]
fn same_source_vector_and_matrix_moves_match_c() {
    Context::with(|ctx| {
        for size in 0..=6 {
            for count in 0..=size {
                for source in 0..=size - count {
                    for destination in 0..=size - count {
                        let c = run_oracle(&[
                            "VECMOVE".to_owned(),
                            size.to_string(),
                            destination.to_string(),
                            source.to_string(),
                            count.to_string(),
                        ]);
                        let vector =
                            ctx.int_vec((0..size).map(|value| i64::try_from(value).unwrap()));
                        let moved = vector.move_elements(destination, source..source + count);
                        let values = (0..moved.len())
                            .map(|position| moved.element(position).to_i64().unwrap().to_string())
                            .collect::<Vec<_>>()
                            .join(",");
                        assert_eq!(
                            format!("VECMOVE|{}|{values}", moved.len()),
                            c,
                            "size={size} destination={destination} source={source} count={count}"
                        );
                    }
                }
            }
        }

        for rows in [0, 2] {
            for columns in 0..=5 {
                for count in 0..=columns {
                    for source in 0..=columns - count {
                        for destination in 0..=columns - count {
                            let c = run_oracle(&[
                                "MATMOVE".to_owned(),
                                rows.to_string(),
                                columns.to_string(),
                                destination.to_string(),
                                source.to_string(),
                                count.to_string(),
                            ]);
                            let mut matrix = IntMat::zero(&ctx, rows, columns);
                            for row in 0..rows {
                                for column in 0..columns {
                                    matrix = matrix.set_element(
                                        row,
                                        column,
                                        i64::try_from(row * columns + column).unwrap(),
                                    );
                                }
                            }
                            let moved = matrix.move_cols(destination, source..source + count);
                            let moved_ref = &moved;
                            let values = (0..moved.rows())
                                .flat_map(|row| {
                                    (0..moved_ref.cols()).map(move |column| {
                                        moved_ref.element(row, column).to_i64().unwrap().to_string()
                                    })
                                })
                                .collect::<Vec<_>>()
                                .join(",");
                            assert_eq!(
                                format!("MATMOVE|{}|{}|{values}", moved.rows(), moved.cols()),
                                c,
                                "rows={rows} columns={columns} destination={destination} source={source} count={count}"
                            );
                        }
                    }
                }
            }
        }
    });
}

#[test]
fn same_source_rational_vector_ceiling_matches_c() {
    const TWO_TO_200: &str = "1606938044258990275541962092341162602522202993782792835301376";
    const TWO_TO_200_PLUS_ONE: &str =
        "1606938044258990275541962092341162602522202993782792835301377";

    let mut cases = vec![vec![0_i64], vec![-7_i64]];
    for denominator in [-5_i64, -2, -1, 1, 2, 5] {
        let mut values = vec![denominator];
        values.extend(-12_i64..=12);
        cases.push(values);
    }
    for values in cases {
        let mut arguments = vec!["VECCEIL".to_owned(), values.len().to_string()];
        arguments.extend(values.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);
        Context::with(|ctx| {
            let result = ctx.int_vec(values.clone()).ceil();
            let rendered = (0..result.len())
                .map(|position| {
                    result
                        .element(position)
                        .to_i64()
                        .expect("small ceiling")
                        .to_string()
                })
                .collect::<Vec<_>>()
                .join(",");
            assert_eq!(
                format!("VECCEIL|{}|{rendered}", result.len()),
                c,
                "values={values:?}"
            );
        });
    }
    let c = run_oracle(&[
        "VECCEIL".into(),
        "4".into(),
        TWO_TO_200.into(),
        TWO_TO_200_PLUS_ONE.into(),
        format!("-{TWO_TO_200_PLUS_ONE}"),
        "0".into(),
    ]);
    assert_eq!(c, "VECCEIL|4|1,2,-1,0");
    Context::with(|ctx| {
        let denominator = ctx.val(200).pow2();
        let numerator = denominator.clone() + ctx.val(1);
        let result = IntVec::zero(&ctx, 4)
            .set_element(0, denominator)
            .set_element(1, numerator.clone())
            .set_element(2, -numerator)
            .ceil();
        assert_eq!(result.element(0).to_i64(), Some(1));
        assert_eq!(result.element(1).to_i64(), Some(2));
        assert_eq!(result.element(2).to_i64(), Some(-1));
        assert_eq!(result.element(3).to_i64(), Some(0));
    });

    for rejected in [vec!["VECCEIL", "0"], vec!["VECCEIL", "2", "0", "1"]] {
        let output = Command::new(oracle_binary())
            .args(&rejected)
            .output()
            .expect("run rejected C ceiling case");
        assert!(
            !output.status.success(),
            "C unexpectedly accepted {rejected:?}"
        );
    }
    Context::with(|ctx| {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = IntVec::zero(&ctx, 0).ceil();
            }))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = ctx.int_vec([0, 1]).ceil();
            }))
            .is_err()
        );
    });
}

#[test]
fn same_source_vector_scaling_and_affine_extension_match_c() {
    for factor in [-5_i64, -2, -1, 1, 2, 5] {
        for base in [vec![], vec![0, 0, 0], vec![-6, 0, 9], vec![3, -4, 7, -8]] {
            let values = base.iter().map(|value| value * factor).collect::<Vec<_>>();
            let mut arguments = vec![
                "VECEXACT".to_owned(),
                values.len().to_string(),
                factor.to_string(),
            ];
            arguments.extend(values.iter().map(ToString::to_string));
            let c = run_oracle(&arguments);
            Context::with(|ctx| {
                fn render(vector: &isl::IntVec) -> String {
                    let values = (0..vector.len())
                        .map(|position| {
                            vector
                                .element(position)
                                .to_i64()
                                .expect("small exact vector value")
                                .to_string()
                        })
                        .collect::<Vec<_>>()
                        .join(",");
                    format!("{}|{values}", vector.len())
                }

                let vector = ctx.int_vec(values.clone());
                let scaled = vector.clone().scale(factor);
                let down = vector.clone().scale_down(factor);
                let affine = vector.clone().linear_to_affine();
                assert_eq!(
                    format!(
                        "VECEXACT|{}|{}|{}|{}",
                        usize::from(vector.is_zero()),
                        render(&scaled),
                        render(&down),
                        render(&affine)
                    ),
                    c,
                    "factor={factor}, values={values:?}"
                );
            });
        }
    }
}

#[test]
fn same_source_matrix_row_negation_and_scaled_identity_match_c() {
    let cases = [
        (0_usize, 0_usize, None, vec![]),
        (0, 3, None, vec![]),
        (1, 0, Some(0), vec![]),
        (1, 1, Some(0), vec![0]),
        (1, 1, Some(0), vec![4]),
        (2, 2, Some(0), vec![3, 0, 0, 3]),
        (2, 2, Some(1), vec![0, 0, 0, 0]),
        (2, 2, Some(1), vec![3, 0, 0, -3]),
        (2, 2, Some(0), vec![3, 1, 0, 3]),
        (2, 3, Some(1), vec![1, 2, 3, 4, 5, 6]),
    ];
    for (rows, columns, row, values) in cases {
        let mut arguments = vec![
            "MATEXACT".to_owned(),
            rows.to_string(),
            columns.to_string(),
            row.map_or_else(|| "-1".to_owned(), |row| row.to_string()),
        ];
        arguments.extend(values.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);
        Context::with(|ctx| {
            let mut matrix = IntMat::zero(&ctx, rows, columns);
            for (index, value) in values.iter().copied().enumerate() {
                matrix = matrix.set_element(index / columns, index % columns, value);
            }
            let scaled_identity = matrix.is_scaled_identity();
            let result = row.map_or_else(|| matrix.clone(), |row| matrix.clone().negate_row(row));
            let mut rendered_values = Vec::with_capacity(result.rows() * result.cols());
            for row in 0..result.rows() {
                for column in 0..result.cols() {
                    rendered_values.push(
                        result
                            .element(row, column)
                            .to_i64()
                            .expect("small exact matrix value")
                            .to_string(),
                    );
                }
            }
            let rendered = rendered_values.join(",");
            assert_eq!(
                format!(
                    "MATEXACT|{}|{}|{}|{rendered}",
                    usize::from(scaled_identity),
                    result.rows(),
                    result.cols()
                ),
                c,
                "rows={rows}, columns={columns}, row={row:?}, values={values:?}"
            );
        });
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn same_source_matrix_normalization_matches_c() {
    const SCALE: &str = "1606938044258990275541962092341162602522202993782792835301376";
    const TWICE_SCALE: &str = "3213876088517980551083924184682325205044405987565585670602752";
    const THRICE_SCALE: &str = "4820814132776970826625886277023487807566608981348378505904128";

    fn compare(kind: &str, selected_row: usize, rows: usize, columns: usize, data: &[i64]) {
        let mut arguments = vec![
            "MATNORM".to_owned(),
            kind.to_owned(),
            if kind == "row" {
                selected_row.to_string()
            } else {
                "-1".to_owned()
            },
            rows.to_string(),
            columns.to_string(),
        ];
        arguments.extend(data.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);
        Context::with(|ctx| {
            let mut matrix = IntMat::zero(&ctx, rows, columns);
            for row in 0..rows {
                for column in 0..columns {
                    matrix = matrix.set_element(row, column, data[row * columns + column]);
                }
            }
            let matrix = if kind == "row" {
                matrix.normalize_row(selected_row)
            } else {
                matrix.normalize()
            };
            let mut rendered = Vec::with_capacity(matrix.rows() * matrix.cols());
            for row in 0..matrix.rows() {
                for column in 0..matrix.cols() {
                    rendered.push(
                        matrix
                            .element(row, column)
                            .to_i64()
                            .expect("small normalized value")
                            .to_string(),
                    );
                }
            }
            let rendered = rendered.join(",");
            assert_eq!(
                format!("MATNORM|{}|{}|{rendered}", matrix.rows(), matrix.cols()),
                c,
                "kind={kind} selected_row={selected_row} rows={rows} columns={columns} data={data:?}"
            );
        });
    }

    compare("all", 0, 2, 2, &[-2, -4, 3, 6]);
    compare("row", 0, 2, 2, &[-2, -4, 3, 6]);
    compare("row", 1, 2, 2, &[-2, -4, 3, 6]);
    compare("all", 0, 0, 3, &[]);
    compare("all", 0, 2, 0, &[]);
    compare("row", 0, 2, 2, &[0, 0, 6, -9]);
    for rows in 1_usize..=3 {
        for columns in 1_usize..=4 {
            let scale = i64::try_from(1 + (rows + columns) % 3).expect("small");
            let data = (0..rows * columns)
                .map(|position| (i64::try_from(position).expect("small") * 6 - 7) * scale)
                .collect::<Vec<_>>();
            compare("all", 0, rows, columns, &data);
            for row in 0..rows {
                compare("row", row, rows, columns, &data);
            }
        }
    }
    assert_eq!(
        run_oracle(&[
            "MATNORM".into(),
            "all".into(),
            "-1".into(),
            "2".into(),
            "2".into(),
            format!("-{SCALE}"),
            format!("-{TWICE_SCALE}"),
            THRICE_SCALE.into(),
            "0".into(),
        ]),
        "MATNORM|2|2|-1,-2,3,0"
    );
    assert_eq!(
        run_oracle(&[
            "MATNORM".into(),
            "row".into(),
            "0".into(),
            "2".into(),
            "2".into(),
            format!("-{SCALE}"),
            format!("-{TWICE_SCALE}"),
            THRICE_SCALE.into(),
            "0".into(),
        ]),
        format!("MATNORM|2|2|-1,-2,{THRICE_SCALE},0")
    );
    Context::with(|ctx| {
        let scale = ctx.val(200).pow2();
        let matrix = IntMat::zero(&ctx, 2, 2)
            .set_element(0, 0, -scale.clone())
            .set_element(0, 1, -(scale.clone() + scale.clone()))
            .set_element(1, 0, scale.clone() + scale.clone() + scale)
            .normalize();
        assert_eq!(matrix.element(0, 0).to_i64(), Some(-1));
        assert_eq!(matrix.element(0, 1).to_i64(), Some(-2));
        assert_eq!(matrix.element(1, 0).to_i64(), Some(3));
        assert_eq!(matrix.element(1, 1).to_i64(), Some(0));
    });

    let output = Command::new(oracle_binary())
        .args(["MATNORM", "all", "-1", "2", "2", "0", "0", "0", "0"])
        .output()
        .expect("run rejected all-zero C normalization");
    assert!(!output.status.success());
    Context::with(|ctx| {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = IntMat::zero(&ctx, 2, 2).normalize();
            }))
            .is_err()
        );
    });
}
#[test]
#[allow(clippy::too_many_lines)]
fn same_source_affine_matrix_transforms_match_c() {
    const SCALE: &str = "1606938044258990275541962092341162602522202993782792835301376";
    const TWICE_SCALE: &str = "3213876088517980551083924184682325205044405987565585670602752";
    const THRICE_SCALE: &str = "4820814132776970826625886277023487807566608981348378505904128";

    fn render(matrix: &isl::IntMat) -> String {
        let mut values = Vec::with_capacity(matrix.rows() * matrix.cols());
        for row in 0..matrix.rows() {
            for column in 0..matrix.cols() {
                values.push(
                    matrix
                        .element(row, column)
                        .to_i64()
                        .expect("small transform value")
                        .to_string(),
                );
            }
        }
        format!(
            "MATTRANS|{}|{}|{}",
            matrix.rows(),
            matrix.cols(),
            values.join(",")
        )
    }

    fn compare_linear(rows: usize, columns: usize, data: &[i64]) {
        let mut arguments = vec![
            "MATTRANS".to_owned(),
            "lin".to_owned(),
            rows.to_string(),
            columns.to_string(),
        ];
        arguments.extend(data.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);
        Context::with(|ctx| {
            let mut linear = IntMat::zero(&ctx, rows, columns);
            for row in 0..rows {
                for column in 0..columns {
                    linear = linear.set_element(row, column, data[row * columns + column]);
                }
            }
            let affine = linear.clone().linear_to_affine();
            assert_eq!(render(&affine), c, "linear {rows}x{columns} {data:?}");

            let mut inverse_arguments = vec![
                "MATTRANS".to_owned(),
                "aff".to_owned(),
                affine.rows().to_string(),
                affine.cols().to_string(),
            ];
            for row in 0..affine.rows() {
                for column in 0..affine.cols() {
                    inverse_arguments.push(
                        affine
                            .element(row, column)
                            .to_i64()
                            .expect("small affine value")
                            .to_string(),
                    );
                }
            }
            let c_inverse = run_oracle(&inverse_arguments);
            let inverse = affine.affine_to_linear();
            assert_eq!(render(&inverse), c_inverse);
            assert!(inverse.is_equal(&linear));
        });
    }

    fn compare_direct(
        rows: usize,
        left_columns: usize,
        left: &[i64],
        right_columns: usize,
        right: &[i64],
    ) {
        let mut arguments = vec![
            "MATTRANS".to_owned(),
            "direct".to_owned(),
            rows.to_string(),
            left_columns.to_string(),
        ];
        arguments.extend(left.iter().map(ToString::to_string));
        arguments.push(rows.to_string());
        arguments.push(right_columns.to_string());
        arguments.extend(right.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);
        Context::with(|ctx| {
            let mut left_matrix = IntMat::zero(&ctx, rows, left_columns);
            let mut right_matrix = IntMat::zero(&ctx, rows, right_columns);
            for row in 0..rows {
                for column in 0..left_columns {
                    left_matrix =
                        left_matrix.set_element(row, column, left[row * left_columns + column]);
                }
                for column in 0..right_columns {
                    right_matrix =
                        right_matrix.set_element(row, column, right[row * right_columns + column]);
                }
            }
            let result = left_matrix.affine_direct_sum(right_matrix);
            assert_eq!(
                render(&result),
                c,
                "direct rows={rows} left_columns={left_columns} right_columns={right_columns}"
            );
        });
    }

    compare_linear(2, 3, &[1, 2, 3, 4, 5, 6]);
    compare_linear(0, 3, &[]);
    compare_linear(2, 0, &[]);
    for rows in 0_usize..=3 {
        for columns in 0_usize..=4 {
            let data = (0..rows * columns)
                .map(|position| i64::try_from(position).expect("small") * 5 - 11)
                .collect::<Vec<_>>();
            compare_linear(rows, columns, &data);
        }
    }

    compare_direct(2, 2, &[2, 0, 3, 4], 3, &[3, 0, 0, 5, 6, 7]);
    for rows in 1_usize..=3 {
        for left_columns in 1_usize..=3 {
            for right_columns in 1_usize..=3 {
                let mut left = vec![0_i64; rows * left_columns];
                let mut right = vec![0_i64; rows * right_columns];
                left[0] = if (rows + left_columns) % 2 == 0 {
                    -6
                } else {
                    4
                };
                right[0] = if (rows + right_columns) % 2 == 0 {
                    9
                } else {
                    -3
                };
                for row in 1..rows {
                    for column in 0..left_columns {
                        left[row * left_columns + column] =
                            i64::try_from(row * 7 + column * 3).expect("small") - 13;
                    }
                    for column in 0..right_columns {
                        right[row * right_columns + column] =
                            i64::try_from(row * 5 + column * 4).expect("small") - 9;
                    }
                }
                compare_direct(rows, left_columns, &left, right_columns, &right);
            }
        }
    }
    assert_eq!(
        run_oracle(&[
            "MATTRANS".into(),
            "lin".into(),
            "1".into(),
            "2".into(),
            format!("-{SCALE}"),
            TWICE_SCALE.into(),
        ]),
        format!("MATTRANS|2|3|1,0,0,0,-{SCALE},{TWICE_SCALE}")
    );
    assert_eq!(
        run_oracle(&[
            "MATTRANS".into(),
            "direct".into(),
            "2".into(),
            "2".into(),
            SCALE.into(),
            "0".into(),
            SCALE.into(),
            format!("-{SCALE}"),
            "2".into(),
            "2".into(),
            TWICE_SCALE.into(),
            "0".into(),
            SCALE.into(),
            THRICE_SCALE.into(),
        ]),
        format!("MATTRANS|2|3|{TWICE_SCALE},0,0,{THRICE_SCALE},-{TWICE_SCALE},{THRICE_SCALE}")
    );

    let invalid_cases = [
        vec![
            "MATTRANS", "direct", "2", "2", "2", "1", "3", "4", "2", "2", "3", "0", "5", "6",
        ],
        vec!["MATTRANS", "direct", "0", "1", "0", "1"],
        vec![
            "MATTRANS", "direct", "2", "2", "2", "0", "3", "4", "3", "2", "3", "0", "5", "6", "7",
            "8",
        ],
    ];
    for arguments in invalid_cases {
        assert_eq!(
            run_oracle(
                &arguments
                    .iter()
                    .map(|s| (*s).to_owned())
                    .collect::<Vec<_>>()
            ),
            "MATTRANS|invalid"
        );
    }
    let zero_denominator = Command::new(oracle_binary())
        .args(["MATTRANS", "direct", "1", "1", "0", "1", "1", "1"])
        .output()
        .expect("run zero-denominator affine direct sum");
    assert!(!zero_denominator.status.success());
    Context::with(|ctx| {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = ctx
                    .int_mat(vec![vec![0]])
                    .affine_direct_sum(ctx.int_mat(vec![vec![1]]));
            }))
            .is_err()
        );
    });
}

#[test]
fn same_source_matrix_row_concatenation_matches_c() {
    fn compare(top_rows: usize, bottom_rows: usize, columns: usize, top: &[i64], bottom: &[i64]) {
        let mut arguments = vec![
            "MATCONCAT".to_owned(),
            top_rows.to_string(),
            columns.to_string(),
        ];
        arguments.extend(top.iter().map(ToString::to_string));
        arguments.push(bottom_rows.to_string());
        arguments.push(columns.to_string());
        arguments.extend(bottom.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);
        Context::with(|ctx| {
            let mut top_matrix = IntMat::zero(&ctx, top_rows, columns);
            let mut bottom_matrix = IntMat::zero(&ctx, bottom_rows, columns);
            for row in 0..top_rows {
                for column in 0..columns {
                    top_matrix = top_matrix.set_element(row, column, top[row * columns + column]);
                }
            }
            for row in 0..bottom_rows {
                for column in 0..columns {
                    bottom_matrix =
                        bottom_matrix.set_element(row, column, bottom[row * columns + column]);
                }
            }
            let result = top_matrix.concat_rows(bottom_matrix);
            let mut rendered = Vec::with_capacity(result.rows() * result.cols());
            for row in 0..result.rows() {
                for column in 0..result.cols() {
                    rendered.push(
                        result
                            .element(row, column)
                            .to_i64()
                            .expect("small concatenation value")
                            .to_string(),
                    );
                }
            }
            assert_eq!(
                format!(
                    "MATCONCAT|{}|{}|{}",
                    result.rows(),
                    result.cols(),
                    rendered.join(",")
                ),
                c,
                "top_rows={top_rows} bottom_rows={bottom_rows} columns={columns}"
            );
        });
    }

    for columns in 0_usize..=3 {
        for top_rows in 0_usize..=3 {
            for bottom_rows in 0_usize..=3 {
                let top = (0..top_rows * columns)
                    .map(|position| i64::try_from(position).expect("small") * 3 - 7)
                    .collect::<Vec<_>>();
                let bottom = (0..bottom_rows * columns)
                    .map(|position| 11 - i64::try_from(position).expect("small") * 5)
                    .collect::<Vec<_>>();
                compare(top_rows, bottom_rows, columns, &top, &bottom);
            }
        }
    }

    let invalid = run_oracle(&[
        "MATCONCAT".into(),
        "2".into(),
        "0".into(),
        "3".into(),
        "1".into(),
        "0".into(),
        "0".into(),
        "0".into(),
    ]);
    assert_eq!(invalid, "MATCONCAT|invalid");
    Context::with(|ctx| {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = IntMat::zero(&ctx, 2, 0).concat_rows(IntMat::zero(&ctx, 3, 1));
            }))
            .is_err()
        );
    });
}

#[test]
#[allow(clippy::too_many_lines)]
fn same_source_row_basis_operations_match_c() {
    const SCALE: &str = "1606938044258990275541962092341162602522202993782792835301376";

    fn render(matrix: &isl::IntMat) -> String {
        let mut values = Vec::with_capacity(matrix.rows() * matrix.cols());
        for row in 0..matrix.rows() {
            for column in 0..matrix.cols() {
                values.push(
                    matrix
                        .element(row, column)
                        .to_i64()
                        .expect("small basis value")
                        .to_string(),
                );
            }
        }
        format!(
            "MATBASIS|{}|{}|{}",
            matrix.rows(),
            matrix.cols(),
            values.join(",")
        )
    }

    fn matrix(ctx: &Context, rows: usize, columns: usize, data: &[i64]) -> isl::IntMat {
        let mut matrix = IntMat::zero(ctx, rows, columns);
        for row in 0..rows {
            for column in 0..columns {
                matrix = matrix.set_element(row, column, data[row * columns + column]);
            }
        }
        matrix
    }

    fn compare_basis(rows: usize, columns: usize, data: &[i64]) {
        let mut arguments = vec![
            "MATBASIS".to_owned(),
            "basis".to_owned(),
            rows.to_string(),
            columns.to_string(),
        ];
        arguments.extend(data.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);
        Context::with(|ctx| {
            let rust = matrix(&ctx, rows, columns, data).row_basis();
            assert_eq!(
                render(&rust),
                c,
                "basis rows={rows} columns={columns} data={data:?}"
            );
        });
    }

    fn compare_extension(
        basis_rows: usize,
        candidate_rows: usize,
        columns: usize,
        basis: &[i64],
        candidates: &[i64],
    ) {
        let mut arguments = vec![
            "MATBASIS".to_owned(),
            "extension".to_owned(),
            basis_rows.to_string(),
            columns.to_string(),
        ];
        arguments.extend(basis.iter().map(ToString::to_string));
        arguments.push(candidate_rows.to_string());
        arguments.push(columns.to_string());
        arguments.extend(candidates.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);
        Context::with(|ctx| {
            let rust = matrix(&ctx, candidate_rows, columns, candidates)
                .row_basis_extension(matrix(&ctx, basis_rows, columns, basis));
            assert_eq!(
                render(&rust),
                c,
                "extension basis_rows={basis_rows} candidate_rows={candidate_rows} columns={columns}"
            );
        });
    }

    compare_basis(2, 2, &[2, 0, 1, 0]);
    compare_basis(3, 2, &[-2, 0, -4, 0, 0, 0]);
    compare_basis(4, 3, &[2, 4, 6, 2, 4, 6, 0, 0, 0, -1, -2, -3]);
    compare_basis(0, 3, &[]);
    compare_basis(3, 0, &[]);
    for rows in 0_usize..=4 {
        for columns in 0_usize..=4 {
            for seed in 0_usize..3 {
                let data = (0..rows * columns)
                    .map(|position| {
                        let row = position / columns.max(1);
                        let column = position % columns.max(1);
                        if (row + column + seed) % 5 == 0 {
                            0
                        } else {
                            (i64::try_from((row * 7 + column * 3 + seed) % 9).expect("small") - 4)
                                * 2
                        }
                    })
                    .collect::<Vec<_>>();
                compare_basis(rows, columns, &data);
            }
        }
    }

    compare_extension(1, 1, 2, &[1, 0], &[0, 1]);
    compare_extension(1, 2, 2, &[1, 0], &[2, 0, 3, 0]);
    for columns in 0_usize..=3 {
        for basis_rows in 0_usize..=2 {
            for candidate_rows in 0_usize..=3 {
                let basis = (0..basis_rows * columns)
                    .map(|position| {
                        i64::try_from((position * 5 + basis_rows) % 7).expect("small") - 3
                    })
                    .collect::<Vec<_>>();
                let candidates = (0..candidate_rows * columns)
                    .map(|position| {
                        4 - i64::try_from((position * 3 + candidate_rows) % 9).expect("small")
                    })
                    .collect::<Vec<_>>();
                compare_extension(basis_rows, candidate_rows, columns, &basis, &candidates);
            }
        }
    }
    assert_eq!(
        run_oracle(&[
            "MATBASIS".into(),
            "basis".into(),
            "2".into(),
            "2".into(),
            SCALE.into(),
            "0".into(),
            "1".into(),
            "0".into(),
        ]),
        "MATBASIS|1|2|1,0"
    );
    assert_eq!(
        run_oracle(&[
            "MATBASIS".into(),
            "extension".into(),
            "1".into(),
            "2".into(),
            SCALE.into(),
            "0".into(),
            "1".into(),
            "2".into(),
            "0".into(),
            SCALE.into(),
        ]),
        "MATBASIS|1|2|0,1"
    );
    Context::with(|ctx| {
        let scale = ctx.val(200).pow2();
        let basis = IntMat::zero(&ctx, 2, 2)
            .set_element(0, 0, scale.clone())
            .set_element(1, 0, 1)
            .row_basis();
        assert_eq!(basis.element(0, 0).to_i64(), Some(1));
        let extension = IntMat::zero(&ctx, 1, 2)
            .set_element(0, 1, scale.clone())
            .row_basis_extension(IntMat::zero(&ctx, 1, 2).set_element(0, 0, scale));
        assert_eq!(extension.element(0, 0).to_i64(), Some(0));
        assert_eq!(extension.element(0, 1).to_i64(), Some(1));
    });

    let invalid = run_oracle(&[
        "MATBASIS".into(),
        "extension".into(),
        "1".into(),
        "2".into(),
        "1".into(),
        "0".into(),
        "1".into(),
        "3".into(),
        "0".into(),
        "1".into(),
        "2".into(),
    ]);
    assert_eq!(invalid, "MATBASIS|invalid");
    Context::with(|ctx| {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = ctx
                    .int_mat(vec![vec![0, 1, 2]])
                    .row_basis_extension(ctx.int_mat(vec![vec![1, 0]]));
            }))
            .is_err()
        );
    });
}

fn apply_space(mut space: Space, case: SurgeryCase) -> Space {
    let destination = case.destination.space_dim();
    let source = case.source.space_dim();
    space = match case.operation {
        "N" => space,
        "I" => space.insert_dims(destination, case.destination_position, case.count),
        "D" => space.drop_dims(destination, case.destination_position, case.count),
        "X" => space
            .insert_dims(destination, case.destination_position, case.count)
            .drop_dims(destination, case.destination_position, case.count),
        "M" => space.move_dims(
            destination,
            case.destination_position,
            source,
            case.source_position,
            case.count,
        ),
        _ => panic!("unknown surgery operation"),
    };
    space
}

fn basic_map_with_constant(
    ctx: &Context,
    parameters: usize,
    input: usize,
    output: usize,
    constant: i64,
) -> BasicMap {
    let local = LocalSpace::from(named_map_space(ctx, parameters, input, output));
    let coefficients = std::iter::once(constant)
        .chain(
            (0..parameters)
                .map(|position| 101 + i64::try_from(position).expect("parameter count fits i64")),
        )
        .chain(
            (0..input).map(|position| 201 + i64::try_from(position).expect("input count fits i64")),
        )
        .chain(
            (0..output)
                .map(|position| 301 + i64::try_from(position).expect("output count fits i64")),
        );
    let constraint = Constraint::equality(local.clone(), ctx.int_vec(coefficients));
    BasicMap::from_constraints(local, vec![constraint])
}

fn basic_map(ctx: &Context, parameters: usize, input: usize, output: usize) -> BasicMap {
    basic_map_with_constant(ctx, parameters, input, output, 7)
}

fn insert_basic_map(
    basic: BasicMap,
    dimension: Dimension,
    position: usize,
    count: usize,
) -> BasicMap {
    match dimension {
        Dimension::Param => basic.insert_params(position, count),
        Dimension::Input => basic.insert_domain_dims(position, count),
        Dimension::Output => basic.insert_range_dims(position, count),
    }
}

fn remove_basic_map(
    basic: BasicMap,
    dimension: Dimension,
    position: usize,
    count: usize,
) -> BasicMap {
    match dimension {
        Dimension::Param => basic.remove_params(position..position + count),
        Dimension::Input => basic.remove_domain_dims(position..position + count),
        Dimension::Output => basic.remove_range_dims(position..position + count),
    }
}

fn apply_basic_map(basic: BasicMap, case: SurgeryCase) -> BasicMap {
    match case.operation {
        "N" => basic,
        "I" => insert_basic_map(
            basic,
            case.destination,
            case.destination_position,
            case.count,
        ),
        "D" => remove_basic_map(
            basic,
            case.destination,
            case.destination_position,
            case.count,
        ),
        "X" => {
            let inserted = insert_basic_map(
                basic,
                case.destination,
                case.destination_position,
                case.count,
            );
            remove_basic_map(
                inserted,
                case.destination,
                case.destination_position,
                case.count,
            )
        }
        "M" => basic.move_dims(
            (case.destination.map_dim(), case.destination_position),
            (case.source.map_dim(), case.source_position),
            case.count,
        ),
        _ => panic!("unknown surgery operation"),
    }
}

fn canonical_basic_map(basic: &BasicMap) -> String {
    let constraint = basic
        .constraints()
        .into_iter()
        .next()
        .expect("one equality");
    let coefficients = constraint.coefficients();
    let row = (0..coefficients.len())
        .map(|position| {
            format!(
                "{}/1",
                coefficients
                    .element(position)
                    .to_i64()
                    .expect("generated integer coefficient")
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    format!("{}|E:{row}", canonical_space(basic.space()))
}

fn oracle_surgery_arguments(
    mode: &str,
    parameters: usize,
    input: usize,
    output: usize,
    case: SurgeryCase,
) -> Vec<String> {
    [
        mode.to_owned(),
        parameters.to_string(),
        input.to_string(),
        output.to_string(),
        case.operation.to_owned(),
        case.destination.code().to_string(),
        case.destination_position.to_string(),
        case.source.code().to_string(),
        case.source_position.to_string(),
        case.count.to_string(),
    ]
    .into_iter()
    .collect()
}

fn surgery_cases() -> Vec<SurgeryCase> {
    let mut cases = vec![SurgeryCase {
        operation: "N",
        destination: Dimension::Param,
        destination_position: 0,
        source: Dimension::Param,
        source_position: 0,
        count: 0,
    }];
    for dimension in Dimension::ALL {
        for position in [0, 1, 3] {
            cases.push(SurgeryCase {
                operation: "I",
                destination: dimension,
                destination_position: position,
                source: dimension,
                source_position: 0,
                count: 1,
            });
            cases.push(SurgeryCase {
                operation: "X",
                destination: dimension,
                destination_position: position,
                source: dimension,
                source_position: 0,
                count: 1,
            });
        }
        for position in [0, 1, 2] {
            cases.push(SurgeryCase {
                operation: "D",
                destination: dimension,
                destination_position: position,
                source: dimension,
                source_position: 0,
                count: 1,
            });
        }
        cases.push(SurgeryCase {
            operation: "I",
            destination: dimension,
            destination_position: 3,
            source: dimension,
            source_position: 0,
            count: 0,
        });
        cases.push(SurgeryCase {
            operation: "M",
            destination: dimension,
            destination_position: 1,
            source: dimension,
            source_position: 1,
            count: 1,
        });
    }
    for source in Dimension::ALL {
        for destination in Dimension::ALL {
            if destination == source {
                continue;
            }
            cases.push(SurgeryCase {
                operation: "M",
                destination,
                destination_position: 99,
                source,
                source_position: 99,
                count: 0,
            });
            for count in 1..=3 {
                for source_position in 0..=3 - count {
                    for destination_position in 0..=3 {
                        cases.push(SurgeryCase {
                            operation: "M",
                            destination,
                            destination_position,
                            source,
                            source_position,
                            count,
                        });
                    }
                }
            }
        }
    }
    cases
}

#[test]
#[allow(clippy::too_many_lines)]
fn same_source_flatten_tuple_metadata_matches_c() {
    fn named_map(ctx: &Context, parameters: usize, input: usize, output: usize) -> MapSpace {
        named_map_space(ctx, parameters, input, output)
    }

    fn rename_set(set: SetSpace, name: &str) -> SetSpace {
        set.set_tuple_name(name)
    }

    fn rename_map(map: MapSpace, domain: &str, range: &str) -> MapSpace {
        map.set_domain_tuple_name(domain)
            .set_range_tuple_name(range)
    }

    fn build(ctx: &Context, kind: usize) -> Space {
        match kind {
            0 => rename_set(named_map(ctx, 1, 1, 2).wrap(), "Wrapped").into_space(),
            1 => {
                let inner = named_map(ctx, 1, 1, 2);
                let range = rename_set(inner.clone().range(), "OuterRange");
                let domain = rename_set(inner.wrap(), "OuterDomain");
                MapSpace::from_domain_and_range(domain, range).into_space()
            }
            2 => {
                let inner = named_map(ctx, 1, 2, 1);
                let domain = rename_set(inner.clone().domain(), "OuterDomain");
                let range = rename_set(inner.wrap(), "OuterRange");
                MapSpace::from_domain_and_range(domain, range).into_space()
            }
            3 => {
                let inner = named_map(ctx, 2, 1, 1);
                let domain = rename_set(inner.clone().wrap(), "DomainWrap");
                let range = rename_set(inner.wrap(), "RangeWrap");
                MapSpace::from_domain_and_range(domain, range).into_space()
            }
            4 => rename_set(named_map(ctx, 0, 0, 0).wrap(), "ZeroWrap").into_space(),
            5 => {
                let inner = named_map(ctx, 1, 1, 1);
                let range = inner.clone().range();
                let domain = inner.wrap();
                rename_set(
                    rename_map(
                        MapSpace::from_domain_and_range(domain, range),
                        "MidDomain",
                        "MidRange",
                    )
                    .wrap(),
                    "TopWrap",
                )
                .into_space()
            }
            6 => ctx
                .set_space(1, 2)
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "PlainSet")
                .set_dim_name(SpaceDim::Param, 0, "p0")
                .set_dim_name(SpaceDim::Set, 0, "s0")
                .set_dim_name(SpaceDim::Set, 1, "s1"),
            7 => named_map_space(ctx, 1, 2, 3).into_space(),
            _ => unreachable!("known flatten fixture"),
        }
    }

    fn flatten(space: Space, operation: &str) -> Space {
        match operation {
            "set" if space.is_set() => SetSpace::try_from_space(space)
                .expect("set")
                .flatten()
                .into_space(),
            "set" | "both" => MapSpace::try_from_space(space)
                .expect("map")
                .flatten_domain()
                .flatten_range()
                .into_space(),
            "domain" => MapSpace::try_from_space(space)
                .expect("map")
                .flatten_domain()
                .into_space(),
            "range" => MapSpace::try_from_space(space)
                .expect("map")
                .flatten_range()
                .into_space(),
            _ => unreachable!("known flatten operation"),
        }
    }

    let cases = [
        ("set", 0_usize),
        ("domain", 1),
        ("range", 1),
        ("domain", 2),
        ("range", 2),
        ("domain", 3),
        ("range", 3),
        ("both", 3),
        ("set", 3),
        ("set", 4),
        ("set", 5),
        ("set", 6),
        ("domain", 7),
        ("range", 7),
        ("both", 7),
    ];

    for (operation, kind) in cases {
        let c = run_oracle(&["SPACEFLAT".into(), operation.into(), kind.to_string()]);
        Context::with(|ctx| {
            let rust = flatten(build(&ctx, kind), operation);
            assert_eq!(
                format!("SPACEFLAT|{}", render_space_tree(&rust)),
                c,
                "kind={kind} operation={operation}",
            );
        });
    }
}

fn transform_set(
    ctx: &Context,
    parameters: usize,
    dimensions: usize,
    tuple: &str,
    prefix: &str,
) -> SetSpace {
    let mut space = ctx.set_space(parameters, dimensions).set_tuple_name(tuple);
    for position in 0..parameters {
        space = space.set_dim_name(SetDim::Param, position, format!("p{position}"));
    }
    for position in 0..dimensions {
        space = space.set_dim_name(SetDim::Set, position, format!("{prefix}{position}"));
    }
    space
}

fn transform_fixture(ctx: &Context, kind: usize) -> Space {
    let rename_set = |set: SetSpace, name: &str| set.set_tuple_name(name);
    match kind {
        0 => named_map_space(ctx, 1, 1, 2)
            .wrap()
            .into_space()
            .set_tuple_name(SpaceTuple::Set, "Wrapped"),
        1 => {
            let inner = named_map_space(ctx, 1, 1, 2);
            let range = rename_set(inner.clone().range(), "OuterRange");
            let domain = rename_set(inner.wrap(), "OuterDomain");
            MapSpace::from_domain_and_range(domain, range).into_space()
        }
        2 => {
            let inner = named_map_space(ctx, 1, 2, 1);
            let domain = rename_set(inner.clone().domain(), "OuterDomain");
            let range = rename_set(inner.wrap(), "OuterRange");
            MapSpace::from_domain_and_range(domain, range).into_space()
        }
        3 => {
            let inner = named_map_space(ctx, 2, 1, 1);
            let domain = rename_set(inner.clone().wrap(), "DomainWrap");
            let range = rename_set(inner.wrap(), "RangeWrap");
            MapSpace::from_domain_and_range(domain, range).into_space()
        }
        4 => named_map_space(ctx, 0, 0, 0)
            .wrap()
            .into_space()
            .set_tuple_name(SpaceTuple::Set, "ZeroWrap"),
        5 => {
            let inner = named_map_space(ctx, 1, 1, 1);
            let range = inner.clone().range();
            let domain = inner.wrap();
            MapSpace::from_domain_and_range(domain, range)
                .into_space()
                .set_tuple_name(SpaceTuple::In, "MidDomain")
                .set_tuple_name(SpaceTuple::Out, "MidRange")
                .try_into_map()
                .expect("mid map")
                .wrap()
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "TopWrap")
        }
        6 => transform_set(ctx, 1, 2, "PlainSet", "s").into_space(),
        7 => named_map_space(ctx, 1, 2, 3).into_space(),
        _ => panic!("unknown transform fixture"),
    }
}

fn transform_right_map(ctx: &Context) -> MapSpace {
    named_map_space(ctx, 1, 2, 1)
        .set_domain_tuple_name("E")
        .set_range_tuple_name("F")
        .set_dim_name(MapDim::In, 0, "e0")
        .set_dim_name(MapDim::In, 1, "e1")
        .set_dim_name(MapDim::Out, 0, "f0")
}

fn transform_domain_product_right(ctx: &Context) -> MapSpace {
    named_map_space(ctx, 1, 2, 3)
        .set_domain_tuple_name("E")
        .set_dim_name(MapDim::In, 0, "e0")
        .set_dim_name(MapDim::In, 1, "e1")
}

fn transform_range_product_right(ctx: &Context) -> MapSpace {
    named_map_space(ctx, 1, 2, 1)
        .set_range_tuple_name("F")
        .set_dim_name(MapDim::Out, 0, "f0")
}

fn transform_join_right(ctx: &Context) -> MapSpace {
    named_map_space(ctx, 1, 3, 1)
        .set_domain_tuple_name("R")
        .set_range_tuple_name("Q")
        .set_dim_name(MapDim::In, 0, "o0")
        .set_dim_name(MapDim::In, 1, "o1")
        .set_dim_name(MapDim::In, 2, "o2")
        .set_dim_name(MapDim::Out, 0, "q0")
}

fn transform_range_curry_fixture(ctx: &Context) -> MapSpace {
    let nested = MapSpace::try_from_space(transform_fixture(ctx, 1)).expect("nested map");
    let domain = named_map_space(ctx, 1, 1, 1)
        .domain()
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "OuterA")
        .try_into_set()
        .expect("outer domain");
    let range = nested
        .wrap()
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "OuterNested")
        .try_into_set()
        .expect("outer range");
    MapSpace::from_domain_and_range(domain, range)
}

#[allow(clippy::too_many_lines)]
fn rust_space_transform(ctx: &Context, operation: &str, kind: usize) -> Space {
    match operation {
        "product_map" | "domain_product" | "range_product" | "factor_domain" | "factor_range" => {
            let left = named_map_space(ctx, 1, 2, 3);
            let right = match operation {
                "domain_product" => transform_domain_product_right(ctx),
                "range_product" => transform_range_product_right(ctx),
                _ => transform_right_map(ctx),
            };
            match operation {
                "product_map" => left.product(right).into_space(),
                "domain_product" => left.domain_product(right).into_space(),
                "range_product" => left.range_product(right).into_space(),
                "factor_domain" => left.product(right).factor_domain().into_space(),
                "factor_range" => left.product(right).factor_range().into_space(),
                _ => unreachable!(),
            }
        }
        "product_set" => transform_set(ctx, 1, 2, "L", "l")
            .product(transform_set(ctx, 1, 3, "R", "r"))
            .into_space(),
        "join" => named_map_space(ctx, 1, 2, 3)
            .join(transform_join_right(ctx))
            .into_space(),
        "map_from_domain_range" => MapSpace::from_domain_and_range(
            transform_set(ctx, 1, 2, "A", "a"),
            transform_set(ctx, 1, 3, "B", "b"),
        )
        .into_space(),
        "map_from_set" => MapSpace::from_set(transform_set(ctx, 1, 2, "S", "s")).into_space(),
        "set_from_params" => {
            let parameters = ctx
                .params_space(2)
                .set_dim_name(SpaceDim::Param, 0, "p0")
                .set_dim_name(SpaceDim::Param, 1, "p1");
            SetSpace::set_from_params(parameters).into_space()
        }
        "range_curry" => transform_range_curry_fixture(ctx)
            .range_curry()
            .into_space(),
        _ => {
            let space = transform_fixture(ctx, kind);
            match operation {
                "reverse" => space.try_into_map().expect("map").reverse().into_space(),
                "wrap" => space.try_into_map().expect("map").wrap().into_space(),
                "unwrap" => space.try_into_set().expect("set").unwrap().into_space(),
                "domain" => space.try_into_map().expect("map").domain().into_space(),
                "range" => space.try_into_map().expect("map").range().into_space(),
                "from_domain" => {
                    MapSpace::from_domain(space.try_into_set().expect("set")).into_space()
                }
                "from_range" => {
                    MapSpace::from_range(space.try_into_set().expect("set")).into_space()
                }
                "params" => space.params(),
                "drop_all_params" => space.project_out_all_params(),
                "domain_map" => space.try_into_map().expect("map").domain_map().into_space(),
                "range_map" => space.try_into_map().expect("map").range_map().into_space(),
                "factor_set_domain" => space
                    .try_into_set()
                    .expect("set")
                    .factor_domain()
                    .into_space(),
                "factor_set_range" => space
                    .try_into_set()
                    .expect("set")
                    .factor_range()
                    .into_space(),
                "domain_factor_domain" => space
                    .try_into_map()
                    .expect("map")
                    .domain_factor_domain()
                    .into_space(),
                "domain_factor_range" => space
                    .try_into_map()
                    .expect("map")
                    .domain_factor_range()
                    .into_space(),
                "range_factor_domain" => space
                    .try_into_map()
                    .expect("map")
                    .range_factor_domain()
                    .into_space(),
                "range_factor_range" => space
                    .try_into_map()
                    .expect("map")
                    .range_factor_range()
                    .into_space(),
                "domain_wrapped_domain" => space
                    .try_into_map()
                    .expect("map")
                    .domain_wrapped_domain()
                    .into_space(),
                "domain_wrapped_range" => space
                    .try_into_map()
                    .expect("map")
                    .domain_wrapped_range()
                    .into_space(),
                "range_wrapped_domain" => space
                    .try_into_map()
                    .expect("map")
                    .range_wrapped_domain()
                    .into_space(),
                "range_wrapped_range" => space
                    .try_into_map()
                    .expect("map")
                    .range_wrapped_range()
                    .into_space(),
                "wrapped_reverse" => space
                    .try_into_set()
                    .expect("set")
                    .wrapped_reverse()
                    .into_space(),
                "domain_reverse" => space
                    .try_into_map()
                    .expect("map")
                    .domain_reverse()
                    .into_space(),
                "range_reverse" => space
                    .try_into_map()
                    .expect("map")
                    .range_reverse()
                    .into_space(),
                "curry" => space.try_into_map().expect("map").curry().into_space(),
                "uncurry" => space.try_into_map().expect("map").uncurry().into_space(),
                "zip" => space.try_into_map().expect("map").zip().into_space(),
                _ => panic!("unknown space transform"),
            }
        }
    }
}

#[test]
fn same_source_space_transform_families_match_c() {
    let cases = [
        ("reverse", 7_usize),
        ("wrap", 7),
        ("unwrap", 0),
        ("domain", 7),
        ("range", 7),
        ("from_domain", 6),
        ("from_range", 6),
        ("params", 7),
        ("drop_all_params", 7),
        ("domain_map", 7),
        ("range_map", 7),
        ("factor_set_domain", 0),
        ("factor_set_range", 0),
        ("domain_factor_domain", 3),
        ("domain_factor_range", 3),
        ("range_factor_domain", 3),
        ("range_factor_range", 3),
        ("domain_wrapped_domain", 3),
        ("domain_wrapped_range", 3),
        ("range_wrapped_domain", 3),
        ("range_wrapped_range", 3),
        ("wrapped_reverse", 0),
        ("domain_reverse", 3),
        ("range_reverse", 3),
        ("curry", 1),
        ("uncurry", 2),
        ("range_curry", 0),
        ("zip", 3),
        ("product_map", 0),
        ("product_set", 0),
        ("domain_product", 0),
        ("range_product", 0),
        ("factor_domain", 0),
        ("factor_range", 0),
        ("join", 0),
        ("map_from_domain_range", 0),
        ("map_from_set", 0),
        ("set_from_params", 0),
    ];
    for (operation, kind) in cases {
        let c = run_oracle(&["SPACEXFORM".into(), operation.into(), kind.to_string()]);
        Context::with(|ctx| {
            let space = rust_space_transform(&ctx, operation, kind);
            let rust = if space.is_params() {
                format!("SPACEXFORM|P{}", space.n_param())
            } else {
                format!("SPACEXFORM|{}", render_space_tree(&space))
            };
            assert_eq!(rust, c, "space transform {operation} kind={kind}");
        });
    }
}

#[test]
fn same_source_space_shape_predicates_match_c() {
    for kind in 0_usize..=8 {
        let c = run_oracle(&["SPACEXFORM".into(), "predicates".into(), kind.to_string()]);
        Context::with(|ctx| {
            let space = if kind == 8 {
                transform_range_curry_fixture(&ctx).into_space()
            } else {
                transform_fixture(&ctx, kind)
            };
            let values = if space.is_set() {
                let space = SetSpace::try_from_space(space).expect("set-shaped fixture");
                [
                    false,
                    false,
                    false,
                    false,
                    space.is_product(),
                    space.is_wrapping(),
                    false,
                    false,
                ]
            } else {
                let space = MapSpace::try_from_space(space).expect("map-shaped fixture");
                [
                    space.can_zip(),
                    space.can_curry(),
                    space.can_uncurry(),
                    space.can_range_curry(),
                    space.is_product(),
                    false,
                    space.domain_is_wrapping(),
                    space.range_is_wrapping(),
                ]
            };
            let values = values
                .map(u8::from)
                .map(|value| value.to_string())
                .join(",");
            assert_eq!(
                format!("SPACEXFORM|Q{values}"),
                c,
                "space predicates kind={kind}"
            );
        });
    }
}

#[test]
fn same_source_space_and_relation_surgery_match_c() {
    Context::with(|ctx| {
        let parameters = 3;
        let input = 3;
        let output = 3;
        for case in surgery_cases() {
            let c_space = run_oracle(&oracle_surgery_arguments(
                "SPACE", parameters, input, output, case,
            ));
            let rust_space = apply_space(
                named_map_space(&ctx, parameters, input, output).into_space(),
                case,
            );
            assert_eq!(canonical_space(&rust_space), c_space, "space case {case:?}");

            if case.operation != "D" {
                let c_basic = run_oracle(&oracle_surgery_arguments(
                    "ROW", parameters, input, output, case,
                ));
                let rust_basic = apply_basic_map(basic_map(&ctx, parameters, input, output), case);
                assert_eq!(
                    canonical_basic_map(&rust_basic),
                    c_basic,
                    "basic-map case {case:?}"
                );
            }
        }

        for dimension in Dimension::ALL {
            let case = SurgeryCase {
                operation: "I",
                destination: dimension,
                destination_position: 0,
                source: dimension,
                source_position: 0,
                count: 0,
            };
            let c_space = run_oracle(&oracle_surgery_arguments("SPACE", 0, 0, 0, case));
            let rust_space = apply_space(named_map_space(&ctx, 0, 0, 0).into_space(), case);
            assert_eq!(canonical_space(&rust_space), c_space, "zero case {case:?}");
        }
    });
}

fn permutations(count: usize) -> Vec<Vec<usize>> {
    let identity = (0..count).collect::<Vec<_>>();
    if count < 2 {
        return vec![identity];
    }
    let mut reverse = identity.clone();
    reverse.reverse();
    let mut rotate = identity.clone();
    rotate.rotate_left(1);
    vec![identity, reverse, rotate]
}

#[test]
fn same_source_parameter_reordering_matches_c() {
    Context::with(|ctx| {
        for count in 0..=6 {
            for permutation in permutations(count) {
                let mut arguments = vec!["ALIGN".to_owned(), count.to_string()];
                arguments.extend(permutation.iter().map(usize::to_string));
                let c_basic = run_oracle(&arguments);

                let source = basic_map(&ctx, count, 1, 1);
                let mut model = ctx.params_space(count);
                for (position, &source_position) in permutation.iter().enumerate() {
                    model = model.set_dim_name(
                        SpaceDim::Param,
                        position,
                        format!("p{source_position}"),
                    );
                }
                // The incoming part's parameters take priority during union insertion.
                // Use an unrelated map on the model space to align the existing entry.
                let dummy = Map::universe(
                    MapSpace::try_from(ctx.map_space(0, 0, 0).into_space().align_params(&model))
                        .unwrap(),
                );
                let aligned = UnionMap::empty(ctx.params_space(0))
                    .add_map(Map::from_basic_map(source))
                    .add_map(dummy);
                let rust_map = aligned.entries().next().expect("aligned map");
                let rust_basic = rust_map.basic_maps().next().expect("aligned basic map");
                assert_eq!(
                    canonical_basic_map(&rust_basic),
                    c_basic,
                    "parameter permutation {permutation:?}"
                );
            }
        }
    });
}

#[test]
fn repeated_source_parameters_absent_from_model_match_c_alignment() {
    let c = run_oracle(&["ALIGNDUP".to_owned()]);
    Context::with(|ctx| {
        let space = named_map_space(&ctx, 2, 1, 1)
            .set_dim_name(MapDim::Param, 0, "x")
            .set_dim_name(MapDim::Param, 1, "x");
        let local = LocalSpace::from(space);
        let constraint = Constraint::equality(local.clone(), ctx.int_vec([7, 101, 102, 201, 301]));
        let source = BasicMap::from_constraints(local, vec![constraint]);
        let model = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "m");
        let dummy = Map::universe(
            MapSpace::try_from(ctx.map_space(0, 0, 0).into_space().align_params(&model)).unwrap(),
        );
        let aligned = UnionMap::empty(ctx.params_space(0))
            .add_map(Map::from_basic_map(source))
            .add_map(dummy);
        let rust_map = aligned.entries().next().expect("aligned map");
        let rust_basic = rust_map.basic_maps().next().expect("aligned basic map");
        assert_eq!(canonical_basic_map(&rust_basic), c);
    });
}

#[test]
fn same_source_add_param_ignores_an_existing_id() {
    let c = run_oracle(&["SPACEADDPARAM".to_owned()]);
    Context::with(|ctx| {
        let x = ctx.id("x");
        let y = ctx.id("y");
        let space = ctx
            .params_space(1)
            .set_dim_id(SpaceDim::Param, 0, x.clone())
            .add_param(x)
            .add_param(y);
        let names = (0..space.n_param())
            .map(|position| space.dim_name(SpaceDim::Param, position).unwrap_or("-"))
            .collect::<Vec<_>>()
            .join(",");
        assert_eq!(format!("SPACEADDPARAM|{}|{names}", space.n_param()), c);
    });
}

#[test]
fn same_source_rational_point_construction_matches_c() {
    let cases = [
        (0_usize, 0_usize, 1_i64, Vec::<i64>::new()),
        (0, 3, 6, vec![0, 2, -9]),
        (2, 2, 4, vec![-8, 3, 10, 0]),
        (3, 1, 7, vec![14, -21, 5, 49]),
    ];
    for (parameters, dimensions, denominator, numerators) in cases {
        let mut arguments = vec![
            "POINT".to_owned(),
            parameters.to_string(),
            dimensions.to_string(),
            denominator.to_string(),
        ];
        arguments.extend(numerators.iter().map(i64::to_string));
        let c_point = run_oracle(&arguments);
        let values = c_point.strip_prefix("POINT|").expect("point oracle prefix");
        let fractions = if values.is_empty() {
            Vec::new()
        } else {
            values
                .split(',')
                .map(|fraction| {
                    let (numerator, denominator) =
                        fraction.split_once('/').expect("oracle rational fraction");
                    (
                        numerator.parse::<i64>().expect("i64 numerator"),
                        denominator.parse::<i64>().expect("i64 denominator"),
                    )
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(fractions.len(), parameters + dimensions);

        Context::with(|ctx| {
            let point = Point::new(
                ctx.set_space(parameters, dimensions),
                denominator,
                ctx.int_vec(numerators),
            );
            for (position, &(numerator, denominator)) in fractions.iter().enumerate() {
                let (dimension, coordinate) = if position < parameters {
                    (SetDim::Param, position)
                } else {
                    (SetDim::Set, position - parameters)
                };
                assert_eq!(
                    point.coordinate(dimension, coordinate),
                    ctx.val_fraction(numerator, denominator),
                );
            }
        });
    }
}

#[test]
fn same_source_plain_id_interning_matches_c() {
    for name in ["S", "statement_17", "parameter-name"] {
        let c_id = run_oracle(&["ID".to_owned(), name.to_owned()]);
        Context::with(|ctx| {
            let first = ctx.id(name);
            let second = ctx.id(name);
            assert_eq!(first, second);
            assert_eq!(first.name(), Some(name));
            assert_eq!(c_id, format!("ID|1|{name}"));
        });
    }
}

#[test]
fn same_source_id_order_matches_c() {
    let c = run_oracle(&["IDCMP".to_owned()]);
    Context::with(|ctx| {
        let first_token = isl::IdToken::fresh();
        let second_token = isl::IdToken::fresh();
        let ids = [
            ctx.id("Z"),
            ctx.id("same"),
            ctx.id_with_token("same", second_token),
            ctx.id_with_token("same", first_token),
            ctx.id_with_token("A", second_token),
            ctx.anonymous_id(),
            ctx.anonymous_id_with_token(second_token),
            ctx.anonymous_id_with_token(first_token),
            ctx.id("same"),
        ];
        let signs = ids
            .iter()
            .flat_map(|left| {
                ids.iter()
                    .map(move |right| (left.cmp_c(right) as i8).to_string())
            })
            .collect::<Vec<_>>()
            .join(",");
        assert_eq!(format!("IDCMP|{signs}"), c);
    });
}

#[test]
fn same_source_pointer_fast_path_semantics_match_c() {
    let c_result = run_oracle(&["EQUALITY".to_owned()]);
    Context::with(|ctx| {
        let local = LocalSpace::from(ctx.set_space(0, 1));
        let finite = Aff::zero_on_domain(local.clone());
        let finite_clone = finite.clone();
        let nan = Aff::nan_on_domain(local.clone());
        let nan_clone = nan.clone();
        let separate_left = Aff::zero_on_domain(local.clone());
        let separate_right = Aff::zero_on_domain(local.clone());
        let different_left = Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([0, 1]));
        let different_right = Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([0, 2]));
        let piecewise_nan = PwAff::from_aff(Aff::nan_on_domain(local.clone()));
        let piecewise_nan_clone = piecewise_nan.clone();
        #[cfg(feature = "polynomial")]
        let polynomial_nan_equal = {
            let polynomial_nan = QPolynomial::constant(local, ctx.val_nan());
            polynomial_nan.plain_is_equal(polynomial_nan.clone())
        };
        #[cfg(not(feature = "polynomial"))]
        let polynomial_nan_equal = false;

        let rust_result = format!(
            "EQUALITY|{},{},{},{},{},{}",
            u8::from(finite.plain_is_equal(&finite_clone)),
            u8::from(nan.plain_is_equal(&nan_clone)),
            u8::from(separate_left.plain_is_equal(&separate_right)),
            u8::from(different_left.plain_is_equal(&different_right)),
            u8::from(piecewise_nan.plain_is_equal(&piecewise_nan_clone)),
            u8::from(polynomial_nan_equal),
        );
        assert_eq!(rust_result, c_result);
    });
}

#[test]
fn same_source_structural_iteration_matches_c() {
    let c_iteration = run_oracle(&["ITERATE".to_owned()]);
    Context::with(|ctx| {
        let mut constants = [7_i64, 8, 9].into_iter();
        let first = constants.next().expect("non-empty constants");
        let map = constants.fold(
            Map::from_basic_map(basic_map_with_constant(&ctx, 0, 1, 1, first)),
            |map, constant| map.add_basic_map(basic_map_with_constant(&ctx, 0, 1, 1, constant)),
        );
        let mut basic_maps = map.basic_maps();
        assert_eq!(basic_maps.len(), 3);
        let rust_iteration = basic_maps
            .by_ref()
            .map(|basic| canonical_basic_map(&basic))
            .collect::<Vec<_>>()
            .join(";");
        assert_eq!(basic_maps.len(), 0);
        assert_eq!(c_iteration, format!("ITERATE|3|{rust_iteration}"));
    });
}

fn oracle_union_counts(count: usize) -> Vec<usize> {
    run_oracle(&["UNIONS".to_owned(), count.to_string()])
        .strip_prefix("UNIONS|")
        .expect("union oracle prefix")
        .split(',')
        .map(|count| count.parse::<usize>().expect("union count"))
        .collect()
}

#[test]
fn same_source_semantic_union_insertion_matches_c() {
    const COUNT: usize = 64;
    let c_counts = oracle_union_counts(COUNT);
    assert_eq!(c_counts.len(), 8);

    Context::with(|ctx| {
        let mut union_set = UnionSet::empty(ctx.params_space(0));
        let mut union_map = UnionMap::empty(ctx.params_space(0));
        let mut union_aff = UnionPwAff::empty(ctx.params_space(0));
        let mut union_multi = UnionPwMultiAff::empty(ctx.params_space(0));
        for position in 0..COUNT {
            let set_id = ctx.id(format!("S{position}"));
            let set_space = ctx.set_space(0, 1).set_tuple_id(set_id.clone());
            let set = Set::universe(set_space.clone());
            if position == 0 {
                union_set = union_set.add_set(set.clone());
            }
            union_set = union_set.add_set(set);

            let domain_id = ctx.id(format!("D{position}"));
            let map_runtime = ctx
                .map_space(0, 1, 1)
                .set_domain_tuple_id(domain_id.clone())
                .set_range_tuple_id(ctx.id("R"));
            let map = Map::universe(map_runtime.clone());
            if position == 0 {
                union_map = union_map.add_map(map.clone());
            }
            union_map = union_map.add_map(map);

            let affine = Aff::zero_on_domain(LocalSpace::from(set_space));
            union_aff = union_aff.add_pw_aff(PwAff::from_aff(affine)).unwrap();

            let map_affine = Aff::zero_on_domain(LocalSpace::from(
                ctx.set_space(0, 1).set_tuple_id(domain_id),
            ));
            let multi = MultiAff::new(map_runtime, vec![map_affine]);
            union_multi = union_multi
                .add_pw_multi_aff(PwMultiAff::from_multi_aff(multi))
                .unwrap();
        }

        let empty_set_runtime = ctx
            .set_space(0, 1)
            .set_tuple_id(ctx.id(format!("S{COUNT}")));
        union_set = union_set.add_set(Set::empty(empty_set_runtime.clone()));
        union_aff = union_aff
            .add_pw_aff(PwAff::empty(empty_set_runtime))
            .unwrap();
        let empty_map_runtime = ctx
            .map_space(0, 1, 1)
            .set_domain_tuple_id(ctx.id(format!("D{COUNT}")))
            .set_range_tuple_id(ctx.id("R"));
        union_map = union_map.add_map(Map::empty(empty_map_runtime.clone()));
        union_multi = union_multi
            .add_pw_multi_aff(PwMultiAff::empty(empty_map_runtime, None))
            .unwrap();

        let domain_runtime = ctx.set_space(0, 1).set_tuple_name("D");
        let point_domain = |point: i64| {
            let local = LocalSpace::from(domain_runtime.clone());
            let equality = Constraint::equality(local.clone(), ctx.int_vec([-point, 1]));
            Set::from_basic_set(BasicSet::from_constraints(local, vec![equality]))
        };
        let point_pw_multi_aff = |range: &str, point: i64| {
            let runtime = ctx
                .map_space(0, 1, 0)
                .set_domain_tuple_name("D")
                .set_range_tuple_name(range);
            PwMultiAff::empty(runtime, Some(point_domain(point)))
        };
        let merged_multi = UnionPwMultiAff::empty(ctx.params_space(0))
            .add_pw_multi_aff(point_pw_multi_aff("R", 0))
            .unwrap()
            .add_pw_multi_aff(point_pw_multi_aff("R", 1));
        let grouped_multi = UnionPwMultiAff::empty(ctx.params_space(0))
            .add_pw_multi_aff(point_pw_multi_aff("R", 0))
            .unwrap()
            .add_pw_multi_aff(point_pw_multi_aff("U", 1));

        assert_eq!(
            [
                union_set.len(),
                union_map.len(),
                union_aff.len(),
                union_multi.len(),
            ],
            c_counts[..4],
        );
        assert_eq!(
            [merged_multi.unwrap().len(), grouped_multi.unwrap().len()],
            c_counts[6..8]
        );
    });
}

#[test]
fn same_source_union_equality_matches_c() {
    let c = run_oracle(&["UNIONSEM".into(), "equal".into()]);
    let expected = c
        .strip_prefix("UNIONEQ|")
        .unwrap()
        .split(',')
        .map(|value| value == "1")
        .collect::<Vec<_>>();
    Context::with(|ctx| {
        let set_for = |[p, q]: [&str; 2], name| {
            ctx.set_space(2, 1)
                .set_param_name(0, p)
                .set_param_name(1, q)
                .set_tuple_name(name)
        };
        let map_for = |[p, q]: [&str; 2], domain, range, n_out| {
            ctx.map_space(2, 1, n_out)
                .set_param_name(0, p)
                .set_param_name(1, q)
                .set_domain_tuple_name(domain)
                .set_range_tuple_name(range)
        };
        let left_names = ["p", "q"];
        let right_names = ["q", "p"];
        let sets = |names, order: [&'static str; 2]| {
            order
                .into_iter()
                .fold(UnionSet::empty(ctx.params_space(0)), |union, name| {
                    union.add_set(Set::universe(set_for(names, name)))
                })
        };
        let maps = |names, order: [(&'static str, &'static str); 2]| {
            order.into_iter().fold(
                UnionMap::empty(ctx.params_space(0)),
                |union, (domain, range)| {
                    union.add_map(Map::universe(map_for(names, domain, range, 1)))
                },
            )
        };
        let affines = |names: [&'static str; 2], order: [&'static str; 2]| {
            order
                .into_iter()
                .fold(UnionPwAff::empty(ctx.params_space(0)), |union, name| {
                    let local = LocalSpace::from(set_for(names, name));
                    let coefficients = if name == "B" {
                        [5, 0, 0, 0]
                    } else if names[0] == "p" {
                        [0, 1, 2, 1]
                    } else {
                        [0, 2, 1, 1]
                    };
                    union
                        .add_pw_aff(PwAff::from_aff(Aff::from_coefficients(
                            local,
                            1_i64,
                            ctx.int_vec(coefficients),
                        )))
                        .unwrap()
                })
        };
        let multi_affines = |names, order: [(&'static str, &'static str, i64); 3]| {
            order.into_iter().fold(
                UnionPwMultiAff::empty(ctx.params_space(0)),
                |union, (domain, range, point)| {
                    let local = LocalSpace::from(set_for(names, domain));
                    let equality =
                        Constraint::equality(local.clone(), ctx.int_vec([-point, 0, 0, 1]));
                    let set =
                        Set::from_basic_set(BasicSet::from_constraints(local, vec![equality]));
                    union
                        .add_pw_multi_aff(PwMultiAff::empty(
                            map_for(names, domain, range, 0),
                            Some(set),
                        ))
                        .unwrap()
                },
            )
        };
        let s1 = sets(left_names, ["A", "B"]);
        let s2 = sets(right_names, ["B", "A"]);
        let m1 = maps(left_names, [("A", "X"), ("B", "Y")]);
        let m2 = maps(right_names, [("B", "Y"), ("A", "X")]);
        let a1 = affines(left_names, ["A", "B"]);
        let a2 = affines(right_names, ["B", "A"]);
        let ma1 = multi_affines(left_names, [("A", "X", 0), ("A", "Y", 1), ("B", "Z", 0)]);
        let ma2 = multi_affines(right_names, [("B", "Z", 0), ("A", "Y", 1), ("A", "X", 0)]);
        assert_eq!(
            [
                s1.plain_is_equal(&s2),
                s2.plain_is_equal(&s1),
                m1.plain_is_equal(&m2),
                m2.plain_is_equal(&m1),
                a1.plain_is_equal(&a2),
                a2.plain_is_equal(&a1),
                ma1.plain_is_equal(&ma2),
                ma2.plain_is_equal(&ma1),
            ],
            expected[..8]
        );
        // The polynomial fixture is shared with the unit test in polynomial.rs:
        // existing public constructors cannot create nonempty PwQPolynomial values.
        assert_eq!(expected[8..], [true; 4]);
    });
}

#[test]
fn same_source_parameter_domain_and_full_expression_spaces_match_c() {
    let c = run_oracle(&["PWSPACE".into()]);
    let lines: Vec<_> = c.lines().collect();
    Context::with(|ctx| {
        let params = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
        let domain = SetSpace::try_from_space(params.clone()).unwrap();
        let range = SetSpace::set_from_params(params.clone())
            .into_space()
            .insert_dims(SpaceDim::Set, 0, 1);
        let local = LocalSpace::from(params.clone());
        let p = Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([0, 1]));
        let p1 = Aff::from_coefficients(local, 1_i64, ctx.int_vec([1, 1]));
        let affine = PwAff::from_aff(p.clone());
        let named = affine.clone().set_range_tuple_id(ctx.id("V"));
        assert_eq!(
            format!(
                "AFFSPACE|{},{},{},{}",
                u8::from(affine.space() == &range),
                u8::from(affine.domain_space() == &params),
                u8::from(affine.plain_is_equal(&named)),
                affine.len()
            ),
            lines[0]
        );
        assert!(named.space().tuple_id(SpaceTuple::Set).is_some());
        let moved = affine.clone().move_params_to_domain(0, ..);
        assert_eq!(
            format!(
                "AFFMOVE|{},{},{},{}",
                u8::from(moved.space().is_map()),
                moved.space().n_param(),
                moved.space().tuple_dim(SpaceTuple::In).unwrap(),
                u8::from(moved.space().tuple_id(SpaceTuple::Out).is_none())
            ),
            lines[1],
        );

        let full = SetSpace::set_from_params(params.clone())
            .into_space()
            .insert_dims(SpaceDim::Set, 0, 2)
            .set_tuple_name(SpaceTuple::Set, "R");
        let multi = MultiAff::new_in_space(full.clone(), vec![p, p1.clone()]);
        let piecewise = PwMultiAff::from_multi_aff(multi.clone());
        let elements =
            isl::MultiPwAff::new_in_space(full.clone(), vec![affine, PwAff::from_aff(p1)], None);
        let zero = piecewise.clone().drop_range_dims(..);
        let zero_elements = elements.clone().drop_range_dims(..);
        let universe = Set::universe(domain.clone());
        assert_eq!(
            format!(
                "MULTISPACE|{},{},{},{},{},{},{},{}",
                u8::from(multi.space().is_set()),
                u8::from(multi.space() == piecewise.space()),
                u8::from(multi.space() == elements.space()),
                piecewise.len(),
                zero.len(),
                zero_elements.len(),
                u8::from(zero.domain().unwrap().plain_is_equal(&universe)),
                u8::from(
                    zero_elements
                        .explicit_domain()
                        .unwrap()
                        .plain_is_equal(&universe)
                )
            ),
            lines[2]
        );
        assert_eq!(zero.pieces().next().unwrap().1.len(), 0);
        assert!(
            PwMultiAff::empty_in_space(zero.space().clone(), None)
                .is_empty()
                .unwrap()
        );
        let union = UnionPwMultiAff::empty(params.clone()).add_pw_multi_aff(piecewise);
        assert_eq!(union.unwrap().len(), 1);

        #[cfg(feature = "polynomial")]
        {
            let q = isl::PwQPolynomial::empty(domain.clone());
            let q_named = q.clone().set_range_tuple_id(ctx.id("V"));
            let f = isl::PwQPolynomialFold::empty(isl::FoldKind::Max, domain);
            let f_named = f.clone().set_range_tuple_id(ctx.id("V"));
            assert_eq!(
                format!(
                    "POLYSPACE|{},{},{},{},{},{}",
                    u8::from(q.space() == &range),
                    u8::from(q.domain_space() == &params),
                    u8::from(q.plain_is_equal(&q_named)),
                    u8::from(f.space() == &range),
                    u8::from(f.domain_space() == &params),
                    u8::from(f.plain_is_equal(&f_named))
                ),
                lines[3]
            );
        }
    });
}

#[test]
fn same_source_piecewise_normalization_matches_rust_fixtures() {
    // The private piece append operations are tested against these same
    // results in the expression and polynomial unit tests.
    assert_eq!(
        run_oracle(&["PWSEM".into()]),
        include_str!("fixtures/piecewise_semantics.txt").trim_end(),
    );
}

#[test]
fn same_source_union_alignment_and_insertion_policy_matches_c() {
    let c = run_oracle(&["UNIONSEM".into(), "policy".into()]);
    let values = c
        .strip_prefix("UNIONPOLICY|")
        .unwrap()
        .split(',')
        .map(|value| value.parse::<usize>().unwrap())
        .collect::<Vec<_>>();
    Context::with(|ctx| {
        let p = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
        let space = ctx
            .set_space(2, 1)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "q")
            .set_dim_name(SpaceDim::Param, 1, "p")
            .set_tuple_name(SpaceTuple::Set, "B");
        let map = ctx
            .map_space(2, 1, 1)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "q")
            .set_dim_name(SpaceDim::Param, 1, "p")
            .set_tuple_name(SpaceTuple::In, "B")
            .set_tuple_name(SpaceTuple::Out, "Y");
        let set = UnionSet::empty(p.clone()).add_set(Set::universe(
            SetSpace::try_from_space(space.clone()).unwrap(),
        ));
        let maps = UnionMap::empty(p.clone()).add_map(Map::universe(
            MapSpace::try_from_space(map.clone()).unwrap(),
        ));
        let affine =
            Aff::from_coefficients(LocalSpace::from(space), 1_i64, ctx.int_vec([0, 1, 0, 0]));
        let affines = UnionPwAff::empty(p.clone()).add_pw_aff(PwAff::from_aff(affine.clone()));
        let multi = UnionPwMultiAff::empty(p).add_pw_multi_aff(PwMultiAff::from_multi_aff(
            MultiAff::new(MapSpace::try_from_space(map).unwrap(), vec![affine]),
        ));
        let q_then_p = |space: &Space| {
            usize::from(
                space.n_param() == 2
                    && space.dim_id(SpaceDim::Param, 0).and_then(Id::name) == Some("q")
                    && space.dim_id(SpaceDim::Param, 1).and_then(Id::name) == Some("p"),
            )
        };
        assert_eq!(
            [
                q_then_p(set.parameter_space()),
                q_then_p(maps.parameter_space()),
                q_then_p(affines.unwrap().parameter_space()),
                q_then_p(multi.unwrap().parameter_space())
            ],
            values[..4]
        );

        let point_multi = |range: &str, point: i64| {
            let runtime = ctx
                .map_space(0, 1, 0)
                .into_space()
                .set_tuple_name(SpaceTuple::In, "D")
                .set_tuple_name(SpaceTuple::Out, range);
            let local = LocalSpace::from(ctx.set_space(0, 1).set_tuple_name("D"));
            let equality = Constraint::equality(local.clone(), ctx.int_vec([-point, 1]));
            let set = Set::from_basic_set(BasicSet::from_constraints(local, vec![equality]));
            PwMultiAff::empty(MapSpace::try_from_space(runtime).unwrap(), Some(set))
        };
        let union =
            UnionPwMultiAff::empty(ctx.params_space(0)).add_pw_multi_aff(point_multi("X", 0));
        let overlapping = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            union.clone().unwrap().add_pw_multi_aff(point_multi("Y", 0))
        }));
        let disjoint = union.unwrap().add_pw_multi_aff(point_multi("Y", 1));
        assert_eq!(
            [usize::from(overlapping.is_err()), disjoint.unwrap().len()],
            values[7..]
        );
        // The unit tests in expression.rs and polynomial.rs construct the disjoint
        // same-key scalar fixtures using their internal piece constructors.
        assert_eq!(values[4..7], [1, 1, 1]);
    });
}

#[test]
fn same_source_union_dropped_params_matches_c() {
    let c = run_oracle(&["UNIONSEM".into(), "drop".into()]);
    Context::with(|ctx| {
        let build = |with_param: bool| {
            let count = usize::from(with_param);
            let mut set = ctx
                .set_space(count, 1)
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "A");
            let mut map = ctx
                .map_space(count, 1, 1)
                .into_space()
                .set_tuple_name(SpaceTuple::In, "A")
                .set_tuple_name(SpaceTuple::Out, "X");
            if with_param {
                set = set.set_dim_name(SpaceDim::Param, 0, "unused");
                map = map.set_dim_name(SpaceDim::Param, 0, "unused");
            }
            let params = set.clone().params();
            let sets = UnionSet::empty(params.clone()).add_set(Set::universe(
                SetSpace::try_from_space(set.clone()).unwrap(),
            ));
            let maps = UnionMap::empty(params.clone()).add_map(Map::universe(
                MapSpace::try_from_space(map.clone()).unwrap(),
            ));
            let affine = Aff::zero_on_domain(LocalSpace::from(set));
            (
                sets,
                maps,
                UnionPwAff::empty(params.clone()).add_pw_aff(PwAff::from_aff(affine.clone())),
                UnionPwMultiAff::empty(params).add_pw_multi_aff(PwMultiAff::from_multi_aff(
                    MultiAff::new(MapSpace::try_from_space(map).unwrap(), vec![affine]),
                )),
            )
        };
        let (s1, m1, a1, ma1) = build(true);
        let (s2, m2, a2, ma2) = build(false);
        assert_eq!(
            format!(
                "UNIONDROP|{},{},{},{}",
                u8::from(s1.drop_params(..).plain_is_equal(&s2)),
                u8::from(m1.drop_params(..).plain_is_equal(&m2)),
                u8::from(a1.unwrap().drop_params(..).plain_is_equal(&a2.unwrap())),
                u8::from(ma1.unwrap().drop_params(..).plain_is_equal(&ma2.unwrap()))
            ),
            c
        );
    });
}

#[test]
fn same_source_pw_multi_aff_dimension_surgery_matches_c() {
    let c = run_oracle(&["UNIONSEM".into(), "pw_surgery".into()]);
    Context::with(|ctx| {
        let make = |names: &[Option<&str>], input, coefficients: &[i64]| {
            let mut domain = ctx.set_space(names.len(), input).into_space();
            let mut space = ctx.map_space(names.len(), input, 1).into_space();
            for (position, name) in names.iter().enumerate() {
                if let Some(name) = name {
                    let id = ctx.id(*name);
                    domain = domain.set_dim_id(SpaceDim::Param, position, id.clone());
                    space = space.set_dim_id(SpaceDim::Param, position, id);
                }
            }
            let aff = Aff::from_coefficients(
                LocalSpace::from(domain),
                1_i64,
                ctx.int_vec(coefficients.iter().copied()),
            );
            PwMultiAff::from_multi_aff(MultiAff::new(
                MapSpace::try_from_space(space).unwrap(),
                vec![aff],
            ))
        };
        let p = Some("p");
        let q = Some("q");
        let value = make(&[p, q], 1, &[1, 2, 3, 5]);
        let model = ctx
            .params_space(2)
            .set_dim_name(SpaceDim::Param, 0, "q")
            .set_dim_name(SpaceDim::Param, 1, "p");
        let moved = value.clone().move_params_to_domain(0, 1..);
        let restored = moved.clone().move_domain_to_params(1, ..1);
        assert_eq!(
            format!(
                "PWSURGERY|{},{},{},{},{}",
                u8::from(value.clone().insert_params(1, 1).plain_is_equal(&make(
                    &[p, None, q],
                    1,
                    &[1, 2, 0, 3, 5]
                ))),
                u8::from(value.clone().insert_domain_dims(0, 1).plain_is_equal(&make(
                    &[p, q],
                    2,
                    &[1, 2, 3, 0, 5]
                ))),
                u8::from(moved.plain_is_equal(&make(&[p], 2, &[1, 2, 3, 5]))),
                u8::from(restored.plain_is_equal(&value)),
                u8::from(value.align_params(&model).plain_is_equal(&make(
                    &[q, p],
                    1,
                    &[1, 3, 2, 5]
                ))),
            ),
            c
        );
    });
}

#[test]
fn same_source_multi_union_affine_alignment_and_equality_match_c() {
    use isl::MultiUnionPwAff;

    let c = run_oracle(&["UNIONSEM".into(), "multi_template".into()]);
    Context::with(|ctx| {
        let make = |[first, second]: [&str; 2], names: [&str; 2], coefficients| {
            let named = |space: Space| {
                space.set_dim_name(SpaceDim::Param, 0, first).set_dim_name(
                    SpaceDim::Param,
                    1,
                    second,
                )
            };
            let domain = |name| {
                LocalSpace::from(
                    named(ctx.set_space(2, 1).into_space()).set_tuple_name(SpaceTuple::Set, name),
                )
            };
            let mut union = UnionPwAff::empty(named(ctx.params_space(2)));
            for name in names {
                let aff = Aff::from_coefficients(domain(name), 1_i64, ctx.int_vec(coefficients));
                union = union.add_pw_aff(PwAff::from_aff(aff)).unwrap();
            }
            let result = ctx
                .set_space(2, 1)
                .set_param_name(0, first)
                .set_param_name(1, second);
            MultiUnionPwAff::new(result, vec![union], None)
        };
        let left = make(["p", "q"], ["A", "B"], [0, 2, 0, 1]);
        let right = make(["p", "q"], ["B", "A"], [0, 2, 0, 1]);
        let reordered = make(["q", "p"], ["B", "A"], [0, 0, 2, 1]);
        let aligned = left.clone().align_params(reordered.space());
        let zero = left.clone().drop_range_dims(..);
        let zero_reordered = reordered.clone().drop_range_dims(..);
        let zero_aligned = zero.clone().align_params(zero_reordered.space());
        let zero_empty = MultiUnionPwAff::new(
            zero.set_space(),
            Vec::new(),
            Some(UnionSet::empty(zero.space().clone().params())),
        );
        assert_eq!(
            format!(
                "MULTIUNION|{},{},{},{}",
                u8::from(left.plain_is_equal(&right)),
                u8::from(aligned.plain_is_equal(&reordered)),
                u8::from(zero_aligned.plain_is_equal(&zero_reordered)),
                u8::from(zero.plain_is_equal(&zero_empty)),
            ),
            c
        );
    });
}

#[cfg(feature = "polynomial")]
#[test]
fn same_source_polynomial_union_dropped_params_match_c() {
    use isl::{FoldKind, UnionPwQPolynomial, UnionPwQPolynomialFold};

    let c = run_oracle(&["UNIONSEM".into(), "poly_drop".into()]);
    Context::with(|ctx| {
        let expected = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "q");
        let params = ctx
            .params_space(2)
            .set_dim_name(SpaceDim::Param, 0, "q")
            .set_dim_name(SpaceDim::Param, 1, "p");
        let value = UnionPwQPolynomial::empty(params.clone()).drop_params(1..);
        let fold = UnionPwQPolynomialFold::empty(FoldKind::Max, params).drop_params(1..);
        assert_eq!(
            format!(
                "UNIONPOLYDROP|{},{}",
                u8::from(value.parameter_space() == &expected),
                u8::from(fold.parameter_space() == &expected),
            ),
            c
        );
    });
}

#[test]
fn same_source_union_nan_alias_matches_c() {
    let c = run_oracle(&["UNIONSEM".into(), "nan".into()]);
    Context::with(|ctx| {
        let nan = Aff::nan_on_domain(LocalSpace::from(ctx.set_space(0, 1)));
        let part = PwAff::from_aff(nan.clone());
        let a1 = UnionPwAff::empty(ctx.params_space(0)).add_pw_aff(part.clone());
        let a2 = UnionPwAff::empty(ctx.params_space(0)).add_pw_aff(part);
        let multi = PwMultiAff::from_multi_aff(MultiAff::new(ctx.map_space(0, 1, 1), vec![nan]));
        let ma1 = UnionPwMultiAff::empty(ctx.params_space(0)).add_pw_multi_aff(multi.clone());
        let ma2 = UnionPwMultiAff::empty(ctx.params_space(0)).add_pw_multi_aff(multi);
        // The last four fields are also asserted by the polynomial union NaN unit test.
        assert_eq!(
            format!(
                "UNIONNAN|{},{},{},{},1,0,1,0",
                u8::from(a1.clone().unwrap().plain_is_equal(&a1.clone().unwrap())),
                u8::from(a1.unwrap().plain_is_equal(&a2.unwrap())),
                u8::from(ma1.clone().unwrap().plain_is_equal(&ma1.clone().unwrap())),
                u8::from(ma1.unwrap().plain_is_equal(&ma2.unwrap()))
            ),
            c
        );
    });
}

#[test]
fn same_source_schedule_cursor_navigation_matches_c() {
    let c_schedule = run_oracle(&["SCHEDULE".to_owned()]);
    Context::with(|ctx| {
        let schedule = Schedule::from_domain(UnionSet::empty(ctx.params_space(0)));
        let root = schedule.root();
        let child = root.child_at(0);
        let parent = child.clone().parent();
        let reroot = child.clone().root();

        assert_eq!(root.kind(), ScheduleNodeKind::Domain);
        assert_eq!(child.kind(), ScheduleNodeKind::Leaf);
        assert!(root.same_position(&parent));
        assert!(root.same_position(&reroot));
        assert_eq!(
            c_schedule,
            format!(
                "SCHEDULE|domain,{},{}|leaf,{},{},{}|{},{}",
                root.child_count(),
                u8::from(root.has_parent()),
                child.child_count(),
                u8::from(child.has_parent()),
                child.child_position(),
                u8::from(root.same_position(&parent)),
                u8::from(root.same_position(&reroot)),
            )
        );
    });
}

fn schedule_loop_option(
    ctx: &Context,
    name: &str,
    isolate: bool,
    interval: Option<(i64, i64)>,
) -> Set {
    let mut space = ctx
        .set_space(0, 1)
        .into_space()
        .set_tuple_name(SpaceTuple::Set, name);
    if isolate {
        space = MapSpace::try_from_space(
            MapSpace::from_range(SetSpace::try_from_space(space).unwrap())
                .into_space()
                .set_tuple_name(SpaceTuple::In, "isolate"),
        )
        .unwrap()
        .wrap()
        .into_space();
    }
    let typed = SetSpace::try_from_space(space.clone()).unwrap();
    let local = LocalSpace::from(space);
    let mut basic = BasicSet::universe(typed);
    if let Some((first, last)) = interval {
        if first == last {
            basic = basic.add_constraint(Constraint::equality(local, ctx.int_vec([-first, 1])));
        } else {
            basic = basic
                .add_constraint(Constraint::inequality(
                    local.clone(),
                    ctx.int_vec([-first, 1]),
                ))
                .add_constraint(Constraint::inequality(local, ctx.int_vec([last, -1])));
        }
    }
    Set::from_basic_set(basic)
}

fn write_schedule_band_fixture(ctx: &Context, p: Space, band: ScheduleNode, rust: &mut String) {
    use isl::AstLoopType;
    use std::fmt::Write;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let anchor_space = ctx
        .map_space(0, 0, 1)
        .wrap()
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "isolate");
    let anchor = Set::universe(SetSpace::try_from_space(anchor_space).unwrap());
    let other = schedule_loop_option(ctx, "other", false, None);
    let options = UnionSet::empty(p.clone())
        .add_set(schedule_loop_option(ctx, "unroll", false, Some((0, 1))))
        .add_set(schedule_loop_option(ctx, "separate", false, Some((3, 3))))
        .add_set(schedule_loop_option(ctx, "atomic", true, Some((1, 2))))
        .add_set(anchor.clone())
        .add_set(other.clone());
    let band = band.band_set_ast_build_options(options.clone());
    rust.push_str("OPTIONS|");
    for position in 0..4 {
        write!(
            rust,
            "{},{},",
            band.band_member_ast_loop_type(position) as u8,
            band.band_member_isolate_ast_loop_type(position) as u8
        )
        .unwrap();
    }
    writeln!(
        rust,
        "{},{}",
        u8::from(band.is_subtree_anchored()),
        u8::from(band.band_ast_build_options().plain_is_equal(&options))
    )
    .unwrap();
    let reset = band
        .clone()
        .band_set_ast_build_options(UnionSet::empty(p.clone()));
    writeln!(
        rust,
        "RESET|{},{}",
        u8::from(reset.band_ast_build_options().is_empty().unwrap()),
        u8::from(!reset.is_subtree_anchored())
    )
    .unwrap();
    let changed = band
        .band_member_set_ast_loop_type(1, AstLoopType::Atomic)
        .band_member_set_isolate_ast_loop_type(2, AstLoopType::Default);
    let expected = UnionSet::empty(p.clone())
        .add_set(schedule_loop_option(ctx, "unroll", false, Some((0, 0))))
        .add_set(schedule_loop_option(ctx, "atomic", false, Some((1, 1))))
        .add_set(schedule_loop_option(ctx, "separate", false, Some((3, 3))))
        .add_set(schedule_loop_option(ctx, "atomic", true, Some((1, 1))))
        .add_set(anchor)
        .add_set(other);
    let matches = changed.band_ast_build_options().plain_is_equal(&expected);
    let conflict = UnionSet::empty(p)
        .add_set(schedule_loop_option(ctx, "unroll", false, Some((0, 0))))
        .add_set(schedule_loop_option(ctx, "atomic", false, Some((0, 0))));
    let conflict_rejected = catch_unwind(AssertUnwindSafe(|| {
        changed.band_set_ast_build_options(conflict)
    }))
    .is_err();
    writeln!(
        rust,
        "CHANGED|{},{}",
        u8::from(matches),
        u8::from(conflict_rejected)
    )
    .unwrap();
}

#[test]
fn same_source_schedule_invariants_and_loop_options_match_c() {
    use isl::MultiUnionPwAff;
    use std::fmt::Write;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let c = run_oracle(&["SCHEDULE_INVARIANTS".into()]);
    Context::with(|ctx| {
        let p = ctx.params_space(0);
        let domain_space = ctx
            .set_space(0, 1)
            .into_space()
            .set_tuple_name(SpaceTuple::Set, "S");
        let typed_domain = SetSpace::try_from_space(domain_space.clone()).unwrap();
        let domain = UnionSet::empty(p.clone()).add_set(Set::universe(typed_domain.clone()));
        let base = Schedule::from_domain(domain);
        let root = base.root();
        let root_rejected = catch_unwind(AssertUnwindSafe(|| {
            root.clone().insert_mark(ctx.id("outside")).unwrap()
        }))
        .is_err();
        let extension = Schedule::from_extension(UnionMap::empty(p.clone()));
        let extension_domain_rejected = catch_unwind(AssertUnwindSafe(|| {
            let _ = extension.domain();
        }))
        .is_err();
        let partial = MultiUnionPwAff::new(
            ctx.set_space(0, 4),
            vec![UnionPwAff::empty(p.clone()); 4],
            None,
        );
        let context = root
            .child_at(0)
            .insert_context(Set::universe(SetSpace::try_from_space(p.clone()).unwrap()))
            .unwrap();
        let anchored_rejected = catch_unwind(AssertUnwindSafe(|| {
            context.insert_partial_schedule(partial.clone()).unwrap()
        }))
        .is_err();
        let mut rust = format!(
            "ROOT|{},{},{},{},{}\n",
            u8::from(root_rejected),
            u8::from(extension.root().kind() == ScheduleNodeKind::Extension),
            u8::from(extension_domain_rejected),
            u8::from(extension.root().is_subtree_anchored()),
            u8::from(anchored_rejected)
        );
        let band = root.child_at(0).insert_partial_schedule(partial).unwrap();
        let local = LocalSpace::from(domain_space);
        let filters = [[0, -1], [-1, 1]].map(|row| {
            let basic = BasicSet::universe(typed_domain.clone())
                .add_constraint(Constraint::inequality(local.clone(), ctx.int_vec(row)));
            UnionSet::empty(p.clone()).add_set(Set::from_basic_set(basic))
        });
        let sequence = band.child_at(0).insert_sequence(filters).unwrap();
        let filter_rejected = catch_unwind(AssertUnwindSafe(|| {
            sequence.child_at(0).insert_mark(ctx.id("between")).unwrap()
        }))
        .is_err();
        // The crate-private ancestor and schedule-depth helpers are covered by the
        // parallel schedule unit fixture with the same expected C values.
        writeln!(rust, "CHILDREN|{},1,0,1,4", u8::from(filter_rejected)).unwrap();
        write_schedule_band_fixture(&ctx, p, band, &mut rust);
        assert_eq!(rust.trim_end(), c);
    });
}

#[test]
fn same_source_ast_integer_inputs_match_c() {
    use isl::{AstExpr, AstExprView};
    use std::panic::{AssertUnwindSafe, catch_unwind};

    Context::with(|ctx| {
        for (name, value) in [
            ("0", ctx.val(0)),
            ("-42", ctx.val(-42)),
            ("1267650600228229401496703205376", ctx.val(1_u128 << 100)),
            ("18/6", ctx.val_fraction(18, 6)),
            ("half", ctx.val_fraction(1, 2)),
            ("-7/3", ctx.val_fraction(-7, 3)),
            ("nan", ctx.val_nan()),
            ("pos_inf", ctx.val_infty()),
            ("neg_inf", ctx.val_neg_infty()),
        ] {
            let c = run_oracle(&["ASTINTEGER".into(), name.into()]);
            let rust = match catch_unwind(AssertUnwindSafe(|| AstExpr::integer(value.clone()))) {
                Ok(expression) => {
                    let AstExprView::Integer(integer) = expression.view() else {
                        panic!("expected integer expression");
                    };
                    format!("ASTINTEGER|1,{}", u8::from(integer == &value))
                }
                Err(_) => "ASTINTEGER|0,0".into(),
            };
            assert_eq!(rust, c, "{name}");
        }
    });
}

#[test]
fn same_source_ast_option_acceptance_matches_c() {
    use isl::AstBuild;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    Context::with(|ctx| {
        let context = Set::universe(SetSpace::anonymous(&ctx, 0, 1));
        let simple_option = |name| ctx.map_space(0, 1, 1).set_range_tuple_name(name);
        let separation = MapSpace::from_domain_and_range(
            SetSpace::anonymous(&ctx, 0, 1),
            SetSpace::try_from_space(
                MapSpace::anonymous(&ctx, 0, 1, 1)
                    .wrap()
                    .into_space()
                    .set_tuple_name(SpaceTuple::Set, "separation_class"),
            )
            .unwrap(),
        );
        let arbitrary_params = ctx
            .map_space(1, 1, 2)
            .set_dim_name(MapDim::Param, 0, "q")
            .set_range_tuple_name("strange");
        for (script, space) in [
            ("{ [i] -> atomic[a] }", simple_option("atomic")),
            ("{ [i] -> unknown[a] }", simple_option("unknown")),
            ("{ [i] -> [x,y] }", MapSpace::anonymous(&ctx, 0, 1, 2)),
            ("{ [i] -> separation_class[[d] -> [c]] }", separation),
            ("[q] -> { [i] -> strange[a,b] }", arbitrary_params),
        ] {
            let c = run_oracle(&["ASTOPTIONS".into(), script.into()]);
            let parameters = space.as_space().clone().params();
            let options = UnionMap::empty(parameters).add_map(Map::universe(space));
            let original = AstBuild::from_context(context.clone());
            let configured = catch_unwind(AssertUnwindSafe(|| {
                original.clone().set_options(options.clone())
            }));
            let accepted = configured.is_ok();
            assert_eq!(format!("ASTOPTIONS|{}", u8::from(accepted)), c, "{script}");
        }
    });
}

#[test]
fn same_source_val_edge_semantics_match_c() {
    fn render(v: &isl::Val) -> String {
        if v.is_integer() {
            v.to_i64().unwrap().to_string()
        } else {
            format!("{}/{}", v.num_i64().unwrap(), v.den_i64().unwrap())
        }
    }

    let unary = [
        ("floor", -7_i64, 3_i64),
        ("ceil", -7, 3),
        ("trunc", -7, 3),
        ("floor", 7, 3),
        ("abs", -3, 4),
        ("inv", 3, 4),
        ("pow2", 3, 1),
        ("pow2", -3, 1),
    ];
    for (op, n, d) in unary {
        let c = run_oracle(&["VAL".into(), op.into(), n.to_string(), d.to_string()]);
        Context::with(|ctx| {
            let v = if d == 1 {
                ctx.val(n)
            } else {
                ctx.val_fraction(n, d)
            };
            let got = match op {
                "floor" => v.floor(),
                "ceil" => v.ceil(),
                "trunc" => v.trunc(),
                "abs" => v.abs(),
                "inv" => v.inv(),
                "pow2" => v.pow2(),
                _ => unreachable!(),
            };
            assert_eq!(c, format!("VAL|{}", render(&got)), "{op} {n}/{d}");
        });
    }

    let binary = [
        ("mod", -7_i64, 3_i64),
        ("gcd", -15, 25),
        ("gcd", -15, -15),
        ("min", -5, 2),
        ("max", -5, 2),
    ];
    for (op, a, b) in binary {
        let c = run_oracle(&["VAL".into(), op.into(), a.to_string(), b.to_string()]);
        Context::with(|ctx| {
            let left = ctx.val(a);
            let right = ctx.val(b);
            let got = match op {
                "mod" => left.mod_floor(right),
                "gcd" => left.gcd(right),
                "min" => left.min(right),
                "max" => left.max(right),
                _ => unreachable!(),
            };
            assert_eq!(c, format!("VAL|{}", got.to_i64().unwrap()), "{op}");
        });
    }

    let c = run_oracle(&["VAL".into(), "sign".into(), "-3".into(), "1".into()]);
    assert_eq!(c, "VAL|-1");
}

#[test]
fn same_source_large_integer_arithmetic_matches_c() {
    let large = 1_i128 << 95;
    for (a, b) in [
        (-large, 1_i128 << 31),
        (large, -17),
        (large, 0),
        (0, -large),
        (7, -7),
        (7, 7),
    ] {
        for operation in ["add", "sub", "mul"] {
            let c = run_oracle(&["VAL".into(), operation.into(), a.to_string(), b.to_string()]);
            let expected = c.strip_prefix("VAL|").unwrap().parse::<i128>().unwrap();
            Context::with(|ctx| {
                let left = ctx.val(a);
                let right = ctx.val(b);
                let results = match operation {
                    "add" => [ctx.val(a) + &right, &left + ctx.val(b), &left + &right],
                    "sub" => [ctx.val(a) - &right, &left - ctx.val(b), &left - &right],
                    "mul" => [ctx.val(a) * &right, &left * ctx.val(b), &left * &right],
                    _ => unreachable!(),
                };
                let expected = ctx.val(expected);
                for result in results {
                    assert_eq!(result, expected, "{operation} {a} {b}");
                }
                assert_eq!(left, ctx.val(a));
                assert_eq!(right, ctx.val(b));
            });
        }
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn same_source_val_queries_arithmetic_and_exceptional_cases_match_c() {
    fn named(ctx: &Context, name: &str) -> isl::Val {
        match name {
            "nan" => ctx.val_nan(),
            "pos_inf" => ctx.val_infty(),
            "neg_inf" => ctx.val_neg_infty(),
            "zero" => ctx.val(0),
            "one" => ctx.val(1),
            "neg_one" => ctx.val(-1),
            "two" => ctx.val(2),
            "neg_two" => ctx.val(-2),
            "half" => ctx.val_fraction(1, 2),
            "neg_half" => ctx.val_fraction(-1, 2),
            "third" => ctx.val_fraction(1, 3),
            "neg_third" => ctx.val_fraction(-1, 3),
            _ => unreachable!("unknown named value"),
        }
    }

    fn token(value: &isl::Val) -> String {
        if value.is_nan() {
            "nan".to_owned()
        } else if value.is_pos_infinity() {
            "+inf".to_owned()
        } else if value.is_neg_infinity() {
            "-inf".to_owned()
        } else if value.is_integer() {
            value.num_i64().expect("small numerator").to_string()
        } else {
            format!(
                "{}/{}",
                value.num_i64().expect("small numerator"),
                value.den_i64().expect("small denominator")
            )
        }
    }

    const NAMES: &[&str] = &[
        "nan",
        "pos_inf",
        "neg_inf",
        "zero",
        "one",
        "neg_one",
        "two",
        "neg_two",
        "half",
        "neg_half",
        "third",
        "neg_third",
    ];
    Context::with(|ctx| {
        const INTEGERS: &[&str] = &["zero", "one", "neg_one", "two", "neg_two"];

        for name in NAMES {
            let c = run_oracle(&["VAL".into(), "query".into(), (*name).into()]);
            let value = named(&ctx, name);
            let predicates = [
                value.is_zero(),
                value.is_one(),
                value.is_neg_one(),
                value.is_non_negative(),
                value.is_non_positive(),
                value.is_positive(),
                value.is_negative(),
                value.is_integer(),
                value.is_rational(),
                value.is_nan(),
                value.is_pos_infinity(),
                value.is_neg_infinity(),
            ]
            .map(u8::from)
            .map(|value| value.to_string())
            .join(",");
            let sign = match value.sign() {
                None => 9,
                Some(std::cmp::Ordering::Less) => -1,
                Some(std::cmp::Ordering::Equal) => 0,
                Some(std::cmp::Ordering::Greater) => 1,
            };
            let finite = if value.is_rational() {
                format!(
                    "|{}|{}|{}|{:016x}",
                    value.num_i64().expect("small numerator"),
                    value.den_i64().expect("small denominator"),
                    token(&value.denominator().expect("finite denominator")),
                    value.to_f64().to_bits()
                )
            } else {
                "|-|-|-|-".to_owned()
            };
            let rust = format!("VALQ|{}|{predicates}|{sign}{finite}|1", token(&value));
            assert_eq!(rust, c, "query {name}");
        }

        for name in NAMES {
            for operation in ["floor", "ceil", "trunc", "abs", "inv", "neg"] {
                let c = run_oracle(&["VAL".into(), operation.into(), (*name).into()]);
                let value = named(&ctx, name);
                let result = match operation {
                    "floor" => value.floor(),
                    "ceil" => value.ceil(),
                    "trunc" => value.trunc(),
                    "abs" => value.abs(),
                    "inv" => value.inv(),
                    "neg" => -value,
                    _ => unreachable!(),
                };
                assert_eq!(format!("VAL|{}", token(&result)), c, "{operation} {name}");
            }
        }
        for name in ["neg_two", "neg_one", "zero", "one", "two"] {
            let c = run_oracle(&["VAL".into(), "pow2".into(), name.into()]);
            let result = named(&ctx, name).pow2();
            assert_eq!(format!("VAL|{}", token(&result)), c, "pow2 {name}");
        }

        for left_name in NAMES {
            for right_name in NAMES {
                let c = run_oracle(&[
                    "VAL".into(),
                    "all".into(),
                    (*left_name).into(),
                    (*right_name).into(),
                ]);
                let left = named(&ctx, left_name);
                let right = named(&ctx, right_name);
                let values = [
                    token(&(left.clone() + right.clone())),
                    token(&(left.clone() - right.clone())),
                    token(&(left.clone() * right.clone())),
                    token(&(left.clone() / right.clone())),
                    token(&left.clone().min(right.clone())),
                    token(&left.clone().max(right.clone())),
                ];
                let comparisons = [
                    left < right,
                    left <= right,
                    left > right,
                    left >= right,
                    left == right,
                    left.is_ne(&right),
                    left.abs_eq(&right),
                ]
                .map(u8::from)
                .map(|value| value.to_string())
                .join(",");
                let rust = format!("VALALL|{}|{comparisons}", values.join("|"));
                assert_eq!(rust, c, "{left_name} versus {right_name}");
            }
        }
        for left_name in INTEGERS {
            for right_name in INTEGERS {
                let left = named(&ctx, left_name);
                let right = named(&ctx, right_name);
                let c = run_oracle(&[
                    "VAL".into(),
                    "gcd".into(),
                    (*left_name).into(),
                    (*right_name).into(),
                ]);
                assert_eq!(
                    format!("VAL|{}", token(&left.clone().gcd(right.clone()))),
                    c,
                    "gcd {left_name} {right_name}"
                );
                let c = run_oracle(&[
                    "VAL".into(),
                    "divisible".into(),
                    (*left_name).into(),
                    (*right_name).into(),
                ]);
                assert_eq!(
                    format!("VALBOOL|{}", u8::from(left.is_divisible_by(&right))),
                    c,
                    "divisible {left_name} {right_name}"
                );
                if !right.is_zero() {
                    let c = run_oracle(&[
                        "VAL".into(),
                        "mod".into(),
                        (*left_name).into(),
                        (*right_name).into(),
                    ]);
                    assert_eq!(
                        format!("VAL|{}", token(&left.mod_floor(right))),
                        c,
                        "mod {left_name} {right_name}"
                    );
                }
            }
        }
    });
}

#[test]
fn same_source_val_to_f64_matches_c_at_precision_and_exponent_boundaries() {
    fn compare(value: &isl::Val, rational: String) {
        let arguments = ["VAL".into(), "to_f64".into(), rational];
        let c = run_oracle(&arguments);
        assert_eq!(
            format!("VALF64|{:016x}", value.to_f64().to_bits()),
            c,
            "{}",
            arguments[2]
        );
    }

    Context::with(|ctx| {
        let inline = (1_i128 << 54) + 3;
        let heap = (1_i128 << 96) + (3_i128 << 42);
        for numerator in [inline, -inline, heap, -heap] {
            compare(&ctx.val(numerator), numerator.to_string());
            compare(&(ctx.val(numerator) / ctx.val(7)), format!("{numerator}/7"));
            compare(
                &(ctx.val(7) / ctx.val(numerator)),
                format!("{}/{}", 7 * numerator.signum(), numerator.abs()),
            );
        }

        let limit = ctx.val(1024).pow2();
        let decimal_limit = num_bigint::BigInt::from(1) << 1024_u32;
        compare(&(&limit - 1), (&decimal_limit - 1_u32).to_string());
        compare(&limit, decimal_limit.to_string());
        compare(&(-&limit), format!("-{decimal_limit}"));
        compare(&(ctx.val(-1) / limit), format!("-1/{decimal_limit}"));
    });
}

#[test]
fn same_source_value_chunk_import_and_export_match_c() {
    use std::fmt::Write as _;

    fn encode_hex(bytes: &[u8]) -> String {
        bytes.iter().fold(String::new(), |mut hex, byte| {
            write!(hex, "{byte:02x}").unwrap();
            hex
        })
    }

    Context::with(|ctx| {
        for chunk_bytes in [1_usize, 2, 3, 4, 5, 8, 16] {
            let inputs = [
                Vec::new(),
                vec![0; chunk_bytes],
                (0..chunk_bytes)
                    .map(|position| u8::try_from((position * 17 + 3) % 256).unwrap())
                    .collect(),
                (0..3 * chunk_bytes)
                    .map(|position| u8::try_from((position * 29 + 7) % 256).unwrap())
                    .collect(),
            ];
            for input in inputs {
                for negative in [false, true] {
                    let encoded = encode_hex(&input);
                    let c = run_oracle(&[
                        "VALCHUNKS".into(),
                        chunk_bytes.to_string(),
                        encoded,
                        u8::from(negative).to_string(),
                    ]);
                    let mut value = ctx.val_from_chunks(chunk_bytes, &input);
                    if negative {
                        value = -value;
                    }
                    let output = value
                        .abs_num_chunks(chunk_bytes)
                        .expect("integer chunk export");
                    let output_chunks = output.len() / chunk_bytes;
                    let output = encode_hex(&output);
                    let rust = format!("VALCHUNKS|{output_chunks}|{output}");
                    assert_eq!(
                        rust, c,
                        "chunk_bytes={chunk_bytes} input={input:?} negative={negative}"
                    );
                }
            }
        }
    });
}
#[test]
fn same_source_space_product_and_mat_product_match_c() {
    let c = run_oracle(&[
        "SPROD".into(),
        "0".into(),
        "2".into(),
        "3".into(),
        "x".into(),
    ]);
    Context::with(|ctx| {
        let a = SetSpace::anonymous(&ctx, 0, 2)
            .into_space()
            .set_tuple_name(isl::SpaceTuple::Set, "A");
        let b = SetSpace::anonymous(&ctx, 0, 3)
            .into_space()
            .set_tuple_name(isl::SpaceTuple::Set, "B");
        let prod = SetSpace::try_from_space(a)
            .unwrap()
            .product(SetSpace::try_from_space(b).unwrap());
        assert!(prod.is_wrapping());
        assert_eq!(prod.as_space().dim(isl::SpaceDim::Set), Some(5));
        assert_eq!(
            c,
            format!(
                "SPROD|1|5|{}",
                prod.as_space()
                    .tuple_name(isl::SpaceTuple::Set)
                    .unwrap_or("-")
            )
        );
    });

    let c = run_oracle(&[
        "MATPROD".into(),
        "2".into(),
        "2".into(),
        "1".into(),
        "2".into(),
        "3".into(),
        "4".into(),
        "2".into(),
        "2".into(),
        "0".into(),
        "1".into(),
        "0".into(),
        "1".into(),
    ]);
    Context::with(|ctx| {
        let m = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
        let idish = ctx.int_mat(vec![vec![0, 1], vec![0, 1]]);
        let p = m.product(idish);
        let mut parts = Vec::new();
        for r in 0..p.rows() {
            for col in 0..p.cols() {
                parts.push(p.element(r, col).to_i64().unwrap().to_string());
            }
        }
        assert_eq!(
            c,
            format!("MATPROD|{}|{}|{}", p.rows(), p.cols(), parts.join(","))
        );
    });
}

#[test]
fn same_source_hermite_kernel_and_lift_match_c() {
    // Hermite identities
    let reference = run_oracle(&[
        "HERMITE".into(),
        "2".into(),
        "2".into(),
        "1".into(),
        "2".into(),
        "3".into(),
        "4".into(),
    ]);
    assert_eq!(reference, "HERMITE|1|1");
    Context::with(|ctx| {
        let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
        let (hermite, transform, inverse) = matrix.clone().left_hermite(false);
        assert!(matrix.clone().product(transform).is_equal(&hermite));
        assert!(hermite.product(inverse).is_equal(&matrix));
    });

    let reference = run_oracle(&[
        "KERNEL".into(),
        "2".into(),
        "3".into(),
        "1".into(),
        "2".into(),
        "3".into(),
        "2".into(),
        "4".into(),
        "6".into(),
    ]);
    Context::with(|ctx| {
        let matrix = ctx.int_mat(vec![vec![1, 2, 3], vec![2, 4, 6]]);
        let kernel = matrix.clone().right_kernel();
        let prod = matrix.product(kernel.clone());
        for row in 0..prod.rows() {
            for col in 0..prod.cols() {
                assert!(prod.element(row, col).is_zero());
            }
        }
        let parts: Vec<_> = reference
            .strip_prefix("KERNEL|")
            .unwrap()
            .split('|')
            .collect();
        assert_eq!(parts[0], kernel.rows().to_string());
        assert_eq!(parts[1], kernel.cols().to_string());
        assert_eq!(parts[2], "1");
    });

    // zero-div lifting shape
    let reference = run_oracle(&["LIFT".into(), "2".into(), "0".into()]);
    Context::with(|ctx| {
        let lift = LocalSpace::from(ctx.set_space(0, 2)).lifting();
        let parts: Vec<_> = reference
            .strip_prefix("LIFT|")
            .unwrap()
            .split('|')
            .collect();
        // in/out dims of resulting basic map
        assert_eq!(parts[2].parse::<i32>().unwrap_or(-1), 0);
        assert!(lift.n_inequality() == 0 || lift.is_universe().unwrap());
        let _ = parts;
    });
}

#[test]
fn same_source_basic_set_local_div_matches_c() {
    for unknown_sibling in [false, true] {
        let c = run_oracle(&["BSETDIV".into(), usize::from(unknown_sibling).to_string()]);
        let rust = Context::with(|ctx| {
            let mut local = LocalSpace::from(ctx.set_space(1, 2))
                .add_division(3_i64, ctx.int_vec([1, 1, 1, 0]));
            if unknown_sibling {
                local = local.add_unknown();
            }
            let set = BasicSet::from_local_space(local);
            let extracted =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| set.local_div(0)));
            let Ok(div) = extracted else {
                return "ERR".to_owned();
            };
            let denominator = div
                .denominator()
                .and_then(|value| value.to_i64())
                .expect("small denominator");
            let coefficients = div.coefficients().expect("finite division");
            let mut fields = vec!["AFF".to_owned(), denominator.to_string()];
            fields.extend((0..coefficients.len()).map(|position| {
                coefficients
                    .element(position)
                    .to_i64()
                    .expect("small coefficient")
                    .to_string()
            }));
            fields.join("|")
        });
        assert_eq!(rust, c, "unknown_sibling={unknown_sibling}");
    }
}

#[test]
fn same_source_div_insert_rows_match_c() {
    fn parse_divs(s: &str) -> (usize, usize, Vec<Vec<i64>>) {
        let body = s.strip_prefix("DIVS|").expect("prefix");
        let mut parts = body.split(';');
        let header = parts.next().unwrap();
        let (nr, nc) = {
            let mut h = header.split('|');
            (
                h.next().unwrap().parse().unwrap(),
                h.next().unwrap().parse().unwrap(),
            )
        };
        let rows: Vec<Vec<i64>> = parts
            .filter(|p| !p.is_empty())
            .map(|p| p.split(',').map(|x| x.parse().unwrap()).collect())
            .collect();
        assert_eq!(rows.len(), nr);
        (nr, nc, rows)
    }

    for (pos, n) in [(0usize, 1usize), (1, 1), (2, 1), (1, 2)] {
        let c = run_oracle(&["DIVINSERT".into(), pos.to_string(), n.to_string()]);
        let (nr, nc, c_rows) = parse_divs(&c);
        Context::with(|ctx| {
            let ls = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_division(3_i64, ctx.int_vec([5, 7, 11]))
                .insert_dims(LocalSpaceDim::Div, pos, n);
            let (rr, cc, r_rows) = local_div_matrix_i64(&ls);
            assert_eq!((rr, cc), (nr, nc));
            assert_eq!(r_rows, c_rows, "pos={pos} n={n}");
        });
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn same_source_local_space_tuple_extraction_matches_c() {
    #[derive(Debug, Eq, PartialEq)]
    struct ConstraintRow {
        kind: char,
        coefficients: Vec<i64>,
    }

    fn parse_matrix(line: &str) -> (usize, usize, usize, usize, usize, Vec<Vec<i64>>) {
        let mut parts = line
            .strip_prefix("LSEXTRACT|")
            .expect("local-space prefix")
            .split(';');
        let header = parts.next().expect("local-space header");
        let mut header = header
            .split('|')
            .map(|value| value.parse::<usize>().unwrap());
        let shape = (
            header.next().unwrap(),
            header.next().unwrap(),
            header.next().unwrap(),
            header.next().unwrap(),
            header.next().unwrap(),
        );
        assert!(header.next().is_none());
        let rows = parts
            .map(|row| row.split(',').map(|value| value.parse().unwrap()).collect())
            .collect::<Vec<Vec<i64>>>();
        assert_eq!(rows.len(), shape.3);
        assert!(rows.iter().all(|row| row.len() == shape.4));
        (shape.0, shape.1, shape.2, shape.3, shape.4, rows)
    }

    fn parse_affs(line: &str) -> Vec<(usize, Vec<i64>)> {
        line.strip_prefix("AFFS")
            .expect("affine prefix")
            .split(';')
            .filter(|entry| !entry.is_empty())
            .map(|entry| {
                let values = entry
                    .split(',')
                    .map(|value| value.parse::<i64>().unwrap())
                    .collect::<Vec<_>>();
                let position = usize::try_from(values[0]).unwrap();
                let size = usize::try_from(values[1]).unwrap();
                assert_eq!(values.len(), size + 2);
                (position, values[2..].to_vec())
            })
            .collect()
    }

    fn parse_basic_map(
        line: &str,
    ) -> (usize, usize, usize, usize, usize, usize, Vec<ConstraintRow>) {
        let mut parts = line
            .strip_prefix("BMAP|")
            .expect("basic-map prefix")
            .split(';');
        let mut header = parts
            .next()
            .expect("basic-map header")
            .split('|')
            .map(|value| value.parse::<usize>().unwrap());
        let shape = (
            header.next().unwrap(),
            header.next().unwrap(),
            header.next().unwrap(),
            header.next().unwrap(),
            header.next().unwrap(),
            header.next().unwrap(),
        );
        assert!(header.next().is_none());
        let rows = parts
            .map(|entry| ConstraintRow {
                kind: entry.chars().next().unwrap(),
                coefficients: entry[1..]
                    .split(',')
                    .filter(|value| !value.is_empty())
                    .map(|value| value.parse().unwrap())
                    .collect(),
            })
            .collect::<Vec<_>>();
        (shape.0, shape.1, shape.2, shape.3, shape.4, shape.5, rows)
    }

    fn rust_constraints(map: &BasicMap) -> Vec<ConstraintRow> {
        map.constraints()
            .into_iter()
            .map(|constraint| {
                let coefficients = constraint.coefficients();
                ConstraintRow {
                    kind: match constraint.kind() {
                        ConstraintKind::Equality => 'E',
                        ConstraintKind::Inequality => 'I',
                    },
                    coefficients: (0..coefficients.len())
                        .map(|position| {
                            coefficients
                                .element(position)
                                .to_i64()
                                .expect("small coefficient")
                        })
                        .collect(),
                }
            })
            .collect()
    }

    let cases = [
        (2_usize, 0_usize, 3_usize, vec![]),
        (0, 1, 1, vec![vec![2, 1, 3, 5]]),
        (
            1,
            2,
            3,
            vec![
                vec![2, 10, 11, 21, 22, 31, 32, 33],
                vec![0; 9],
                vec![5, 40, 41, 51, 52, 61, 62, 63, 71, 0],
            ],
        ),
        (
            0,
            3,
            1,
            vec![vec![2, 1, 2, 3, 4, 5], vec![3, 6, 7, 8, 9, 10, 11]],
        ),
        // Two explicitly unknown divisions surround a dependent chain and
        // an independent, completely known chain.
        (
            0,
            1,
            1,
            vec![
                vec![0; 4],
                vec![2, 1, 3, 4, 5],
                vec![3, 2, 4, 6, 0, 7],
                vec![5, 3, 2, 3, 0, 0, 0],
                vec![7, 4, 6, 8, 0, 0, 0, 11],
                vec![0; 9],
            ],
        ),
        (0, 2, 0, vec![]),
    ];

    for (case_index, (parameters, input, output, divisions)) in cases.iter().enumerate() {
        for direction in ["domain", "range"] {
            let mut arguments = vec![
                "LSEXTRACT".to_owned(),
                direction.to_owned(),
                parameters.to_string(),
                input.to_string(),
                output.to_string(),
                divisions.len().to_string(),
            ];
            arguments.extend(
                divisions
                    .iter()
                    .flatten()
                    .map(std::string::ToString::to_string),
            );
            let oracle = run_oracle(&arguments);
            let lines = oracle.lines().collect::<Vec<_>>();
            assert_eq!(lines.len(), 3, "case={case_index} direction={direction}");
            let c_matrix = parse_matrix(lines[0]);
            let c_affs = parse_affs(lines[1]);
            let c_lift = parse_basic_map(lines[2]);

            Context::with(|ctx| {
                let mut local = LocalSpace::from(ctx.map_space(*parameters, *input, *output));
                for row in divisions {
                    if row[0] == 0 {
                        assert!(row.iter().all(|value| *value == 0));
                        local = local.add_unknown();
                    } else {
                        local = local.add_division(row[0], ctx.int_vec(row[1..].iter().copied()));
                    }
                }
                let retained = local.clone();
                let extracted = if direction == "domain" {
                    local.domain()
                } else {
                    local.range()
                };
                let set_dimensions = if direction == "domain" {
                    *input
                } else {
                    *output
                };
                assert_eq!(
                    (
                        extracted.space().n_param(),
                        0,
                        extracted.space().dim(SpaceDim::Set).unwrap(),
                    ),
                    (c_matrix.0, c_matrix.1, c_matrix.2),
                    "case={case_index} direction={direction}",
                );
                assert_eq!(
                    local_div_matrix_i64(&extracted),
                    (c_matrix.3, c_matrix.4, c_matrix.5),
                    "case={case_index} direction={direction}",
                );
                assert_eq!(extracted.space().dim(SpaceDim::Set), Some(set_dimensions));

                let rust_affs = (0..extracted.n_div())
                    .filter(|position| extracted.div_is_known(*position))
                    .map(|position| {
                        let aff = extracted.div(position);
                        let mut values = vec![
                            aff.denominator()
                                .and_then(|value| value.to_i64())
                                .expect("finite small denominator"),
                        ];
                        let coefficients = aff.coefficients().expect("finite affine");
                        values.extend((0..coefficients.len()).map(|coefficient| {
                            coefficients
                                .element(coefficient)
                                .to_i64()
                                .expect("small coefficient")
                        }));
                        (position, values)
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    rust_affs, c_affs,
                    "division extraction case={case_index} direction={direction}",
                );

                let lift = extracted.lifting();
                assert_eq!(
                    (
                        lift.space().n_param(),
                        lift.space().dim(SpaceDim::In).unwrap(),
                        lift.space().dim(SpaceDim::Out).unwrap(),
                        lift.local_space().n_div(),
                        lift.n_equality(),
                        lift.n_inequality(),
                    ),
                    (c_lift.0, c_lift.1, c_lift.2, c_lift.3, c_lift.4, c_lift.5),
                    "lifting shape case={case_index} direction={direction}",
                );
                assert_eq!(
                    rust_constraints(&lift),
                    c_lift.6,
                    "lifting rows case={case_index} direction={direction}",
                );

                assert!(retained.space().is_map());
                assert_eq!(retained.space().dim(SpaceDim::In), Some(*input));
                assert_eq!(retained.space().dim(SpaceDim::Out), Some(*output));
            });
        }
    }
}

#[test]
fn same_source_lifting_constraints_match_c() {
    #[derive(Debug, PartialEq, Eq)]
    struct Row {
        kind: char,
        coeffs: Vec<i64>,
    }

    fn parse_bmap(s: &str) -> (usize, usize, usize, usize, Vec<Row>) {
        let body = s.strip_prefix("BMAP|").expect("prefix");
        let mut parts = body.split(';');
        let header = parts.next().unwrap();
        let mut h = header.split('|');
        let nparam: usize = h.next().unwrap().parse().unwrap();
        let n_in: usize = h.next().unwrap().parse().unwrap();
        let n_out: usize = h.next().unwrap().parse().unwrap();
        let n_div: usize = h.next().unwrap().parse().unwrap();
        let _n_eq: usize = h.next().unwrap().parse().unwrap();
        let _n_ineq: usize = h.next().unwrap().parse().unwrap();
        let rows: Vec<Row> = parts
            .filter(|p| !p.is_empty())
            .map(|p| {
                let kind = p.chars().next().unwrap();
                let coeffs = p[1..]
                    .split(',')
                    .filter(|x| !x.is_empty())
                    .map(|x| x.parse().unwrap())
                    .collect();
                Row { kind, coeffs }
            })
            .collect();
        (nparam, n_in, n_out, n_div, rows)
    }

    fn rust_rows(m: &BasicMap) -> Vec<Row> {
        let mut out = Vec::new();
        for c in m.constraints() {
            let kind = match c.kind() {
                ConstraintKind::Equality => 'E',
                ConstraintKind::Inequality => 'I',
            };
            let coeffs = (0..c.coefficients().len())
                .map(|i| c.coefficients().element(i).to_i64().expect("small"))
                .collect();
            out.push(Row { kind, coeffs });
        }
        out
    }

    // kind 0: zero-div set(0,2)
    {
        let c = run_oracle(&["LIFTDUMP".into(), "0".into()]);
        let (np, ni, no, nd, c_rows) = parse_bmap(&c);
        Context::with(|ctx| {
            let m = LocalSpace::from(ctx.set_space(0, 2)).lifting();
            assert_eq!(m.space().n_param(), np);
            assert_eq!(m.space().dim(isl::SpaceDim::In).unwrap(), ni);
            assert_eq!(m.space().dim(isl::SpaceDim::Out).unwrap(), no);
            assert_eq!(m.local_space().n_div(), nd);
            assert_eq!(rust_rows(&m), c_rows, "zero-div lifting");
        });
    }
    // kind 1: one known div
    {
        let c = run_oracle(&["LIFTDUMP".into(), "1".into()]);
        let (_, _, _, _, c_rows) = parse_bmap(&c);
        Context::with(|ctx| {
            let m = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .lifting();
            assert_eq!(rust_rows(&m), c_rows, "one known div lifting");
        });
    }
    // kind 2: two known divs with dependency
    {
        let c = run_oracle(&["LIFTDUMP".into(), "2".into()]);
        let (_, _, _, _, c_rows) = parse_bmap(&c);
        Context::with(|ctx| {
            let m = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_division(3_i64, ctx.int_vec([5, 7, 11]))
                .lifting();
            assert_eq!(rust_rows(&m), c_rows, "two known div lifting");
        });
    }
    // kind 3: unknown + known with param
    {
        let c = run_oracle(&["LIFTDUMP".into(), "3".into()]);
        let (_, _, _, _, c_rows) = parse_bmap(&c);
        Context::with(|ctx| {
            let m = LocalSpace::from(ctx.set_space(1, 1))
                .add_unknown()
                .add_division(4_i64, ctx.int_vec([2, 1, 5, 0]))
                .lifting();
            assert_eq!(rust_rows(&m), c_rows, "unknown+known lifting");
        });
    }
}

fn named_multi_val_set(
    ctx: &Context,
    parameters: usize,
    dimensions: usize,
    tuple: &str,
    prefix: &str,
    reverse_parameters: bool,
) -> SetSpace {
    let mut space = ctx.set_space(parameters, dimensions).set_tuple_name(tuple);
    for position in 0..parameters {
        let label = if reverse_parameters {
            parameters - 1 - position
        } else {
            position
        };
        space = space.set_dim_name(SetDim::Param, position, format!("p{label}"));
    }
    for position in 0..dimensions {
        space = space.set_dim_name(SetDim::Set, position, format!("{prefix}{position}"));
    }
    space
}

fn anonymous_metadata_set(ctx: &Context, dimensions: usize) -> SetSpace {
    let mut space = ctx
        .set_space(0, dimensions)
        .into_space()
        .set_tuple_id(SpaceTuple::Set, ctx.anonymous_id());
    for position in 0..dimensions {
        space = space.set_dim_id(SpaceDim::Set, position, ctx.anonymous_id());
    }
    SetSpace::try_from_space(space).expect("set space")
}

fn multi_val_sequence(space: SetSpace, first: i64) -> MultiVal {
    let count = space.as_space().dim(SpaceDim::Set).expect("set dimension");
    let ctx = space.as_space().ctx().clone();
    MultiVal::new(
        space,
        (0..count)
            .map(|position| ctx.val(first + i64::try_from(position).unwrap()))
            .collect(),
    )
}

#[allow(clippy::too_many_arguments)]
fn map_multi_val(
    ctx: &Context,
    parameters: usize,
    inputs: usize,
    outputs: usize,
    range_tuple: &str,
    range_prefix: &str,
    reverse_parameters: bool,
    first: i64,
) -> MultiVal {
    let mut multi = multi_val_sequence(
        named_multi_val_set(
            ctx,
            parameters,
            outputs,
            range_tuple,
            range_prefix,
            reverse_parameters,
        ),
        first,
    )
    .from_range()
    .insert_domain_dims(0, inputs)
    .set_tuple_name(SpaceTuple::In, "A");
    for position in 0..inputs {
        multi = multi.set_dim_name(SpaceDim::In, position, format!("a{position}"));
    }
    multi
}

fn fraction_multi_val(ctx: &Context, right: bool) -> MultiVal {
    let values = if right {
        vec![ctx.val_fraction(1, 2), ctx.val_fraction(4, 3), ctx.val(-2)]
    } else {
        vec![ctx.val_fraction(3, 2), ctx.val_fraction(-7, 3), ctx.val(5)]
    };
    MultiVal::new(named_multi_val_set(ctx, 0, 3, "V", "v", false), values)
}

fn render_space_dimensions(space: &Space, dimension: SpaceDim) -> String {
    let count = space.dim(dimension).expect("applicable dimension");
    let names = (0..count)
        .map(|position| space.dim_name(dimension, position).unwrap_or("-"))
        .collect::<Vec<_>>()
        .join(",");
    let ids = (0..count)
        .map(|position| usize::from(space.has_dim_id(dimension, position)).to_string())
        .collect::<Vec<_>>()
        .join(",");
    format!("{count}[{names}]I[{ids}]")
}

fn render_space_tuple(space: &Space, tuple: SpaceTuple, dimension: SpaceDim) -> String {
    let name = space.tuple_name(tuple).unwrap_or("-");
    let nested = space
        .nested(tuple)
        .map_or_else(|| "-".to_owned(), render_space_tree);
    format!(
        "T[{name}]I{}D{}N[{nested}]",
        usize::from(space.has_tuple_id(tuple)),
        render_space_dimensions(space, dimension)
    )
}

fn render_space_tree(space: &Space) -> String {
    let parameters = render_space_dimensions(space, SpaceDim::Param);
    if space.is_set() {
        format!(
            "S{{P{parameters};S{{{}}}}}",
            render_space_tuple(space, SpaceTuple::Set, SpaceDim::Set)
        )
    } else {
        format!(
            "M{{P{parameters};I{{{}}};O{{{}}}}}",
            render_space_tuple(space, SpaceTuple::In, SpaceDim::In),
            render_space_tuple(space, SpaceTuple::Out, SpaceDim::Out)
        )
    }
}

fn render_multi_val(multi: &MultiVal) -> String {
    let values = multi
        .iter()
        .map(|value| {
            let numerator = value.num_i64().expect("small finite numerator");
            let denominator = value.den_i64().expect("small finite denominator");
            if denominator == 1 {
                numerator.to_string()
            } else {
                format!("{numerator}/{denominator}")
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "MVAL|{}|{}|{values}",
        render_space_tree(multi.space()),
        multi.len()
    )
}

#[allow(clippy::too_many_lines)]
fn rust_multi_val_operation(ctx: &Context, operation: &str) -> MultiVal {
    match operation {
        "base" => multi_val_sequence(named_multi_val_set(ctx, 2, 3, "R", "r", false), 1),
        "zero" => MultiVal::zero(named_multi_val_set(ctx, 1, 3, "R", "r", false)),
        "from_range" => {
            multi_val_sequence(named_multi_val_set(ctx, 1, 3, "R", "r", false), 1).from_range()
        }
        "set_at" => {
            multi_val_sequence(named_multi_val_set(ctx, 1, 3, "R", "r", false), 1).set_at(1, 41)
        }
        "metadata" => multi_val_sequence(named_multi_val_set(ctx, 1, 3, "R", "r", false), 1)
            .set_tuple_name(SpaceTuple::Set, "Changed")
            .set_dim_name(SpaceDim::Param, 0, "q")
            .set_dim_name(SpaceDim::Set, 1, "middle"),
        "metadata_ids" | "reset_metadata_ids" => {
            let multi = map_multi_val(ctx, 1, 2, 3, "R", "r", false, 1)
                .set_tuple_id(SpaceTuple::In, ctx.id("InputId"))
                .set_range_tuple_id(ctx.id("RangeId"))
                .set_dim_id(SpaceDim::Param, 0, ctx.id("parameter"))
                .set_dim_id(SpaceDim::In, 1, ctx.id("input"))
                .set_dim_id(SpaceDim::Out, 2, ctx.anonymous_id());
            if operation == "reset_metadata_ids" {
                multi.reset_tuple_id(SpaceTuple::In).reset_range_tuple_id()
            } else {
                multi
            }
        }
        "insert_domain_zero" => {
            multi_val_sequence(named_multi_val_set(ctx, 1, 3, "R", "r", false), 1)
                .insert_domain_dims(0, 0)
        }
        "insert_domain_zero_map" => {
            map_multi_val(ctx, 1, 2, 3, "R", "r", false, 1).insert_domain_dims(1, 0)
        }
        "insert_domain_zero_unnamed_set" => {
            multi_val_sequence(SetSpace::anonymous(ctx, 0, 3), 1).insert_domain_dims(usize::MAX, 0)
        }
        "insert_domain_zero_named_map_invalid_pos" => {
            map_multi_val(ctx, 1, 2, 3, "R", "r", false, 1).insert_domain_dims(usize::MAX, 0)
        }
        "insert_params" => map_multi_val(ctx, 2, 2, 3, "R", "r", false, 1).insert_params(1, 2),
        "add_params" => map_multi_val(ctx, 2, 2, 3, "R", "r", false, 1).add_params(2),
        "insert_domain" => map_multi_val(ctx, 1, 2, 3, "R", "r", false, 1).insert_domain_dims(1, 2),
        "add_domain" => map_multi_val(ctx, 1, 2, 3, "R", "r", false, 1).add_domain_dims(2),
        "drop_params" => map_multi_val(ctx, 3, 2, 3, "R", "r", false, 1).project_out_params(1..2),
        "drop_domain" => map_multi_val(ctx, 1, 3, 3, "R", "r", false, 1).project_out_domain(1..2),
        "drop_range" => map_multi_val(ctx, 1, 2, 4, "R", "r", false, 1).project_out_range(1..3),
        "project_domain_params" => {
            map_multi_val(ctx, 1, 2, 3, "R", "r", false, 1).project_domain_on_params()
        }
        "range_product_zero_left" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 0, 0, "B", "b", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 0, 2, "D", "d", false), 10);
            left.range_product(right)
        }
        "range_product_zero_right"
        | "flatten_range_zero_right"
        | "factor_range_zero_right"
        | "product_zero_right" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 0, 2, "B", "b", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 0, 0, "D", "d", false), 10);
            if operation == "product_zero_right" {
                left.product(right)
            } else {
                let product = left.range_product(right);
                match operation {
                    "range_product_zero_right" => product,
                    "flatten_range_zero_right" => product.flatten_range(),
                    "factor_range_zero_right" => product.factor_range(),
                    _ => unreachable!(),
                }
            }
        }
        "range_product_anonymous_metadata"
        | "flatten_range_anonymous_metadata"
        | "factor_range_anonymous_metadata" => {
            let left = multi_val_sequence(anonymous_metadata_set(ctx, 2), 1);
            let right = multi_val_sequence(anonymous_metadata_set(ctx, 3), 10);
            let product = left.range_product(right);
            match operation {
                "range_product_anonymous_metadata" => product,
                "flatten_range_anonymous_metadata" => product.flatten_range(),
                "factor_range_anonymous_metadata" => product.factor_range(),
                _ => unreachable!(),
            }
        }
        "range_product_nested_inputs"
        | "flatten_range_nested_inputs"
        | "factor_range_nested_inputs" => {
            let left_space = named_map_space(ctx, 0, 1, 2).wrap();
            let right_space = named_map_space(ctx, 0, 2, 1).wrap();
            let product = multi_val_sequence(left_space, 1)
                .range_product(multi_val_sequence(right_space, 10));
            match operation {
                "range_product_nested_inputs" => product,
                "flatten_range_nested_inputs" => product.flatten_range(),
                "factor_range_nested_inputs" => product.factor_range(),
                _ => unreachable!(),
            }
        }
        "range_product_set" | "flat_range_product_set" | "product_set" | "factor_range" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 1, 2, "B", "b", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 1, 3, "D", "d", false), 10);
            if operation == "product_set" {
                left.product(right)
            } else {
                let product = left.range_product(right);
                match operation {
                    "range_product_set" => product,
                    "flat_range_product_set" => product.flatten_range(),
                    "factor_range" => product.factor_range(),
                    _ => unreachable!(),
                }
            }
        }
        "range_product_map"
        | "flat_range_product_map"
        | "product_map"
        | "range_factor_domain_map"
        | "range_factor_range_map" => {
            let left = map_multi_val(ctx, 1, 2, 2, "B", "b", false, 1);
            let right = map_multi_val(ctx, 1, 2, 3, "D", "d", false, 10);
            if operation == "product_map" {
                left.product(right)
            } else {
                let product = left.range_product(right);
                match operation {
                    "range_product_map" => product,
                    "flat_range_product_map" => product.flatten_range(),
                    "range_factor_domain_map" => product.range_factor_domain(),
                    "range_factor_range_map" => product.range_factor_range(),
                    _ => unreachable!(),
                }
            }
        }
        "range_splice_set_start" | "range_splice_set_end" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 1, 3, "B", "b", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 1, 2, "D", "d", false), 10);
            let position = if operation == "range_splice_set_start" {
                0
            } else {
                3
            };
            left.range_splice(position, right)
        }
        "range_splice_set_zero" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 0, 3, "B", "b", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 0, 0, "D", "d", false), 10);
            left.range_splice(1, right)
        }
        "range_splice_anonymous_metadata" => {
            let left = multi_val_sequence(anonymous_metadata_set(ctx, 3), 1);
            let right = multi_val_sequence(anonymous_metadata_set(ctx, 2), 10);
            left.range_splice(1, right)
        }
        "range_splice_nested_inputs" => {
            let left_space = named_map_space(ctx, 0, 1, 2).wrap();
            let right_space = named_map_space(ctx, 0, 1, 1).wrap();
            multi_val_sequence(left_space, 1).range_splice(1, multi_val_sequence(right_space, 10))
        }
        "range_splice_map_end" => {
            let left = map_multi_val(ctx, 1, 2, 3, "B", "b", false, 1);
            let right = map_multi_val(ctx, 1, 2, 2, "D", "d", false, 10);
            left.range_splice(3, right)
        }
        "range_splice_align" => {
            let left = map_multi_val(ctx, 2, 2, 3, "B", "b", false, 1);
            let right = map_multi_val(ctx, 2, 2, 2, "D", "d", true, 10);
            left.range_splice(1, right)
        }
        "range_splice_set" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 1, 3, "B", "b", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 1, 2, "D", "d", false), 10);
            left.range_splice(1, right)
        }
        "range_splice_map" => {
            let left = map_multi_val(ctx, 1, 2, 3, "B", "b", false, 1);
            let right = map_multi_val(ctx, 1, 2, 2, "D", "d", false, 10);
            left.range_splice(1, right)
        }
        "splice_start" | "splice_end" => {
            let left = map_multi_val(ctx, 1, 2, 3, "B", "b", false, 1);
            let right = map_multi_val(ctx, 1, 1, 2, "D", "d", false, 10);
            if operation == "splice_start" {
                left.splice(0, 0, right)
            } else {
                left.splice(2, 3, right)
            }
        }
        "splice_zero" => {
            let left = map_multi_val(ctx, 1, 2, 3, "B", "b", false, 1);
            let right = map_multi_val(ctx, 1, 0, 0, "D", "d", false, 10);
            left.splice(1, 1, right)
        }
        "splice_align" => {
            let left = map_multi_val(ctx, 2, 2, 3, "B", "b", false, 1);
            let right = map_multi_val(ctx, 2, 1, 2, "D", "d", true, 10);
            left.splice(1, 2, right)
        }
        "splice_set" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 1, 3, "B", "b", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 1, 2, "D", "d", false), 10);
            left.splice(0, 1, right)
        }
        "splice" => {
            let left = map_multi_val(ctx, 1, 2, 3, "B", "b", false, 1);
            let right = map_multi_val(ctx, 1, 1, 2, "D", "d", false, 10);
            left.splice(1, 2, right)
        }
        "align_add" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 2, 2, "R", "r", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 2, 2, "R", "r", true), 10);
            left.add(right)
        }
        "align_range_product" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 2, 2, "B", "b", false), 1);
            let right = multi_val_sequence(named_multi_val_set(ctx, 2, 2, "D", "d", true), 10);
            left.range_product(right)
        }
        "mod" => {
            multi_val_sequence(named_multi_val_set(ctx, 0, 3, "V", "v", false), -5).mod_floor(2)
        }
        "mod_multi" => {
            let left = multi_val_sequence(named_multi_val_set(ctx, 0, 3, "V", "v", false), -5);
            let right = multi_val_sequence(named_multi_val_set(ctx, 0, 3, "V", "v", false), 2);
            left.mod_floor_multi(right)
        }
        "neg" | "add_constant" | "scale" | "scale_down" | "add" | "sub" | "min" | "max"
        | "scale_multi" | "scale_down_multi" => {
            let left = fraction_multi_val(ctx, false);
            match operation {
                "neg" => left.neg(),
                "add_constant" => left.add_constant(ctx.val_fraction(2, 3)),
                "scale" => left.scale(ctx.val_fraction(-2, 3)),
                "scale_down" => left.scale_down(ctx.val_fraction(-2, 3)),
                "add" => left.add(fraction_multi_val(ctx, true)),
                "sub" => left.sub(fraction_multi_val(ctx, true)),
                "min" => left.min(fraction_multi_val(ctx, true)),
                "max" => left.max(fraction_multi_val(ctx, true)),
                "scale_multi" => left.scale_multi(fraction_multi_val(ctx, true)),
                "scale_down_multi" => left.scale_down_multi(fraction_multi_val(ctx, true)),
                _ => unreachable!(),
            }
        }
        _ => panic!("unknown MultiVal operation {operation}"),
    }
}

#[test]
fn same_source_multi_val_operations_match_c() {
    const OPERATIONS: &[&str] = &[
        "base",
        "zero",
        "from_range",
        "set_at",
        "metadata",
        "metadata_ids",
        "reset_metadata_ids",
        "insert_domain_zero",
        "insert_domain_zero_map",
        "insert_domain_zero_unnamed_set",
        "insert_domain_zero_named_map_invalid_pos",
        "insert_params",
        "add_params",
        "insert_domain",
        "add_domain",
        "drop_params",
        "drop_domain",
        "drop_range",
        "project_domain_params",
        "range_product_set",
        "flat_range_product_set",
        "product_set",
        "factor_range",
        "range_product_zero_left",
        "range_product_zero_right",
        "flatten_range_zero_right",
        "factor_range_zero_right",
        "product_zero_right",
        "range_product_anonymous_metadata",
        "flatten_range_anonymous_metadata",
        "factor_range_anonymous_metadata",
        "range_product_nested_inputs",
        "flatten_range_nested_inputs",
        "factor_range_nested_inputs",
        "range_product_map",
        "flat_range_product_map",
        "product_map",
        "range_factor_domain_map",
        "range_factor_range_map",
        "range_splice_set_start",
        "range_splice_set_end",
        "range_splice_set_zero",
        "range_splice_anonymous_metadata",
        "range_splice_nested_inputs",
        "range_splice_map_end",
        "range_splice_align",
        "range_splice_set",
        "range_splice_map",
        "splice_start",
        "splice_end",
        "splice_zero",
        "splice_align",
        "splice_set",
        "splice",
        "align_add",
        "align_range_product",
        "neg",
        "add_constant",
        "scale",
        "scale_down",
        "mod",
        "add",
        "sub",
        "min",
        "max",
        "scale_multi",
        "scale_down_multi",
        "mod_multi",
    ];

    for operation in OPERATIONS {
        let c = run_oracle(&["MVALOP".into(), (*operation).into()]);
        Context::with(|ctx| {
            let rust = render_multi_val(&rust_multi_val_operation(&ctx, operation));
            assert_eq!(rust, c, "MultiVal operation {operation}");
        });
    }
}

#[test]
fn multi_val_equal_anonymous_parameters_do_not_require_alignment() {
    Context::with(|ctx| {
        let left = MultiVal::new(ctx.set_space(2, 2), vec![ctx.val(1), ctx.val(2)]);
        let right = MultiVal::new(ctx.set_space(2, 2), vec![ctx.val(10), ctx.val(20)]);
        let sum = left.add(right);
        assert_eq!(sum.space().n_param(), 2);
        assert_eq!(
            sum.iter()
                .map(|value| value.to_i64().expect("integer"))
                .collect::<Vec<_>>(),
            [11, 22]
        );
    });
}

fn multi_id_sequence(space: SetSpace, prefix: &str) -> MultiId {
    let count = space.as_space().dim(SpaceDim::Set).expect("set dimension");
    let ctx = space.as_space().ctx().clone();
    MultiId::new(
        space,
        (0..count)
            .map(|position| ctx.id(format!("{prefix}{position}")))
            .collect(),
    )
}

fn map_multi_id(
    ctx: &Context,
    parameters: usize,
    outputs: usize,
    range_tuple: &str,
    range_prefix: &str,
    reverse_parameters: bool,
    id_prefix: &str,
) -> MultiId {
    multi_id_sequence(
        named_multi_val_set(
            ctx,
            parameters,
            outputs,
            range_tuple,
            range_prefix,
            reverse_parameters,
        ),
        id_prefix,
    )
    .from_range()
}

fn render_multi_id(multi: &MultiId) -> String {
    let ids = multi
        .iter()
        .map(|id| id.name().expect("named test ID").to_owned())
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "MID|{}|{}|{ids}|W{}",
        render_space_tree(multi.space()),
        multi.len(),
        usize::from(multi.range_is_wrapping())
    )
}

fn rust_multi_val_query(ctx: &Context, query: &str) -> String {
    match query {
        "access" => {
            let multi = map_multi_val(ctx, 1, 2, 3, "R", "r", false, 1);
            let values = multi
                .iter()
                .map(|value| value.to_i64().expect("integer").to_string())
                .collect::<Vec<_>>();
            for (position, value) in values.iter().enumerate() {
                assert_eq!(
                    multi.at(position).to_i64().expect("integer").to_string(),
                    *value
                );
            }
            let dim_id = multi.dim_id(SpaceDim::Out, 1).expect("output dimension ID");
            let domain = multi.domain_space();
            format!(
                "MVALQ|ACCESS|C{}|S{}|E{}|D{},{},{},{}|V{}|F{},{}|T{},{},{}|H{},{}|SPACE{}|DOMAIN{}",
                usize::from(multi.ctx().val(1).to_i64() == Some(1)),
                multi.len(),
                usize::from(multi.is_empty()),
                multi.dim(SpaceDim::Param),
                multi.dim(SpaceDim::In),
                multi.dim(SpaceDim::Out),
                multi.total_dim(),
                values.join(","),
                multi
                    .find_dim_by_id(SpaceDim::Out, dim_id)
                    .expect("dimension by ID"),
                multi
                    .find_dim_by_name(SpaceDim::Out, "r1")
                    .expect("dimension by name"),
                multi
                    .tuple_id(SpaceTuple::In)
                    .and_then(Id::name)
                    .unwrap_or("-"),
                multi.tuple_name(SpaceTuple::In).unwrap_or("-"),
                multi.range_tuple_id().and_then(Id::name).unwrap_or("-"),
                usize::from(multi.has_tuple_id(SpaceTuple::In)),
                usize::from(multi.has_range_tuple_id()),
                render_space_tree(multi.space()),
                render_space_tree(&domain),
            )
        }
        "predicates" => {
            let zero = MultiVal::zero(named_multi_val_set(ctx, 0, 2, "R", "r", false));
            let nonzero = multi_val_sequence(named_multi_val_set(ctx, 0, 2, "R", "r", false), 1);
            let equal = multi_val_sequence(named_multi_val_set(ctx, 0, 2, "R", "r", false), 1);
            let nan = MultiVal::new(
                named_multi_val_set(ctx, 0, 1, "N", "n", false),
                vec![ctx.val_nan()],
            );
            let empty = MultiVal::zero(named_multi_val_set(ctx, 0, 0, "E", "e", false));
            format!(
                "MVALQ|PRED|Z{},{}|N{},{}|EQ{},{},{}|I{}|E{}",
                usize::from(zero.is_zero()),
                usize::from(nonzero.is_zero()),
                usize::from(nonzero.involves_nan()),
                usize::from(nan.involves_nan()),
                usize::from(nonzero.plain_is_equal(&equal)),
                usize::from(nonzero.is_equal(&equal)),
                usize::from(nan.plain_is_equal(&nan)),
                usize::from(nonzero.involves_dims(SpaceDim::Out, 0..2)),
                usize::from(empty.is_empty()),
            )
        }
        _ => panic!("unknown MultiVal query {query}"),
    }
}

fn rust_multi_id_query(ctx: &Context, query: &str) -> String {
    assert_eq!(query, "access", "unknown MultiId query");
    let multi = map_multi_id(ctx, 1, 3, "R", "r", false, "x");
    let copy = multi.clone();
    let equal = map_multi_id(ctx, 1, 3, "R", "r", false, "x");
    let identity_space = named_multi_val_set(ctx, 0, 1, "A", "a", false);
    let first = MultiId::new(identity_space.clone(), vec![ctx.anonymous_id()]);
    let second = MultiId::new(identity_space, vec![ctx.anonymous_id()]);
    let empty = multi_id_sequence(named_multi_val_set(ctx, 0, 0, "E", "e", false), "z");
    let ids = multi
        .iter()
        .map(|id| id.name().expect("named ID").to_owned())
        .collect::<Vec<_>>();
    for (position, name) in ids.iter().enumerate() {
        assert_eq!(multi.at(position).name(), Some(name.as_str()));
    }
    let domain = multi.domain_space();
    format!(
        "MIDQ|ACCESS|C{}|S{}|E{}|V{}|EQ{},{},{}|SPACE{}|DOMAIN{}|EMPTY{}",
        usize::from(multi.ctx().id("context-probe").name() == Some("context-probe")),
        multi.len(),
        usize::from(multi.is_empty()),
        ids.join(","),
        usize::from(multi.plain_is_equal(&copy)),
        usize::from(multi.plain_is_equal(&equal)),
        usize::from(first.plain_is_equal(&second)),
        render_space_tree(multi.space()),
        render_space_tree(&domain),
        usize::from(empty.is_empty()),
    )
}

#[test]
fn same_source_multi_queries_match_c() {
    for query in ["access", "predicates"] {
        let c = run_oracle(&["MVALQUERY".into(), query.into()]);
        Context::with(|ctx| {
            assert_eq!(rust_multi_val_query(&ctx, query), c, "MultiVal {query}");
        });
    }
    let c = run_oracle(&["MIDQUERY".into(), "access".into()]);
    Context::with(|ctx| {
        assert_eq!(rust_multi_id_query(&ctx, "access"), c, "MultiId access");
    });
}

#[test]
#[allow(clippy::too_many_lines)]
fn generated_multi_operation_cases_match_c() {
    const PRODUCTS: &[(&str, usize, usize)] = &[
        ("range_product", 0, 0),
        ("range_product", 0, 3),
        ("range_product", 2, 0),
        ("range_product", 1, 4),
        ("flatten_range", 2, 3),
        ("flatten_range", 4, 1),
        ("factor_range", 0, 3),
        ("factor_range", 3, 0),
        ("factor_range", 2, 4),
    ];
    const RANGE_SPLICES: &[(usize, usize, usize)] = &[
        (0, 0, 0),
        (0, 3, 0),
        (3, 0, 0),
        (3, 0, 3),
        (4, 2, 0),
        (4, 2, 2),
        (4, 2, 4),
    ];
    const SPLICES: &[(usize, usize, usize, usize, usize, usize)] = &[
        (0, 0, 0, 0, 0, 0),
        (2, 3, 1, 2, 0, 0),
        (2, 3, 1, 2, 2, 3),
        (3, 1, 2, 4, 1, 1),
    ];
    const SURGERY: &[(&str, usize, usize, usize, usize, usize)] = &[
        ("insert_param", 0, 0, 0, 0, 0),
        ("insert_param", 2, 2, 3, 0, 2),
        ("insert_param", 2, 2, 3, 2, 1),
        ("insert_domain", 2, 0, 3, 0, 2),
        ("insert_domain", 2, 3, 3, 0, 1),
        ("insert_domain", 2, 3, 3, 3, 2),
        ("drop_param", 3, 2, 3, 0, 0),
        ("drop_param", 3, 2, 3, 1, 2),
        ("drop_domain", 2, 4, 3, 0, 1),
        ("drop_domain", 2, 4, 3, 2, 2),
        ("drop_range", 2, 3, 4, 0, 1),
        ("drop_range", 2, 3, 4, 1, 2),
        ("drop_range", 2, 3, 4, 4, 0),
    ];
    const ARITHMETIC: &[(&str, usize, i64, i64)] = &[
        ("add", 0, -3, 4),
        ("add", 4, -3, 4),
        ("sub", 1, 5, -2),
        ("min", 4, -3, 1),
        ("max", 5, -2, -4),
        ("neg", 3, -4, 9),
        ("scale", 4, -2, -3),
        ("mod", 5, -4, 3),
    ];
    const ID_PRODUCTS: &[(&str, usize, usize)] = &[
        ("range_product", 0, 0),
        ("range_product", 0, 3),
        ("range_product", 2, 0),
        ("range_product", 2, 4),
        ("flatten_range", 3, 2),
        ("factor_range", 0, 3),
        ("factor_range", 3, 0),
        ("factor_range", 2, 4),
    ];

    for &(operation, left_len, right_len) in PRODUCTS {
        let args = [
            "MVALGEN".to_owned(),
            operation.to_owned(),
            left_len.to_string(),
            right_len.to_string(),
        ];
        let c = run_oracle(&args);
        Context::with(|ctx| {
            let left =
                multi_val_sequence(named_multi_val_set(&ctx, 0, left_len, "B", "b", false), 1);
            let right =
                multi_val_sequence(named_multi_val_set(&ctx, 0, right_len, "D", "d", false), 10);
            let product = left.range_product(right);
            let rust = match operation {
                "range_product" => product,
                "flatten_range" => product.flatten_range(),
                "factor_range" => product.factor_range(),
                _ => unreachable!(),
            };
            assert_eq!(
                render_multi_val(&rust),
                c,
                "{operation} left={left_len} right={right_len}"
            );
        });
    }
    for &(left_len, right_len, position) in RANGE_SPLICES {
        let args = [
            "MVALGEN".to_owned(),
            "range_splice".to_owned(),
            left_len.to_string(),
            right_len.to_string(),
            position.to_string(),
        ];
        let c = run_oracle(&args);
        Context::with(|ctx| {
            let left =
                multi_val_sequence(named_multi_val_set(&ctx, 0, left_len, "B", "b", false), 1);
            let right =
                multi_val_sequence(named_multi_val_set(&ctx, 0, right_len, "D", "d", false), 10);
            assert_eq!(
                render_multi_val(&left.range_splice(position, right)),
                c,
                "range_splice left={left_len} right={right_len} at={position}"
            );
        });
    }
    for &(left_in, left_out, right_in, right_out, in_pos, out_pos) in SPLICES {
        let args = [
            "MVALGEN".to_owned(),
            "splice".to_owned(),
            left_in.to_string(),
            left_out.to_string(),
            right_in.to_string(),
            right_out.to_string(),
            in_pos.to_string(),
            out_pos.to_string(),
        ];
        let c = run_oracle(&args);
        Context::with(|ctx| {
            let left = map_multi_val(&ctx, 0, left_in, left_out, "B", "b", false, 1);
            let right = map_multi_val(&ctx, 0, right_in, right_out, "D", "d", false, 10);
            assert_eq!(
                render_multi_val(&left.splice(in_pos, out_pos, right)),
                c,
                "splice ({left_in},{left_out}) + ({right_in},{right_out}) at ({in_pos},{out_pos})"
            );
        });
    }
    for &(operation, parameters, inputs, outputs, position, count) in SURGERY {
        let args = [
            "MVALGEN".to_owned(),
            "surgery".to_owned(),
            operation.to_owned(),
            parameters.to_string(),
            inputs.to_string(),
            outputs.to_string(),
            position.to_string(),
            count.to_string(),
        ];
        let c = run_oracle(&args);
        Context::with(|ctx| {
            let multi = map_multi_val(&ctx, parameters, inputs, outputs, "R", "r", false, 1);
            let rust = match operation {
                "insert_param" => multi.insert_params(position, count),
                "insert_domain" => multi.insert_domain_dims(position, count),
                "drop_param" => multi.project_out_params(position..position + count),
                "drop_domain" => multi.project_out_domain(position..position + count),
                "drop_range" => multi.project_out_range(position..position + count),
                _ => unreachable!(),
            };
            assert_eq!(
                render_multi_val(&rust),
                c,
                "{operation} p={parameters} in={inputs} out={outputs} at={position} count={count}"
            );
        });
    }
    for &(operation, len, left_first, right_first) in ARITHMETIC {
        let args = [
            "MVALGEN".to_owned(),
            "arithmetic".to_owned(),
            operation.to_owned(),
            len.to_string(),
            left_first.to_string(),
            right_first.to_string(),
        ];
        let c = run_oracle(&args);
        Context::with(|ctx| {
            let left = multi_val_sequence(
                named_multi_val_set(&ctx, 0, len, "V", "v", false),
                left_first,
            );
            let right = multi_val_sequence(
                named_multi_val_set(&ctx, 0, len, "V", "v", false),
                right_first,
            );
            let rust = match operation {
                "add" => left + right,
                "sub" => left - right,
                "min" => left.min(right),
                "max" => left.max(right),
                "neg" => -left,
                "scale" => left.scale(right_first),
                "mod" => left.mod_floor(right_first),
                _ => unreachable!(),
            };
            assert_eq!(
                render_multi_val(&rust),
                c,
                "{operation} len={len} left={left_first} right={right_first}"
            );
        });
    }
    for &(operation, left_len, right_len) in ID_PRODUCTS {
        let args = [
            "MIDGEN".to_owned(),
            operation.to_owned(),
            left_len.to_string(),
            right_len.to_string(),
        ];
        let c = run_oracle(&args);
        Context::with(|ctx| {
            let left =
                multi_id_sequence(named_multi_val_set(&ctx, 0, left_len, "B", "b", false), "x");
            let right = multi_id_sequence(
                named_multi_val_set(&ctx, 0, right_len, "D", "d", false),
                "y",
            );
            let product = left.range_product(right);
            let rust = match operation {
                "range_product" => product,
                "flatten_range" => product.flatten_range(),
                "factor_range" => product.factor_range(),
                _ => unreachable!(),
            };
            assert_eq!(
                render_multi_id(&rust),
                c,
                "MultiId {operation} left={left_len} right={right_len}"
            );
        });
    }

    for &(left_len, right_len, position) in RANGE_SPLICES {
        let args = [
            "MIDGEN".to_owned(),
            "range_splice".to_owned(),
            left_len.to_string(),
            right_len.to_string(),
            position.to_string(),
        ];
        let c = run_oracle(&args);
        Context::with(|ctx| {
            let left =
                multi_id_sequence(named_multi_val_set(&ctx, 0, left_len, "B", "b", false), "x");
            let right = multi_id_sequence(
                named_multi_val_set(&ctx, 0, right_len, "D", "d", false),
                "y",
            );
            assert_eq!(
                render_multi_id(&left.range_splice(position, right)),
                c,
                "MultiId range_splice left={left_len} right={right_len} at={position}"
            );
        });
    }
}

#[allow(clippy::too_many_lines)]
fn rust_multi_id_operation(ctx: &Context, operation: &str) -> MultiId {
    match operation {
        "base" => multi_id_sequence(named_multi_val_set(ctx, 2, 3, "R", "r", false), "x"),
        "from_range" => map_multi_id(ctx, 1, 3, "R", "r", false, "x"),
        "set_at" => multi_id_sequence(named_multi_val_set(ctx, 1, 3, "R", "r", false), "x")
            .set_at(1, ctx.id("changed")),
        "align" => {
            let multi = multi_id_sequence(named_multi_val_set(ctx, 2, 2, "R", "r", false), "x");
            let model = named_multi_val_set(ctx, 2, 1, "M", "m", true);
            multi.align_params(model.as_space())
        }
        "range_product_zero_left" => {
            let left = multi_id_sequence(named_multi_val_set(ctx, 0, 0, "B", "b", false), "x");
            let right = multi_id_sequence(named_multi_val_set(ctx, 0, 2, "D", "d", false), "y");
            left.range_product(right)
        }
        "range_product_zero_right" | "flatten_range_zero_right" | "factor_range_zero_right" => {
            let left = multi_id_sequence(named_multi_val_set(ctx, 0, 2, "B", "b", false), "x");
            let right = multi_id_sequence(named_multi_val_set(ctx, 0, 0, "D", "d", false), "y");
            let product = left.range_product(right);
            match operation {
                "range_product_zero_right" => product,
                "flatten_range_zero_right" => product.flatten_range(),
                "factor_range_zero_right" => product.factor_range(),
                _ => unreachable!(),
            }
        }
        "range_product_anonymous_metadata"
        | "flatten_range_anonymous_metadata"
        | "factor_range_anonymous_metadata" => {
            let left = multi_id_sequence(anonymous_metadata_set(ctx, 2), "x");
            let right = multi_id_sequence(anonymous_metadata_set(ctx, 3), "y");
            let product = left.range_product(right);
            match operation {
                "range_product_anonymous_metadata" => product,
                "flatten_range_anonymous_metadata" => product.flatten_range(),
                "factor_range_anonymous_metadata" => product.factor_range(),
                _ => unreachable!(),
            }
        }
        "range_product_nested_inputs"
        | "flatten_range_nested_inputs"
        | "factor_range_nested_inputs" => {
            let left_space = named_map_space(ctx, 0, 1, 2).wrap();
            let right_space = named_map_space(ctx, 0, 2, 1).wrap();
            let product = multi_id_sequence(left_space, "x")
                .range_product(multi_id_sequence(right_space, "y"));
            match operation {
                "range_product_nested_inputs" => product,
                "flatten_range_nested_inputs" => product.flatten_range(),
                "factor_range_nested_inputs" => product.factor_range(),
                _ => unreachable!(),
            }
        }
        "range_product_set" | "flat_range_product_set" | "factor_range" => {
            let left = multi_id_sequence(named_multi_val_set(ctx, 1, 2, "B", "b", false), "x");
            let right = multi_id_sequence(named_multi_val_set(ctx, 1, 3, "D", "d", false), "y");
            let product = left.range_product(right);
            match operation {
                "range_product_set" => product,
                "flat_range_product_set" => product.flatten_range(),
                "factor_range" => product.factor_range(),
                _ => unreachable!(),
            }
        }
        "range_product_map"
        | "flat_range_product_map"
        | "range_factor_domain_map"
        | "range_factor_range_map" => {
            let left = map_multi_id(ctx, 1, 2, "B", "b", false, "x");
            let right = map_multi_id(ctx, 1, 3, "D", "d", false, "y");
            let product = left.range_product(right);
            match operation {
                "range_product_map" => product,
                "flat_range_product_map" => product.flatten_range(),
                "range_factor_domain_map" => product.range_factor_domain(),
                "range_factor_range_map" => product.range_factor_range(),
                _ => unreachable!(),
            }
        }
        "range_splice_set_start" | "range_splice_set_end" => {
            let left = multi_id_sequence(named_multi_val_set(ctx, 1, 3, "B", "b", false), "x");
            let right = multi_id_sequence(named_multi_val_set(ctx, 1, 2, "D", "d", false), "y");
            let position = if operation == "range_splice_set_start" {
                0
            } else {
                3
            };
            left.range_splice(position, right)
        }
        "range_splice_set_zero" => {
            let left = multi_id_sequence(named_multi_val_set(ctx, 0, 3, "B", "b", false), "x");
            let right = multi_id_sequence(named_multi_val_set(ctx, 0, 0, "D", "d", false), "y");
            left.range_splice(1, right)
        }
        "range_splice_anonymous_metadata" => {
            let left = multi_id_sequence(anonymous_metadata_set(ctx, 3), "x");
            let right = multi_id_sequence(anonymous_metadata_set(ctx, 2), "y");
            left.range_splice(1, right)
        }
        "range_splice_nested_inputs" => {
            let left_space = named_map_space(ctx, 0, 1, 2).wrap();
            let right_space = named_map_space(ctx, 0, 1, 1).wrap();
            multi_id_sequence(left_space, "x").range_splice(1, multi_id_sequence(right_space, "y"))
        }
        "range_splice_map_end" => {
            let left = map_multi_id(ctx, 1, 3, "B", "b", false, "x");
            let right = map_multi_id(ctx, 1, 2, "D", "d", false, "y");
            left.range_splice(3, right)
        }
        "range_splice_align" => {
            let left = map_multi_id(ctx, 2, 3, "B", "b", false, "x");
            let right = map_multi_id(ctx, 2, 2, "D", "d", true, "y");
            left.range_splice(1, right)
        }
        "range_splice_set" => {
            let left = multi_id_sequence(named_multi_val_set(ctx, 1, 3, "B", "b", false), "x");
            let right = multi_id_sequence(named_multi_val_set(ctx, 1, 2, "D", "d", false), "y");
            left.range_splice(1, right)
        }
        "range_splice_map" => {
            let left = map_multi_id(ctx, 1, 3, "B", "b", false, "x");
            let right = map_multi_id(ctx, 1, 2, "D", "d", false, "y");
            left.range_splice(1, right)
        }
        "align_range_product" => {
            let left = multi_id_sequence(named_multi_val_set(ctx, 2, 2, "B", "b", false), "x");
            let right = multi_id_sequence(named_multi_val_set(ctx, 2, 2, "D", "d", true), "y");
            left.range_product(right)
        }
        _ => panic!("unknown MultiId operation {operation}"),
    }
}

#[test]
fn same_source_multi_id_operations_match_c() {
    const OPERATIONS: &[&str] = &[
        "base",
        "from_range",
        "set_at",
        "align",
        "range_product_set",
        "flat_range_product_set",
        "factor_range",
        "range_product_zero_left",
        "range_product_zero_right",
        "flatten_range_zero_right",
        "factor_range_zero_right",
        "range_product_anonymous_metadata",
        "flatten_range_anonymous_metadata",
        "factor_range_anonymous_metadata",
        "range_product_nested_inputs",
        "flatten_range_nested_inputs",
        "factor_range_nested_inputs",
        "range_product_map",
        "flat_range_product_map",
        "range_factor_domain_map",
        "range_factor_range_map",
        "range_splice_set_start",
        "range_splice_set_end",
        "range_splice_set_zero",
        "range_splice_anonymous_metadata",
        "range_splice_nested_inputs",
        "range_splice_map_end",
        "range_splice_align",
        "range_splice_set",
        "range_splice_map",
        "align_range_product",
    ];

    for operation in OPERATIONS {
        let c = run_oracle(&["MIDOP".into(), (*operation).into()]);
        Context::with(|ctx| {
            let rust = render_multi_id(&rust_multi_id_operation(&ctx, operation));
            assert_eq!(rust, c, "MultiId operation {operation}");
        });
    }
}

#[test]
fn multi_id_equal_anonymous_parameters_do_not_require_alignment() {
    Context::with(|ctx| {
        let left = MultiId::new(ctx.set_space(2, 1), vec![ctx.id("left")]);
        let right = MultiId::new(ctx.set_space(2, 1), vec![ctx.id("right")]);
        let product = left.range_product(right);
        assert_eq!(product.space().n_param(), 2);
        assert_eq!(
            product
                .iter()
                .map(|id| id.name().expect("named ID").to_owned())
                .collect::<Vec<_>>(),
            ["left", "right"]
        );
    });
}

#[test]
fn multi_factor_operations_reject_the_same_invalid_shapes_as_c() {
    for (mode, operation) in [
        ("MVALOP", "factor_range_map"),
        ("MVALOP", "range_factor_domain_set"),
        ("MVALOP", "range_factor_range_set"),
        ("MIDOP", "factor_range_map"),
        ("MIDOP", "range_factor_domain_set"),
        ("MIDOP", "range_factor_range_set"),
    ] {
        let output = Command::new(oracle_binary())
            .args([mode, operation])
            .output()
            .expect("run structural C oracle");
        assert!(
            !output.status.success(),
            "C unexpectedly accepted {mode} {operation}"
        );
    }

    Context::with(|ctx| {
        let val_set_product = || {
            multi_val_sequence(named_multi_val_set(&ctx, 0, 1, "A", "a", false), 1).range_product(
                multi_val_sequence(named_multi_val_set(&ctx, 0, 1, "B", "b", false), 2),
            )
        };
        let val_map_product = || {
            map_multi_val(&ctx, 0, 1, 1, "A", "a", false, 1)
                .range_product(map_multi_val(&ctx, 0, 1, 1, "B", "b", false, 2))
        };
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                val_map_product().factor_range()
            }))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                val_set_product().range_factor_domain()
            }))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                val_set_product().range_factor_range()
            }))
            .is_err()
        );

        let id_set_product = || {
            multi_id_sequence(named_multi_val_set(&ctx, 0, 1, "A", "a", false), "x").range_product(
                multi_id_sequence(named_multi_val_set(&ctx, 0, 1, "B", "b", false), "y"),
            )
        };
        let id_map_product = || {
            map_multi_id(&ctx, 0, 1, "A", "a", false, "x")
                .range_product(map_multi_id(&ctx, 0, 1, "B", "b", false, "y"))
        };
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                id_map_product().factor_range()
            }))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                id_set_product().range_factor_domain()
            }))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                id_set_product().range_factor_range()
            }))
            .is_err()
        );
    });
}

#[test]
fn multi_alignment_rejects_mismatched_unnamed_parameters() {
    Context::with(|ctx| {
        let one_param = || MultiVal::new(ctx.set_space(1, 1), vec![ctx.val(1)]);
        let two_params = || MultiVal::new(ctx.set_space(2, 1), vec![ctx.val(2)]);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                one_param().add(two_params())
            }))
            .is_err()
        );

        let one_id_param = || MultiId::new(ctx.set_space(1, 1), vec![ctx.id("x")]);
        let two_id_params = || MultiId::new(ctx.set_space(2, 1), vec![ctx.id("y")]);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                one_id_param().range_product(two_id_params())
            }))
            .is_err()
        );
    });
}

#[test]
fn same_source_seq_and_strided_sub_transform_match_c() {
    let c = run_oracle(&["SEQCORE".into()]);
    assert_eq!(c, include_str!("fixtures/seq_core.txt").trim_end());
    let c = run_oracle(&["MATSUBTRANSFORM".into()]);
    assert_eq!(c, "MATSUBTRANSFORM|2|4|10,8,-1,14,20,18,-3,32");
}

#[test]
fn same_source_matrix_inverse_products_match_c() {
    fn compare(size: usize, columns: usize, left: &[i64], right: &[i64]) {
        assert_eq!(left.len(), size * size);
        assert_eq!(right.len(), size * columns);
        let mut arguments = vec!["MATINV".to_owned(), size.to_string(), columns.to_string()];
        arguments.extend(left.iter().map(ToString::to_string));
        arguments.extend(right.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);

        Context::with(|ctx| {
            let mut left_matrix = IntMat::zero(&ctx, size, size);
            for row in 0..size {
                for column in 0..size {
                    left_matrix = left_matrix.set_element(row, column, left[row * size + column]);
                }
            }
            let mut right_matrix = IntMat::zero(&ctx, size, columns);
            for row in 0..size {
                for column in 0..columns {
                    right_matrix =
                        right_matrix.set_element(row, column, right[row * columns + column]);
                }
            }
            let rust = match left_matrix.solve_matrix(right_matrix) {
                Ok(matrix) => {
                    let mut values = Vec::with_capacity(matrix.rows() * matrix.cols());
                    for row in 0..matrix.rows() {
                        for column in 0..matrix.cols() {
                            values.push(
                                matrix
                                    .element(row, column)
                                    .to_i64()
                                    .expect("small matrix value")
                                    .to_string(),
                            );
                        }
                    }
                    format!(
                        "MATINV|{}|{}|{}",
                        matrix.rows(),
                        matrix.cols(),
                        values.join(",")
                    )
                }
                Err(_) => "MATINV|invalid".to_owned(),
            };
            assert_eq!(rust, c, "size={size} columns={columns}");
        });
    }

    compare(0, 0, &[], &[]);
    compare(0, 3, &[], &[]);
    compare(1, 0, &[2], &[]);
    compare(1, 3, &[2], &[1, -2, 5]);
    compare(2, 2, &[2, 0, 0, 3], &[1, 0, 0, 1]);
    compare(2, 3, &[1, 2, 3, 4], &[2, -1, 3, 5, 0, -2]);
    compare(2, 1, &[-2, 3, 5, -7], &[4, -9]);
    compare(3, 2, &[2, 1, 0, -3, 4, 1, 5, -2, 3], &[1, 2, 3, 4, 5, 6]);
    compare(2, 2, &[1, 2, 2, 4], &[1, 0, 0, 1]);
    compare(
        4,
        1,
        &[12, -21, 18, 35, 9, 4, -7, 22, 25, -30, 28, 9, 0, 11, -6, 13],
        &[1, -2, 3, -4],
    );
}

#[test]
fn same_source_inverse_product_retains_c_scale_for_large_coefficients() {
    const SCALE: &str = "1606938044258990275541962092341162602522202993782792835301376";
    let c = run_oracle(&[
        "MATINV".into(),
        "2".into(),
        "1".into(),
        SCALE.into(),
        "0".into(),
        "0".into(),
        "3".into(),
        "-1".into(),
        "1".into(),
    ]);
    assert_eq!(c, format!("MATINV|2|1|-3,{SCALE}"));
    let c = run_oracle(&[
        "MATVECINV".into(),
        "2".into(),
        SCALE.into(),
        "0".into(),
        "0".into(),
        "3".into(),
        "-1".into(),
        "1".into(),
    ]);
    assert_eq!(c, format!("MATVECINV|2|-3,{SCALE}"));
    Context::with(|ctx| {
        let scale = ctx.val(200).pow2();
        let a = IntMat::zero(&ctx, 2, 2)
            .set_element(0, 0, scale.clone())
            .set_element(1, 1, 3);
        let right = ctx.int_mat(vec![vec![-1], vec![1]]);
        let x = a.clone().solve_matrix(right.clone()).unwrap();
        assert_eq!(x.element(0, 0), ctx.val(-3));
        assert_eq!(x.element(1, 0), scale);
        let dx = a.clone().product(x);
        assert_eq!(dx.element(0, 0), ctx.val(-3) * scale.clone());
        assert_eq!(dx.element(1, 0), ctx.val(3) * scale.clone());
        let x = a.solve_vector(ctx.int_vec([-1, 1])).unwrap();
        assert_eq!(x.element(0), ctx.val(-3));
        assert_eq!(x.element(1), scale);
    });
}

#[test]
fn same_source_matrix_decompositions_match_c() {
    fn compare(rows: usize, columns: usize, neg: bool, values: &[i64]) {
        assert_eq!(values.len(), rows * columns);
        let mut arguments = vec![
            "MATDECOMP".to_owned(),
            rows.to_string(),
            columns.to_string(),
            usize::from(neg).to_string(),
        ];
        arguments.extend(values.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);

        Context::with(|ctx| {
            let mut matrix = IntMat::zero(&ctx, rows, columns);
            for row in 0..rows {
                for column in 0..columns {
                    matrix = matrix.set_element(row, column, values[row * columns + column]);
                }
            }
            let rank = matrix.rank();
            let (hermite, unimodular, inverse) = matrix.clone().left_hermite(neg);
            let kernel = matrix.clone().right_kernel();
            assert!(
                matrix
                    .clone()
                    .product(unimodular.clone())
                    .is_equal(&hermite)
            );
            assert!(hermite.clone().product(inverse.clone()).is_equal(&matrix));
            let zero = matrix.clone().product(kernel.clone());
            assert!(
                (0..zero.rows())
                    .all(|row| (0..zero.cols()).all(|column| zero.element(row, column).is_zero()))
            );

            let render = |matrix: &IntMat| {
                let mut entries = Vec::with_capacity(matrix.rows() * matrix.cols());
                for row in 0..matrix.rows() {
                    for column in 0..matrix.cols() {
                        entries.push(
                            matrix
                                .element(row, column)
                                .to_i64()
                                .expect("small decomposition value")
                                .to_string(),
                        );
                    }
                }
                format!("{}|{}|{}", matrix.rows(), matrix.cols(), entries.join(","))
            };
            let rust = format!(
                "MATDECOMP|{rank}|H|{}|U|{}|Q|{}|K|{}",
                render(&hermite),
                render(&unimodular),
                render(&inverse),
                render(&kernel),
            );
            assert_eq!(rust, c, "rows={rows} columns={columns} neg={neg}");
        });
    }

    let cases: &[(usize, usize, &[i64])] = &[
        (0, 0, &[]),
        (0, 3, &[]),
        (3, 0, &[]),
        (1, 3, &[2, -3, 5]),
        (2, 5, &[0, 21, 0, -35, 14, 9, 12, -6, 10, 55]),
        (2, 2, &[1, 2, 3, 4]),
        (2, 3, &[1, 0, 2, 0, 1, 3]),
        (2, 3, &[1, 2, 3, 2, 4, 6]),
        (3, 2, &[1, 2, 3, 4, 5, 6]),
        (3, 3, &[-2, 3, 5, 4, -1, 7, 6, 0, -3]),
    ];
    for &(rows, columns, values) in cases {
        compare(rows, columns, false, values);
        compare(rows, columns, true, values);
    }
}

#[test]
fn same_source_matrix_right_inverses_match_c() {
    fn compare(rows: usize, columns: usize, values: &[i64]) {
        assert_eq!(values.len(), rows * columns);
        let mut arguments = vec!["MATRINV".to_owned(), rows.to_string(), columns.to_string()];
        arguments.extend(values.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);

        Context::with(|ctx| {
            let mut matrix = IntMat::zero(&ctx, rows, columns);
            for row in 0..rows {
                for column in 0..columns {
                    matrix = matrix.set_element(row, column, values[row * columns + column]);
                }
            }
            let rust = match matrix.right_inverse() {
                Ok(matrix) => {
                    let mut values = Vec::with_capacity(matrix.rows() * matrix.cols());
                    for row in 0..matrix.rows() {
                        for column in 0..matrix.cols() {
                            values.push(
                                matrix
                                    .element(row, column)
                                    .to_i64()
                                    .expect("small inverse value")
                                    .to_string(),
                            );
                        }
                    }
                    format!(
                        "MATRINV|{}|{}|{}",
                        matrix.rows(),
                        matrix.cols(),
                        values.join(",")
                    )
                }
                Err(_) => "MATRINV|invalid".to_owned(),
            };
            assert_eq!(rust, c, "rows={rows} columns={columns}");
        });
    }

    compare(1, 1, &[2]);
    compare(2, 2, &[1, 2, 3, 4]);
    compare(2, 2, &[-2, 3, 5, -7]);
    compare(2, 2, &[1, 2, 2, 4]);
    compare(1, 3, &[2, -3, 5]);
    compare(2, 3, &[1, 0, 2, 0, 1, 3]);
    compare(2, 3, &[2, 0, 4, 0, 3, 6]);
    compare(2, 3, &[-2, 3, 5, 4, -1, 7]);
    compare(2, 3, &[1, 2, 3, 2, 4, 6]);
    compare(2, 5, &[0, 21, 0, -35, 14, 9, 12, -6, 10, 55]);
}

#[test]
fn same_source_matrix_vector_inverse_products_match_c() {
    fn compare(size: usize, left: &[i64], right: &[i64]) {
        assert_eq!(left.len(), size * size);
        assert_eq!(right.len(), size);
        let mut arguments = vec!["MATVECINV".to_owned(), size.to_string()];
        arguments.extend(left.iter().map(ToString::to_string));
        arguments.extend(right.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);

        Context::with(|ctx| {
            let mut matrix = IntMat::zero(&ctx, size, size);
            for row in 0..size {
                for column in 0..size {
                    matrix = matrix.set_element(row, column, left[row * size + column]);
                }
            }
            let vector = ctx.int_vec(right.iter().copied());
            let rust = match matrix.solve_vector(vector) {
                Ok(vector) => {
                    let values = (0..vector.len())
                        .map(|position| {
                            vector
                                .element(position)
                                .to_i64()
                                .expect("small vector value")
                                .to_string()
                        })
                        .collect::<Vec<_>>();
                    format!("MATVECINV|{}|{}", vector.len(), values.join(","))
                }
                Err(_) => "MATVECINV|invalid".to_owned(),
            };
            assert_eq!(rust, c, "size={size}");
        });
    }

    compare(0, &[], &[]);
    compare(1, &[2], &[5]);
    compare(2, &[1, 2, 3, 4], &[5, -2]);
    compare(2, &[-2, 3, 5, -7], &[4, -9]);
    compare(3, &[2, 1, 0, -3, 4, 1, 5, -2, 3], &[1, 2, 3]);
    compare(2, &[1, 2, 2, 4], &[1, 0]);
}

#[test]
fn matrix_solve_rejects_rectangular_left_operands() {
    Context::with(|ctx| {
        let left = ctx.int_mat(vec![vec![1, 0, 2], vec![0, 1, 3]]);
        let right = ctx.int_mat(vec![vec![1], vec![2]]);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                left.solve_matrix(right)
            }))
            .is_err()
        );
    });
}

#[test]
fn same_source_nan_affine_domain_validation_matches_c() {
    let c = run_oracle(&["AFFNAN".to_owned()]);
    Context::with(|ctx| {
        let local = LocalSpace::from(ctx.set_space(0, 1));
        let known = local.clone().add_division(2_i64, ctx.int_vec([0, 1]));
        let unknown = local.clone().add_unknown();
        // Same order as run_aff_nan_on_domain in c_structural_oracle.c.
        let spaces = [
            local,
            known.clone(),
            unknown.clone(),
            known.add_division(3_i64, ctx.int_vec([0, 0, 1])),
            unknown.add_division(3_i64, ctx.int_vec([0, 0, 1])),
            LocalSpace::from(ctx.params_space(1)),
            LocalSpace::from(ctx.map_space(0, 1, 1)),
        ];
        let mut rust = String::from("AFFNAN");
        for domain in spaces {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                Aff::nan_on_domain(domain.clone())
            }));
            match result {
                Ok(aff) => {
                    assert!(aff.is_nan());
                    assert!(aff.local_space().is_equal(&domain));
                    rust.push_str("|1");
                }
                Err(_) => rust.push_str("|0"),
            }
        }
        assert_eq!(rust, c);
    });
}

#[test]
fn same_source_local_space_equality_matches_c() {
    let c = run_oracle(&["LSEQUAL".to_owned()]);
    Context::with(|ctx| {
        let local = LocalSpace::from(ctx.set_space(0, 1));
        let known = || local.clone().add_division(2_i64, ctx.int_vec([0, 1]));
        let unknown_chain = || {
            local
                .clone()
                .add_unknown()
                .add_division(3_i64, ctx.int_vec([0, 0, 1]))
        };
        // Same order as run_local_space_equal in c_structural_oracle.c.
        let spaces = [
            local.clone(),
            known(),
            known(),
            local.clone().add_division(3_i64, ctx.int_vec([1, 1])),
            local.clone().add_unknown(),
            local.clone().add_unknown(),
            unknown_chain(),
            unknown_chain(),
            known().add_division(3_i64, ctx.int_vec([0, 0, 1])),
            LocalSpace::from(ctx.set_space(0, 2)),
        ];
        let mut rust = String::from("LSEQUAL");
        for left in &spaces {
            rust.push('|');
            for right in &spaces {
                rust.push(if left.is_equal(right) { '1' } else { '0' });
            }
        }
        assert_eq!(rust, c);
    });
}

#[test]
#[allow(clippy::too_many_lines)]
fn same_source_local_space_intersection_matches_c_division_merge() {
    fn compare(
        parameters: usize,
        set_dimensions: usize,
        left_rows: &[Vec<i64>],
        right_rows: &[Vec<i64>],
    ) {
        let base = 2 + parameters + set_dimensions;
        let mut arguments = vec![
            "LSINTERSECT".to_owned(),
            parameters.to_string(),
            set_dimensions.to_string(),
            left_rows.len().to_string(),
            right_rows.len().to_string(),
        ];
        for (position, row) in left_rows.iter().enumerate() {
            assert_eq!(row.len(), base + position);
            arguments.extend(row.iter().map(ToString::to_string));
        }
        for (position, row) in right_rows.iter().enumerate() {
            assert_eq!(row.len(), base + position);
            arguments.extend(row.iter().map(ToString::to_string));
        }
        let c = run_oracle(&arguments);

        Context::with(|ctx| {
            fn build(
                ctx: &Context,
                parameters: usize,
                set_dimensions: usize,
                rows: &[Vec<i64>],
            ) -> LocalSpace {
                let mut local = LocalSpace::from(ctx.set_space(parameters, set_dimensions));
                for row in rows {
                    if row[0] == 0 {
                        assert!(row.iter().all(|value| *value == 0));
                        local = local.add_unknown();
                    } else {
                        local = local.add_division(row[0], ctx.int_vec(row[1..].iter().copied()));
                    }
                }
                local
            }

            let left = build(&ctx, parameters, set_dimensions, left_rows);
            let right = build(&ctx, parameters, set_dimensions, right_rows);
            let result = left.intersect(right);
            let (rows, columns, values) = local_div_matrix_i64(&result);
            let mut rust = format!("DIVS|{rows}|{columns}");
            for row in values {
                rust.push(';');
                rust.push_str(
                    &row.iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(","),
                );
            }
            assert_eq!(
                rust, c,
                "parameters={parameters} set_dimensions={set_dimensions} left={left_rows:?} right={right_rows:?}"
            );
        });
    }

    compare(0, 1, &[], &[]);
    compare(0, 1, &[vec![2, 0, 1]], &[]);
    compare(0, 1, &[vec![2, 0, 1]], &[vec![2, 0, 1]]);
    compare(0, 1, &[vec![2, 0, 1]], &[vec![3, 1, 1]]);
    compare(0, 1, &[vec![0, 0, 0]], &[vec![2, 0, 1]]);
    compare(0, 1, &[vec![0, 0, 0]], &[vec![0, 0, 0]]);
    compare(
        0,
        1,
        &[vec![2, 0, 1], vec![0, 0, 0, 0], vec![3, 0, 0, 0, 1]],
        &[vec![2, 0, 1], vec![0, 0, 0, 0], vec![3, 0, 0, 0, 1]],
    );
    compare(
        0,
        1,
        &[vec![0, 0, 0], vec![3, 0, 0, 1]],
        &[vec![2, 0, 1], vec![3, 0, 0, 1]],
    );
    compare(
        0,
        1,
        &[vec![2, 0, 1], vec![5, 0, 0, 1]],
        &[vec![2, 0, 1], vec![7, 1, 0, 1]],
    );
    compare(
        1,
        2,
        &[vec![0, 0, 0, 0, 0], vec![3, 1, 0, 1, -1, 1]],
        &[vec![2, 0, 1, 0, 1], vec![0, 0, 0, 0, 0, 0]],
    );
    compare(
        0,
        1,
        &[vec![2, 0, 1], vec![3, 0, 0, 1], vec![5, 1, 0, -1, 2]],
        &[vec![3, 1, 1], vec![2, 0, 1, 0], vec![5, 1, 0, 0, 2]],
    );
    let mut state = 0x9E37_79B9_u64;
    let mut next = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        state
    };
    for _ in 0..128 {
        let parameters = (next() % 3) as usize;
        let set_dimensions = (next() % 4) as usize;
        let left_count = (next() % 5) as usize;
        let right_count = (next() % 5) as usize;
        let mut rows = |count: usize| {
            (0..count)
                .map(|position| {
                    let width = 2 + parameters + set_dimensions + position;
                    if next() % 7 == 0 {
                        vec![0; width]
                    } else {
                        let mut row = Vec::with_capacity(width);
                        row.push(1);
                        row.extend((1..width).map(|_| i64::try_from(next() % 7).unwrap() - 3));
                        row
                    }
                })
                .collect::<Vec<_>>()
        };
        let left = rows(left_count);
        let right = rows(right_count);
        compare(parameters, set_dimensions, &left, &right);
    }
}

#[test]
fn same_source_local_space_merge_expansion_maps_match_c() {
    // Same fixtures as local_space::tests::merge_divisions_returns_expansion_maps.
    // The Rust merge is crate-private; assert the expansion maps independently.
    for (left, right, expected) in [
        (
            vec![vec![2, 0, 1], vec![0, 0, 0, 0], vec![3, 0, 0, 0, 1]],
            vec![vec![2, 0, 1], vec![0, 0, 0, 0], vec![3, 0, 0, 0, 1]],
            "LSMERGE|0,1,2|0,3,4",
        ),
        (
            vec![vec![0, 0, 0], vec![3, 0, 0, 1]],
            vec![vec![2, 0, 1], vec![3, 0, 0, 1]],
            "LSMERGE|0,2|1,3",
        ),
    ] {
        let mut args = vec![
            "LSMERGE".to_owned(),
            "0".to_owned(),
            "1".to_owned(),
            left.len().to_string(),
            right.len().to_string(),
        ];
        args.extend(left.iter().chain(&right).flatten().map(ToString::to_string));
        assert_eq!(run_oracle(&args), expected);
    }
}

#[test]
fn same_source_local_space_flatten_operations_match_c() {
    fn rename_set(space: SetSpace, name: &str) -> SetSpace {
        SetSpace::try_from_space(space.into_space().set_tuple_name(SpaceTuple::Set, name))
            .expect("renamed set space")
    }

    fn named_map(ctx: &Context, parameters: usize, input: usize, output: usize) -> MapSpace {
        named_map_space(ctx, parameters, input, output)
    }

    fn fixture(ctx: &Context, operation: &str) -> Space {
        match operation {
            "set_range" => rename_set(named_map(ctx, 1, 1, 2).wrap(), "Wrapped").into_space(),
            "set_range_zero" => rename_set(named_map(ctx, 0, 0, 0).wrap(), "ZeroWrap").into_space(),
            "map_domain" => {
                let inner = named_map(ctx, 1, 1, 2);
                let range = rename_set(inner.clone().range(), "OuterRange");
                let domain = rename_set(inner.wrap(), "OuterDomain");
                MapSpace::from_domain_and_range(domain, range).into_space()
            }
            "map_range" => {
                let inner = named_map(ctx, 1, 2, 1);
                let domain = rename_set(inner.clone().domain(), "OuterDomain");
                let range = rename_set(inner.wrap(), "OuterRange");
                MapSpace::from_domain_and_range(domain, range).into_space()
            }
            "map_domain_both" | "map_range_both" => {
                let inner = named_map(ctx, 2, 1, 1);
                let domain = rename_set(inner.clone().wrap(), "DomainWrap");
                let range = rename_set(inner.wrap(), "RangeWrap");
                MapSpace::from_domain_and_range(domain, range).into_space()
            }
            "project_params" => named_map_space(ctx, 2, 1, 2).into_space(),
            _ => unreachable!("known local-space flatten operation"),
        }
    }

    for operation in [
        "set_range",
        "set_range_zero",
        "map_domain",
        "map_range",
        "map_domain_both",
        "map_range_both",
        "project_params",
    ] {
        let c = run_oracle(&["LSFLAT".to_owned(), operation.to_owned()]);
        Context::with(|ctx| {
            let space = fixture(&ctx, operation);
            let coordinate_count = if space.is_set() {
                space.dim(SpaceDim::Set).expect("set dimensions")
            } else {
                space.dim(SpaceDim::In).expect("input dimensions")
                    + space.dim(SpaceDim::Out).expect("output dimensions")
            };
            let coefficient_count = 1 + space.n_param() + coordinate_count;
            let coefficients =
                (0..coefficient_count).map(|position| 2_i64 * i64::try_from(position).unwrap() + 3);
            let local = LocalSpace::from(space).add_division(2_i64, ctx.int_vec(coefficients));
            let transformed = if operation == "project_params" {
                local.project_out_all_params()
            } else if operation.contains("domain") {
                local.flatten_domain()
            } else {
                local.flatten_range()
            };
            let (rows, columns, values) = local_div_matrix_i64(&transformed);
            let mut rust = format!(
                "LSFLAT|{}\nDIVS|{rows}|{columns}",
                render_space_tree(transformed.space())
            );
            for row in values {
                rust.push(';');
                rust.push_str(
                    &row.iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(","),
                );
            }
            assert_eq!(rust, c, "operation={operation}");
        });
    }
}

#[test]
fn same_source_local_space_parameter_alignment_matches_c() {
    let c = run_oracle(&["LSALIGN".to_owned()]);
    Context::with(|ctx| {
        let source = named_set_space(&ctx, 2, 1, "S", "s", 0);
        let model = ctx
            .params_space(3)
            .set_dim_name(SpaceDim::Param, 0, "p1")
            .set_dim_name(SpaceDim::Param, 1, "p0")
            .set_dim_name(SpaceDim::Param, 2, "p2");
        let aligned = LocalSpace::from(source.into_space())
            .add_division(1_i64, ctx.int_vec([0, 2, 3, 4]))
            .align_params(&model);
        let (rows, columns, values) = local_div_matrix_i64(&aligned);
        let mut rust = format!(
            "LSALIGN|{}\nDIVS|{rows}|{columns}",
            render_space_tree(aligned.space())
        );
        for row in values {
            rust.push(';');
            rust.push_str(
                &row.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(","),
            );
        }
        assert_eq!(rust, c);
    });
}

#[test]
fn same_source_local_space_moves_match_c() {
    let cases = [
        (
            LocalSpaceDim::In,
            1_usize,
            LocalSpaceDim::Param,
            1_usize,
            1_usize,
        ),
        (LocalSpaceDim::Out, 2, LocalSpaceDim::Param, 0, 2),
        (LocalSpaceDim::Param, 1, LocalSpaceDim::In, 1, 1),
        (LocalSpaceDim::Out, 1, LocalSpaceDim::In, 1, 1),
        (LocalSpaceDim::Param, 2, LocalSpaceDim::Out, 0, 1),
        (LocalSpaceDim::In, 0, LocalSpaceDim::Out, 1, 2),
        (LocalSpaceDim::Out, 1, LocalSpaceDim::In, 2, 0),
        (LocalSpaceDim::Div, 99, LocalSpaceDim::Param, 99, 0),
    ];
    let code = |dimension| match dimension {
        LocalSpaceDim::Param => 0_usize,
        LocalSpaceDim::In => 1,
        LocalSpaceDim::Out => 2,
        LocalSpaceDim::Div => 3,
        LocalSpaceDim::Set => unreachable!("set dimension in map space"),
    };

    for (destination, destination_position, source, source_position, count) in cases {
        let c = run_oracle(&[
            "LSMOVE".to_owned(),
            code(destination).to_string(),
            destination_position.to_string(),
            code(source).to_string(),
            source_position.to_string(),
            count.to_string(),
        ]);
        Context::with(|ctx| {
            let local = LocalSpace::from(named_map_space(&ctx, 3, 3, 3))
                .add_division(
                    1_i64,
                    ctx.int_vec([100, 200, 201, 202, 300, 301, 302, 400, 401, 402]),
                )
                .move_dims(
                    destination,
                    destination_position,
                    source,
                    source_position,
                    count,
                );
            let (rows, columns, values) = local_div_matrix_i64(&local);
            let mut rust = format!(
                "LSMOVE|{}\nDIVS|{rows}|{columns}",
                render_space_tree(local.space())
            );
            for row in values {
                rust.push(';');
                rust.push_str(
                    &row.iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(","),
                );
            }
            assert_eq!(
                rust, c,
                "destination={destination:?}@{destination_position} source={source:?}@{source_position} count={count}"
            );
        });
    }
}

#[test]
fn same_source_extended_gcd_matches_c_coefficients() {
    for (left, right) in [
        (0_i64, 0_i64),
        (0, 7),
        (0, -7),
        (7, 0),
        (-7, 0),
        (15, 25),
        (-15, 25),
        (15, -25),
        (-15, -25),
        (37, 19),
        (144, 89),
    ] {
        let c = run_oracle(&[
            "VAL".to_owned(),
            "gcdext".to_owned(),
            left.to_string(),
            right.to_string(),
        ]);
        Context::with(|ctx| {
            let (gcd, x, y) = ctx.val(left).gcdext(ctx.val(right));
            let rust = format!(
                "VALEXT|{}|{}|{}",
                gcd.num_i64().expect("small gcd"),
                x.num_i64().expect("small coefficient"),
                y.num_i64().expect("small coefficient")
            );
            assert_eq!(rust, c, "gcdext({left}, {right})");
        });
    }
}

#[test]
fn same_source_unimodular_completion_matches_c() {
    fn compare(size: usize, rows: usize, values: &[i64]) {
        assert_eq!(values.len(), size * size);
        let mut arguments = vec!["MATCOMPLETE".to_owned(), size.to_string(), rows.to_string()];
        arguments.extend(values.iter().map(ToString::to_string));
        let c = run_oracle(&arguments);

        Context::with(|ctx| {
            let mut matrix = IntMat::zero(&ctx, size, size);
            for row in 0..size {
                for column in 0..size {
                    matrix = matrix.set_element(row, column, values[row * size + column]);
                }
            }
            let rust = match matrix.unimodular_complete(rows) {
                Ok(matrix) => {
                    let mut values = Vec::with_capacity(size * size);
                    for row in 0..size {
                        for column in 0..size {
                            values.push(
                                matrix
                                    .element(row, column)
                                    .to_i64()
                                    .expect("small completion value")
                                    .to_string(),
                            );
                        }
                    }
                    format!("MATCOMPLETE|{size}|{size}|{}", values.join(","))
                }
                Err(_) => "MATCOMPLETE|invalid".to_owned(),
            };
            assert_eq!(rust, c, "size={size} rows={rows} values={values:?}");
        });
    }

    compare(0, 0, &[]);
    compare(1, 0, &[27]);
    compare(1, 1, &[1]);
    compare(1, 1, &[-1]);
    compare(1, 1, &[2]);
    compare(2, 1, &[1, 2, 91, -37]);
    compare(2, 1, &[-1, 2, 0, 0]);
    compare(2, 1, &[2, 3, 0, 0]);
    compare(2, 1, &[2, 4, 0, 0]);
    compare(2, 2, &[1, 2, 3, 5]);
    compare(2, 2, &[1, 2, 2, 4]);
    compare(3, 1, &[2, 3, 5, 0, 0, 0, 0, 0, 0]);
    compare(3, 2, &[1, 2, 0, 0, 1, 3, 0, 0, 0]);
    compare(3, 2, &[2, 0, 0, 0, 2, 0, 0, 0, 0]);
}

#[test]
fn same_source_context_free_relation_data_matches_c() {
    let c = run_oracle(&["RELDATA".into()]);
    assert_eq!(c, include_str!("fixtures/relation_data.txt").trim_end());
}

#[test]
fn same_source_empty_relation_constraints_match_c() {
    use std::fmt::Write;

    for shape in ["params", "zero", "set", "map"] {
        for operation in ["eq", "ineq"] {
            let c = run_oracle(&["RELEMPTY".into(), shape.into(), operation.into()]);
            Context::with(|ctx| {
                let space = match shape {
                    "params" => ctx.params_space(2),
                    "zero" => ctx.set_space(0, 0).into_space(),
                    "set" => ctx.set_space(1, 2).into_space(),
                    "map" => ctx.map_space(1, 2, 2).into_space(),
                    _ => unreachable!(),
                };
                let local = LocalSpace::from(space.clone());
                let coefficients = ctx
                    .int_vec(std::iter::once(2).chain(std::iter::repeat_n(0, space.total_dim())));
                let constraint = if operation == "eq" {
                    Constraint::equality(local, coefficients)
                } else {
                    Constraint::inequality(local, coefficients)
                };
                let (empty, n_eq, n_ineq, constraints) = if space.is_set() {
                    let basic = BasicSet::empty(SetSpace::try_from_space(space.clone()).unwrap());
                    let sibling = basic.clone();
                    let basic = basic.add_constraint(constraint);
                    assert!(basic.plain_is_equal(&sibling));
                    (
                        basic.is_explicit_empty(),
                        basic.n_equality(),
                        basic.n_inequality(),
                        basic.constraints(),
                    )
                } else {
                    let basic = BasicMap::empty(MapSpace::try_from_space(space.clone()).unwrap());
                    let sibling = basic.clone();
                    let basic = basic.add_constraint(constraint);
                    assert!(basic.plain_is_equal(&sibling));
                    (
                        basic.is_explicit_empty(),
                        basic.n_equality(),
                        basic.n_inequality(),
                        basic.constraints(),
                    )
                };
                let n_in = space.dim(SpaceDim::In).unwrap_or(0);
                let n_out = space
                    .dim(SpaceDim::Out)
                    .or_else(|| space.dim(SpaceDim::Set))
                    .unwrap_or(0);
                let mut rust = format!(
                    "EMPTY|{}|1\nBMAP|{}|{n_in}|{n_out}|0|{n_eq}|{n_ineq}",
                    u8::from(empty),
                    space.n_param()
                );
                for constraint in constraints {
                    rust.push_str(match constraint.kind() {
                        ConstraintKind::Equality => ";E",
                        ConstraintKind::Inequality => ";I",
                    });
                    let row = constraint.coefficients();
                    for i in 0..row.len() {
                        write!(rust, ",{}", row.element(i).to_i64().unwrap()).unwrap();
                    }
                }
                assert_eq!(rust, c, "{shape} {operation}");
            });
        }
    }
}

#[test]
fn same_source_relation_cow_flags_and_hull_cache_match_c() {
    let c = run_oracle(&["RELFLAGS".into()]);
    assert_eq!(
        c,
        "COW|48|49|1|1\nUNIQUE|48|1\nHULL|00|11\nUNIQUEHULL|00\nTRANSFORM|158\nPROMOTE|278\nDIV|446"
    );
}

fn stage2_value(value: &isl::Val) -> String {
    value
        .to_i64()
        .map_or_else(|| "nan".to_owned(), |v| v.to_string())
}

fn stage2_matrix(matrix: &IntMat) -> String {
    let elements = (0..matrix.rows())
        .flat_map(|row| {
            (0..matrix.cols())
                .map(move |col| matrix.element(row, col).to_i64().unwrap().to_string())
        })
        .collect::<Vec<_>>()
        .join(",");
    format!("{}|{}|{elements}", matrix.rows(), matrix.cols())
}

#[test]
fn stage2_compression_matches_c() {
    type CompressionFixture = (
        &'static str,
        usize,
        &'static [&'static [i64]],
        &'static [i64],
    );
    let fixtures: &[CompressionFixture] = &[
        ("variable", 4, &[&[5, 2, 3, -4], &[1, -1, 2, 3]], &[]),
        ("variable", 2, &[&[1, 2]], &[]),
        ("variable", 3, &[], &[]),
        ("final", 4, &[&[2, 2, 4, 0]], &[1]),
        ("final", 4, &[&[2, 4, 6, 9]], &[1]),
        ("final", 3, &[&[1, 4, 2]], &[1]),
        ("parameter", 3, &[&[1, 2, 3]], &[5]),
        ("parameter", 3, &[&[1, 1, 0], &[0, 1, -1]], &[4, 6]),
        ("parameter", 3, &[&[4, 0, 0], &[2, 4, 2]], &[2, 6]),
        ("parameter", 2, &[&[1, 4]], &[2]),
        ("parameter", 2, &[&[0, 1], &[1, 1]], &[2, 2]),
        ("parameter", 1, &[&[6]], &[3]),
        ("parameter", 3, &[], &[]),
        (
            "extended",
            3,
            &[&[1, 1, 0], &[0, 1, -1]],
            &[3, 4, 0, 0, 2, 6, 0],
        ),
        ("extended", 2, &[&[1, 2]], &[1, 4]),
    ];
    Context::with(|ctx| {
        for &(op, cols, rows, extra) in fixtures {
            let mut args = vec![
                "COMPRESSION".to_owned(),
                op.to_owned(),
                rows.len().to_string(),
                cols.to_string(),
            ];
            args.extend(
                rows.iter()
                    .flat_map(|row| row.iter().map(ToString::to_string)),
            );
            args.extend(extra.iter().map(ToString::to_string));
            let b = if rows.is_empty() {
                IntMat::zero(&ctx, 0, cols)
            } else {
                ctx.int_mat(rows.iter().map(|row| row.to_vec()).collect())
            };
            let result = match op {
                "variable" | "final" => {
                    let (t, t2) = if op == "variable" {
                        b.variable_compression()
                    } else {
                        b.final_variable_compression(usize::try_from(extra[0]).unwrap())
                    }
                    .unwrap();
                    format!("{}\n{}", stage2_matrix(&t), stage2_matrix(&t2))
                }
                "parameter" => stage2_matrix(
                    &b.parameter_compression(&ctx.int_vec(extra.to_vec()))
                        .unwrap(),
                ),
                "extended" => {
                    let cols = usize::try_from(extra[0]).unwrap();
                    let a =
                        ctx.int_mat(extra[1..].chunks_exact(cols).map(<[i64]>::to_vec).collect());
                    stage2_matrix(&b.parameter_compression_ext(&a).unwrap())
                }
                _ => unreachable!("unknown compression {op}"),
            };
            assert_eq!(result, run_oracle(&args), "{args:?}");
        }
    });
}

#[derive(Clone, Copy)]
struct Stage2Basic<'a> {
    params: usize,
    inputs: usize,
    outputs: usize,
    rational: bool,
    div: &'a [&'a [i64]],
    eq: &'a [&'a [i64]],
    ineq: &'a [&'a [i64]],
}

impl Stage2Basic<'_> {
    fn map(inputs: usize, outputs: usize) -> Self {
        Self {
            params: 0,
            inputs,
            outputs,
            rational: false,
            div: &[],
            eq: &[],
            ineq: &[],
        }
    }

    fn args(self, args: &mut Vec<String>) {
        args.extend(
            [
                self.params,
                self.inputs,
                self.outputs,
                self.div.len(),
                self.eq.len(),
                self.ineq.len(),
                usize::from(self.rational),
            ]
            .map(|v| v.to_string()),
        );
        args.extend(
            [self.div, self.eq, self.ineq]
                .into_iter()
                .flatten()
                .flat_map(|row| row.iter().map(ToString::to_string)),
        );
    }

    fn local(self, space: Space) -> LocalSpace {
        let base = 2 + space.total_dim();
        self.div
            .iter()
            .enumerate()
            .fold(LocalSpace::from(space), |local, (i, row)| {
                if row[0] == 0 {
                    local.add_unknown()
                } else {
                    let coefficients = local.ctx().int_vec(row[1..base + i].to_vec());
                    local.add_division(row[0], coefficients)
                }
            })
    }

    fn constraints(self, local: &LocalSpace) -> Vec<Constraint> {
        self.eq
            .iter()
            .map(|row| (ConstraintKind::Equality, row))
            .chain(
                self.ineq
                    .iter()
                    .map(|row| (ConstraintKind::Inequality, row)),
            )
            .map(|(kind, row)| {
                Constraint::new(local.clone(), kind, local.ctx().int_vec(row.to_vec()))
            })
            .collect()
    }

    fn basic_map(self, ctx: &Context) -> BasicMap {
        let local = self.local(
            ctx.map_space(self.params, self.inputs, self.outputs)
                .into_space(),
        );
        let constraints = self.constraints(&local);
        BasicMap::from_constraints(local, constraints).set_rational(self.rational)
    }

    fn basic_set(self, ctx: &Context) -> BasicSet {
        let local = self.local(ctx.set_space(self.params, self.outputs).into_space());
        let constraints = self.constraints(&local);
        BasicSet::from_constraints(local, constraints).set_rational(self.rational)
    }
}

fn stage2_render(local: &LocalSpace, constraints: &[Constraint], empty: bool) -> String {
    use std::fmt::Write;
    let space = local.space();
    let equalities = constraints
        .iter()
        .filter(|c| c.kind() == ConstraintKind::Equality)
        .count();
    let mut result = format!(
        "BMAP|{}|{}|{}|{}|{equalities}|{}",
        space.n_param(),
        space.dim(SpaceDim::In).unwrap_or(0),
        space
            .dim(SpaceDim::Out)
            .or_else(|| space.dim(SpaceDim::Set))
            .unwrap(),
        local.n_div(),
        constraints.len() - equalities,
    );
    for constraint in constraints {
        let letter = if constraint.kind() == ConstraintKind::Equality {
            'E'
        } else {
            'I'
        };
        let coefficients = constraint.coefficients();
        write!(&mut result, ";{letter}").unwrap();
        for i in 0..coefficients.len() {
            write!(
                &mut result,
                ",{}",
                coefficients.element(i).to_i64().unwrap()
            )
            .unwrap();
        }
    }
    let (rows, width, divs) = local_div_matrix_i64(local);
    write!(&mut result, "\nDIVS|{rows}|{width}").unwrap();
    for row in divs {
        write!(
            &mut result,
            ";{}",
            row.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",")
        )
        .unwrap();
    }
    write!(&mut result, "\nEMPTY|{}", u8::from(empty)).unwrap();
    result
}

#[test]
#[allow(clippy::too_many_lines)] // Keep the C fixtures and their comparisons together.
fn stage2_basic_map_passes_match_c() {
    let two = Stage2Basic::map(1, 1);
    let one = Stage2Basic::map(0, 1);
    let fixtures = [
        (
            "normalize",
            Stage2Basic {
                eq: &[&[0, 0, 0], &[4, 2, -6]],
                ineq: &[&[-3, 4, -2], &[12, 0, 0]],
                ..two
            },
        ),
        (
            "normalize",
            Stage2Basic {
                eq: &[&[3, 2, 4]],
                ineq: &[&[-3, 4, -2]],
                rational: true,
                ..two
            },
        ),
        (
            "normalize",
            Stage2Basic {
                eq: &[&[3, 2, 4]],
                ..two
            },
        ),
        (
            "normalize",
            Stage2Basic {
                ineq: &[&[-4, 0]],
                ..one
            },
        ),
        (
            "gauss",
            Stage2Basic {
                eq: &[&[1, -2, 4], &[2, -4, 8], &[-2, 3, 0]],
                ineq: &[&[0, 2, -4]],
                ..two
            },
        ),
        (
            "gauss",
            Stage2Basic {
                eq: &[&[1, -2, 4], &[3, -4, 8]],
                ..two
            },
        ),
        (
            "gauss",
            Stage2Basic {
                div: &[&[0, 0, 0, 0]],
                eq: &[&[1, 1, -4]],
                ..one
            },
        ),
        (
            "sort",
            Stage2Basic {
                ineq: &[
                    &[1, 0, -2],
                    &[3, 1, 2],
                    &[2, 1, 2],
                    &[6, 0, 1],
                    &[-4, 0, 0],
                    &[4, 0, 0],
                ],
                ..two
            },
        ),
        (
            "duplicate",
            Stage2Basic {
                ineq: &[&[5, 1, 0], &[2, 1, 0], &[8, 0, 1], &[3, -1, 0]],
                ..two
            },
        ),
        (
            "duplicate",
            Stage2Basic {
                ineq: &[&[0, 1, 0], &[1, -1, 0], &[0, 1, 2]],
                ..two
            },
        ),
        (
            "duplicate",
            Stage2Basic {
                div: &[&[0, 0, 0, 0]],
                ineq: &[&[0, -1, 3], &[2, 1, -3]],
                ..one
            },
        ),
        (
            "duplicate",
            Stage2Basic {
                div: &[&[3, 0, 1, 0, 0]],
                ineq: &[&[0, 1, 0, 0], &[1, -1, 0, 0]],
                ..two
            },
        ),
        (
            "pairs",
            Stage2Basic {
                ineq: &[&[0, 1, 0], &[0, 0, 1], &[0, -1, 0], &[0, 0, -1]],
                ..two
            },
        ),
        (
            "pairs",
            Stage2Basic {
                ineq: &[&[0, 1], &[-1, -1]],
                ..one
            },
        ),
        (
            "unit",
            Stage2Basic {
                div: &[&[3, -1, 1, 0]],
                ineq: &[&[4, 0, 1], &[0, 2, -1]],
                ..one
            },
        ),
        (
            "unit",
            Stage2Basic {
                div: &[&[3, -1, 1, 0]],
                ineq: &[&[4, 0, 1], &[0, 2, -2]],
                ..one
            },
        ),
        (
            "reduce",
            Stage2Basic {
                eq: &[&[0, 3, 2]],
                ineq: &[&[1, 1, 0], &[0, 0, 1]],
                ..two
            },
        ),
        (
            "reduce",
            Stage2Basic {
                eq: &[&[1, 2, 2]],
                ineq: &[&[0, 0, 1]],
                ..two
            },
        ),
        (
            "finalize",
            Stage2Basic {
                div: &[&[3, 0, 1, 0]],
                ineq: &[&[0, 1, -3], &[2, -1, 3], &[1, 1, 0]],
                ..one
            },
        ),
        (
            "hull",
            Stage2Basic {
                div: &[&[3, 0, 1, 0]],
                ineq: &[&[1, 0, 1]],
                ..one
            },
        ),
        (
            "sort-divs",
            Stage2Basic {
                div: &[
                    &[4, 1, 1, 0, 0, 0],
                    &[0, 0, 0, 0, 0, 0],
                    &[2, 0, -1, 0, 0, 0],
                ],
                eq: &[&[0, 0, 1, 2, 3]],
                ..one
            },
        ),
        (
            "order-divs",
            Stage2Basic {
                div: &[&[4, 1, 1, 0, 0], &[3, 0, 0, 1, 0]],
                ..one
            },
        ),
        (
            "drop-other",
            Stage2Basic {
                ineq: &[&[0, 1, 0], &[7, 0, 1]],
                ..two
            },
        ),
        (
            "reverse",
            Stage2Basic {
                eq: &[&[2, -3, 1]],
                ineq: &[&[0, 1, 0]],
                ..two
            },
        ),
        (
            "neg",
            Stage2Basic {
                div: &[&[3, 1, 0, 1, 0]],
                eq: &[&[2, -3, 1, 0]],
                ineq: &[&[0, 1, 0, 1]],
                ..two
            },
        ),
        (
            "underlying",
            Stage2Basic {
                params: 1,
                div: &[&[3, 1, 0, 1, 0, 0]],
                eq: &[&[2, 1, -3, 1, 0]],
                ineq: &[&[0, 0, 1, 0, 1]],
                ..two
            },
        ),
    ];
    Context::with(|ctx| {
        for (op, fixture) in fixtures {
            let mut args = vec!["BASICSTRUCTURE".to_owned(), op.to_owned()];
            fixture.args(&mut args);
            let basic = fixture.basic_map(&ctx);
            if op == "underlying" {
                let rust = basic.underlying_set();
                assert_eq!(
                    stage2_render(
                        rust.local_space(),
                        &rust.constraints(),
                        rust.plain_is_empty()
                    ),
                    run_oracle(&args),
                    "{args:?}"
                );
                continue;
            }
            let rust = match op {
                "normalize" => basic.normalize_constraints().unwrap(),
                "gauss" => basic.gauss().unwrap(),
                "sort" => basic.sort_constraints(),
                "duplicate" => basic.remove_duplicate_constraints(true).unwrap(),
                "pairs" => basic.detect_inequality_pairs().unwrap(),
                "unit" => basic.eliminate_pure_unit_divs().unwrap(),
                "reduce" => basic.reduce_coefficients().unwrap(),
                "finalize" => basic.finalize().unwrap(),
                "hull" => basic.plain_affine_hull().unwrap(),
                "sort-divs" => basic.sort_divs().unwrap(),
                "order-divs" => basic.order_divs().unwrap(),
                "drop-other" => basic
                    .drop_constraints_not_involving_dims(MapDim::Out, 0, 1)
                    .unwrap(),
                "reverse" => basic.reverse(),
                "neg" => basic.neg(),
                _ => unreachable!("unknown relation operation {op}"),
            };
            assert_eq!(
                stage2_render(
                    rust.local_space(),
                    &rust.constraints(),
                    rust.plain_is_empty()
                ),
                run_oracle(&args),
                "{args:?}"
            );
        }
    });
}

#[test]
#[allow(clippy::too_many_lines)] // Keep the C fixtures and their comparisons together.
fn stage2_alignment_gist_and_predicates_match_c() {
    let two = Stage2Basic::map(1, 1);
    let equalities = Stage2Basic {
        eq: &[&[-8, 0, 1]],
        ..two
    };
    let input = Stage2Basic {
        div: &[&[3, 1, 0, 1, 0]],
        ineq: &[&[0, 1, 0, 1]],
        ..two
    };
    let model = Stage2Basic {
        div: &[&[5, 0, 1, 0, 0]],
        ineq: &[&[0, 1, 0, 0]],
        ..two
    };
    let gist = Stage2Basic {
        eq: &[&[-8, 0, 1]],
        ineq: &[&[0, 1, 0], &[5, -1, 0]],
        ..two
    };
    let unit = Stage2Basic::map(0, 1);
    let modulo = Stage2Basic {
        div: &[&[3, 0, -1, 1, 0]],
        eq: &[&[0, 1, -1, 3]],
        ineq: &[&[0, 0, 1, 0], &[2, 0, -1, 0]],
        ..two
    };
    Context::with(|ctx| {
        for (op, basic, other) in [
            ("align", input, model),
            ("gist", gist, equalities),
            ("union-gist", gist, equalities),
            ("gist", input, model),
            (
                "align",
                input,
                Stage2Basic {
                    div: &[&[5, 0, 1, 0, 0, 0], &[7, 0, 0, 0, 1, 0]],
                    ..two
                },
            ),
        ] {
            let mut args = vec!["BASICSTRUCTURE".to_owned(), op.to_owned()];
            basic.args(&mut args);
            other.args(&mut args);
            let basic = basic.basic_map(&ctx);
            let model = other.basic_map(&ctx);
            let rust = match op {
                "align" => basic.align_divs(&model).unwrap(),
                "gist" => basic.plain_gist(model).unwrap(),
                "union-gist" => Map::from_basic_map(basic)
                    .plain_gist_basic_map(model)
                    .unwrap()
                    .basic_maps()
                    .next()
                    .unwrap(),
                _ => unreachable!(),
            };
            assert_eq!(
                stage2_render(
                    rust.local_space(),
                    &rust.constraints(),
                    rust.plain_is_empty()
                ),
                run_oracle(&args),
                "{args:?}"
            );
        }
        for (a, b) in [
            (
                equalities,
                Stage2Basic {
                    ineq: &[&[7, 0, -1]],
                    ..two
                },
            ),
            (input, model),
            (equalities, equalities),
        ] {
            let mut args = vec!["BASICSTRUCTURE".to_owned(), "disjoint".to_owned()];
            a.args(&mut args);
            b.args(&mut args);
            let result = a.basic_map(&ctx).plain_is_disjoint(b.basic_map(&ctx));
            assert_eq!(u8::from(result).to_string(), run_oracle(&args), "{args:?}");
        }
        for fixture in [
            equalities,
            two,
            modulo,
            unit,
            Stage2Basic {
                eq: &[&[-4, 1]],
                ..unit
            },
            Stage2Basic {
                eq: &[&[-1, 1, 1]],
                ..two
            },
            Stage2Basic {
                div: &[&[0, 0, 0, 0, 0]],
                eq: &[&[-1, 1, 1, 1]],
                ..two
            },
        ] {
            let mut args = vec!["BASICSTRUCTURE".to_owned(), "predicates".to_owned()];
            fixture.args(&mut args);
            let basic = fixture.basic_map(&ctx);
            let predicates = [
                basic.plain_is_empty(),
                basic.plain_is_non_empty(),
                basic.plain_is_universe(),
                basic.plain_is_singleton(),
                basic.plain_is_single_valued(),
                basic.plain_is_injective(),
            ]
            .map(|b| u8::from(b).to_string())
            .join(",");
            let result = format!(
                "{predicates},{}",
                stage2_value(&basic.plain_val_if_fixed(MapDim::Out, 0))
            );
            assert_eq!(result, run_oracle(&args), "{args:?}");
        }
    });
}

#[test]
fn stage2_residue_classes_match_c() {
    let two = Stage2Basic::map(0, 2);
    Context::with(|ctx| {
        for (pos, fixture) in [
            (0, two),
            (
                1,
                Stage2Basic {
                    eq: &[&[-11, 0, 1]],
                    ..two
                },
            ),
            (
                1,
                Stage2Basic {
                    eq: &[&[-1, -4, 1]],
                    ..two
                },
            ),
            (
                1,
                Stage2Basic {
                    eq: &[&[2, -8, 2]],
                    ..two
                },
            ),
            (
                1,
                Stage2Basic {
                    eq: &[&[1, -8, 2]],
                    ..two
                },
            ),
            (
                0,
                Stage2Basic {
                    eq: &[&[0, 0, 1]],
                    ..two
                },
            ),
        ] {
            let mut args = vec![
                "RESIDUECLASS".to_owned(),
                "basic".to_owned(),
                pos.to_string(),
            ];
            fixture.args(&mut args);
            let (m, r) = fixture.basic_set(&ctx).dim_residue_class(pos).unwrap();
            assert_eq!(
                format!("{},{}", stage2_value(&m), stage2_value(&r)),
                run_oracle(&args),
                "{args:?}"
            );
        }
        let left = Stage2Basic {
            eq: &[&[-1, -4, 1]],
            ..two
        }
        .basic_set(&ctx);
        let right = Stage2Basic {
            eq: &[&[-3, -4, 1]],
            ..two
        }
        .basic_set(&ctx);
        let union = left.union(right);
        let (m, r) = union.dim_residue_class(1).unwrap();
        let args = [
            "RESIDUECLASS",
            "set",
            "1",
            "{ [i,j] : j = 4i + 1 or j = 4i + 3 }",
        ]
        .map(str::to_owned);
        assert_eq!(
            format!("{},{}", stage2_value(&m), stage2_value(&r)),
            run_oracle(&args)
        );
        let empty = Set::empty(ctx.set_space(0, 2).into_space().try_into_set().unwrap());
        let (m, r) = empty.dim_residue_class(1).unwrap();
        let args = ["RESIDUECLASS", "set", "1", "{ [i,j] : false }"].map(str::to_owned);
        assert_eq!(
            format!("{},{}", stage2_value(&m), stage2_value(&r)),
            run_oracle(&args)
        );
    });
}

#[test]
fn stage2_local_space_operations_match_c() {
    Context::with(|ctx| {
        let base = LocalSpace::from(ctx.set_space(0, 1)).add_division(2, ctx.int_vec(vec![1, 1]));
        let left = base.clone().add_division(3, ctx.int_vec(vec![-1, 0, 1]));
        let right = base.add_unknown();
        let cmp = if left.cmp_divisions(&right).is_lt() {
            -1
        } else {
            1
        };
        let involved = [
            left.involves_dims(LocalSpaceDim::Set, 0, 1),
            left.involves_dims(LocalSpaceDim::Div, 0, 1),
            left.involves_dims(LocalSpaceDim::Div, 1, 1),
        ]
        .map(u8::from);
        let point = left.extend_point_vec(ctx.int_vec(vec![1, -8]));
        let values = (0..point.len())
            .map(|i| point.element(i).to_i64().unwrap().to_string())
            .collect::<Vec<_>>()
            .join(",");
        let result = format!(
            "{cmp},{},{},{}\n{}|{values}",
            involved[0],
            involved[1],
            involved[2],
            point.len()
        );
        assert_eq!(result, run_oracle(&["LOCALSTRUCTURE".to_owned()]));
    });
}

#[test]
#[allow(clippy::too_many_lines)] // Keep the C fixtures and their comparisons together.
fn stage2_tuple_transforms_and_aligned_disjoint_union_match_c() {
    fn named_set(ctx: &Context, name: &str, dimensions: &[&str]) -> SetSpace {
        dimensions
            .iter()
            .enumerate()
            .fold(
                ctx.set_space(0, dimensions.len())
                    .into_space()
                    .set_tuple_name(SpaceTuple::Set, name),
                |space, (i, name)| space.set_dim_name(SpaceDim::Set, i, *name),
            )
            .try_into_set()
            .unwrap()
    }
    fn inequality_map(space: MapSpace, row: &[i64]) -> BasicMap {
        let local = LocalSpace::from(space.into_space());
        let coefficients = local.ctx().int_vec(row.to_vec());
        let constraint = Constraint::inequality(local.clone(), coefficients);
        BasicMap::from_constraints(local, vec![constraint])
    }
    fn inequality_set(space: SetSpace, row: &[i64]) -> BasicSet {
        let local = LocalSpace::from(space.into_space());
        let coefficients = local.ctx().int_vec(row.to_vec());
        let constraint = Constraint::inequality(local.clone(), coefficients);
        BasicSet::from_constraints(local, vec![constraint])
    }
    fn basic_snapshot(local: &LocalSpace, constraints: &[Constraint], empty: bool) -> String {
        format!(
            "{}\n{}",
            render_space_tree(local.space()),
            stage2_render(local, constraints, empty)
        )
    }
    Context::with(|ctx| {
        let wrapped = MapSpace::from_domain_and_range(
            named_set(&ctx, "A", &["i"]),
            named_set(&ctx, "B", &["j", "k"]),
        )
        .wrap();
        let c = named_set(&ctx, "C", &["x"]);
        let domain = inequality_map(
            MapSpace::from_domain_and_range(wrapped.clone(), c.clone()),
            &[-5, 1, 2, 3, 4],
        );
        let range = inequality_map(
            MapSpace::from_domain_and_range(c, wrapped.clone()),
            &[-5, 4, 1, 2, 3],
        );
        let set = inequality_set(named_set(&ctx, "S", &["i"]), &[-5, 1]);
        for (op, map) in [
            (
                "domain-reverse",
                Map::from_basic_map(domain).domain_reverse(),
            ),
            ("range-reverse", Map::from_basic_map(range).range_reverse()),
            (
                "from-domain",
                Map::from_domain(Set::from_basic_set(set.clone())),
            ),
            ("from-range", Map::from_range(Set::from_basic_set(set))),
        ] {
            let basic = map.basic_maps().next().unwrap();
            let result = basic_snapshot(
                basic.local_space(),
                &basic.constraints(),
                basic.plain_is_empty(),
            );
            assert_eq!(
                result,
                run_oracle(&["RELATIONTRANSFORMS".to_owned(), op.to_owned()]),
                "{op}"
            );
        }
        let params = ctx
            .set_space(1, 0)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "p")
            .params();
        for (op, set) in [
            (
                "wrapped-reverse",
                Set::from_basic_set(inequality_set(wrapped, &[-5, 1, 2, 3])).wrapped_reverse(),
            ),
            (
                "from-params",
                Set::from_basic_set(inequality_set(params.try_into_set().unwrap(), &[-5, 1]))
                    .from_params(),
            ),
        ] {
            let basic = set.basic_sets().next().unwrap();
            let result = basic_snapshot(
                basic.local_space(),
                &basic.constraints(),
                basic.plain_is_empty(),
            );
            assert_eq!(
                result,
                run_oracle(&["RELATIONTRANSFORMS".to_owned(), op.to_owned()]),
                "{op}"
            );
        }

        let part = |params: [&str; 2], eq: &[i64], ineq: &[i64]| {
            let space = ctx
                .map_space(2, 1, 1)
                .into_space()
                .set_tuple_name(SpaceTuple::In, "A")
                .set_tuple_name(SpaceTuple::Out, "B")
                .set_dim_name(SpaceDim::In, 0, "i")
                .set_dim_name(SpaceDim::Out, 0, "j")
                .set_dim_name(SpaceDim::Param, 0, params[0])
                .set_dim_name(SpaceDim::Param, 1, params[1]);
            let local = LocalSpace::from(space);
            let constraints = vec![
                Constraint::equality(local.clone(), ctx.int_vec(eq.to_vec())),
                Constraint::inequality(local.clone(), ctx.int_vec(ineq.to_vec())),
            ];
            Map::from_basic_map(BasicMap::from_constraints(local, constraints))
        };
        let left = part(["p", "q"], &[0, -1, 0, -1, 1], &[0, 0, -1, 1, 0]);
        let right = part(["q", "r"], &[0, 0, -1, -1, 1], &[-1, 1, 0, -1, 0]);
        let union = left.union_disjoint(right);
        assert!(union.is_disjoint());
        let result = union
            .basic_maps()
            .map(|basic| {
                basic_snapshot(
                    basic.local_space(),
                    &basic.constraints(),
                    basic.plain_is_empty(),
                )
            })
            .collect::<Vec<_>>()
            .join("\n");
        assert_eq!(
            result,
            run_oracle(&["RELATIONTRANSFORMS".to_owned(), "union-disjoint".to_owned()])
        );

        let local = LocalSpace::from(ctx.set_space(1, 2).set_dim_name(isl::SetDim::Param, 0, "p"));
        let fixed = Set::from_basic_set(BasicSet::from_constraints(
            local.clone(),
            vec![
                Constraint::equality(local.clone(), ctx.int_vec(vec![-5, 0, 1, 0])),
                Constraint::inequality(local, ctx.int_vec(vec![0, -1, 0, 1])),
            ],
        ))
        .plain_multi_val_if_fixed();
        let result = fixed
            .iter()
            .map(|value| stage2_value(&value))
            .collect::<Vec<_>>()
            .join(",");
        assert_eq!(
            result,
            run_oracle(&["RELATIONTRANSFORMS".to_owned(), "fixed".to_owned()])
        );
        assert_eq!(fixed.space().n_param(), 0);
    });
}

fn stage2_args(op: &str, set: bool, basic: Stage2Basic<'_>) -> Vec<String> {
    let mut args = vec![
        "ALGEBRA".to_owned(),
        op.to_owned(),
        usize::from(set).to_string(),
    ];
    basic.args(&mut args);
    args
}

fn stage2_map_result(basic: &BasicMap) -> String {
    stage2_render(
        basic.local_space(),
        &basic.constraints(),
        basic.plain_is_empty(),
    )
}

fn stage2_set_result(basic: &BasicSet) -> String {
    stage2_render(
        basic.local_space(),
        &basic.constraints(),
        basic.plain_is_empty(),
    )
}

fn stage2_val(value: &isl::Val) -> String {
    if value.is_nan() {
        return "nan".into();
    }
    if value.is_pos_infinity() {
        return "+inf".into();
    }
    if value.is_neg_infinity() {
        return "-inf".into();
    }
    let n = value.num_i64().expect("small numerator");
    let d = value.den_i64().expect("small denominator");
    if d == 1 {
        n.to_string()
    } else {
        format!("{n}/{d}")
    }
}

fn stage2_lp_result(result: isl::LpResult, show_witness: bool) -> String {
    match result {
        isl::LpResult::Empty => "empty".into(),
        isl::LpResult::Unbounded => "unbounded".into(),
        isl::LpResult::Optimal { value, witness } => {
            use std::fmt::Write;
            let mut result = stage2_val(&value);
            if show_witness {
                for i in 0..witness.len() {
                    write!(result, ",{}", witness.element(i).to_i64().unwrap()).unwrap();
                }
            }
            result
        }
    }
}

#[test]
fn stage2b_rational_lp_matches_c() {
    let set = Stage2Basic {
        rational: true,
        ..Stage2Basic::map(0, 1)
    };
    let interval = Stage2Basic {
        ineq: &[&[-1, 2], &[5, -3]],
        ..set
    };
    let outside = Stage2Basic {
        ineq: &[&[-12, 2], &[13, -2]],
        ..set
    };
    let fixtures = [
        interval,
        Stage2Basic {
            ineq: &[&[-1, 2]],
            ..set
        },
        Stage2Basic {
            ineq: &[&[-1, 2], &[0, -1]],
            ..set
        },
        Stage2Basic {
            eq: &[&[-1, 2]],
            ..set
        },
        Stage2Basic {
            ineq: &[&[8, 3], &[-3, -2]],
            ..set
        },
        Stage2Basic {
            div: &[&[0, 0, 0, 0]],
            ineq: &[&[0, 0, 1], &[1, 0, -2]],
            ..set
        },
    ];
    Context::with(|ctx| {
        for fixture in fixtures {
            let basic = fixture.basic_set(&ctx);
            let objective = if fixture.div.is_empty() {
                vec![2, 3]
            } else {
                vec![2, 0, 3]
            };
            for max in [false, true] {
                for exact in [false, true] {
                    let mut args = vec![
                        "LP".into(),
                        "basic".into(),
                        u8::from(exact).to_string(),
                        u8::from(max).to_string(),
                    ];
                    fixture.args(&mut args);
                    args.extend(objective.iter().chain([&2]).map(ToString::to_string));
                    let f = ctx.int_vec(objective.clone());
                    let result = if exact {
                        basic.solve_lp(max, &f, 2).unwrap()
                    } else {
                        basic.solve_lp_rounded(max, &f, 2).unwrap()
                    };
                    assert_eq!(
                        stage2_lp_result(result, true),
                        run_oracle(&args),
                        "{args:?}"
                    );
                }
            }
        }
        let basic = interval.basic_map(&ctx);
        let map = Map::from_basic_map(basic).add_basic_map(outside.basic_map(&ctx));
        for max in [false, true] {
            let mut args = vec![
                "LP".into(),
                "union".into(),
                "1".into(),
                u8::from(max).to_string(),
            ];
            interval.args(&mut args);
            outside.args(&mut args);
            args.extend(["0", "1", "1"].map(str::to_owned));
            assert_eq!(
                stage2_lp_result(map.solve_lp(max, &ctx.int_vec([0, 1]), 1).unwrap(), false),
                run_oracle(&args)
            );
        }
        let set =
            Set::from_basic_set(interval.basic_set(&ctx)).add_basic_set(outside.basic_set(&ctx));
        assert_eq!(
            stage2_lp_result(set.solve_lp(true, &ctx.int_vec([0, 1]), 1).unwrap(), false),
            "13/2"
        );
    });
}

#[test]
fn stage2b_affine_lp_merges_divisions_and_aligns_parameters() {
    Context::with(|ctx| {
        let set_space = ctx
            .set_space(1, 1)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "p");
        let local = LocalSpace::from(set_space).add_division(3, ctx.int_vec([0, 1, 1]));
        let rows = [
            (ConstraintKind::Equality, [-1, 1, 0, 0]),
            (ConstraintKind::Inequality, [0, 0, -1, 3]),
            (ConstraintKind::Inequality, [2, 0, 1, -3]),
            (ConstraintKind::Inequality, [0, 0, 1, 0]),
            (ConstraintKind::Inequality, [7, 0, -1, 0]),
        ];
        let basic = BasicSet::from_constraints(
            local.clone(),
            rows.into_iter()
                .map(|(kind, row)| Constraint::new(local.clone(), kind, ctx.int_vec(row)))
                .collect(),
        );
        let objective_space =
            ctx.set_space(1, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "q");
        let objective_local =
            LocalSpace::from(objective_space).add_division(2, ctx.int_vec([1, 0, 1]));
        let objective = Aff::from_coefficients(objective_local, 1, ctx.int_vec([0, 0, 0, 1]));
        for max in [false, true] {
            let args = [
                "LP",
                "val",
                "1",
                if max { "1" } else { "0" },
                "[p] -> { [x] : p = 1 and 0 <= x <= 7 and x <= 3 * floor((x+p)/3) <= x+2 }",
                "[q] -> { [x] -> [(floor((x+1)/2))] }",
            ]
            .map(str::to_owned);
            let value = if max {
                basic.max_lp_val(&objective)
            } else {
                basic.min_lp_val(&objective)
            };
            assert_eq!(stage2_val(&value.unwrap()), run_oracle(&args));
            let set = Set::from_basic_set(basic.clone());
            let value = if max {
                set.max_lp_val(&objective)
            } else {
                set.min_lp_val(&objective)
            };
            assert_eq!(stage2_val(&value.unwrap()), run_oracle(&args));
        }
    });
}

#[test]
fn stage2b_tableau_passes_match_c() {
    let x = Stage2Basic::map(0, 1);
    let xy = Stage2Basic::map(0, 2);
    let fixtures = [
        (
            "redundant",
            Stage2Basic {
                ineq: &[&[0, 1, 0], &[0, 0, 1], &[0, 1, 1], &[1, 2, 1], &[2, -1, -1]],
                ..xy
            },
        ),
        (
            "redundant",
            Stage2Basic {
                div: &[&[0, 0, 0, 0]],
                eq: &[&[0, -1, 1]],
                ineq: &[&[0, 1, 0], &[0, 0, 1], &[3, -1, 0]],
                ..x
            },
        ),
        (
            "implicit",
            Stage2Basic {
                ineq: &[&[0, 2], &[1, -2]],
                ..x
            },
        ),
        (
            "implicit",
            Stage2Basic {
                rational: true,
                ineq: &[&[0, 1, 0], &[0, 0, 1], &[0, -1, -1]],
                ..xy
            },
        ),
        (
            "implicit",
            Stage2Basic {
                eq: &[&[-1, 2, 0]],
                ineq: &[&[0, 0, 1], &[0, 0, -1], &[1, 0, 1]],
                ..xy
            },
        ),
        (
            "implicit",
            Stage2Basic {
                ineq: &[&[-1, 2], &[1, -2]],
                ..x
            },
        ),
        (
            "cone",
            Stage2Basic {
                ineq: &[&[0, 0, 1], &[4, 0, -1], &[2, 1, 1]],
                ..xy
            },
        ),
    ];
    Context::with(|ctx| {
        for (op, basic) in fixtures {
            let args = stage2_args(op, op == "cone", basic);
            let rust = match op {
                "cone" => stage2_set_result(&basic.basic_set(&ctx).recession_cone().unwrap()),
                "implicit" => {
                    stage2_map_result(&basic.basic_map(&ctx).implicit_equalities().unwrap())
                }
                _ => stage2_map_result(&basic.basic_map(&ctx).remove_redundancies().unwrap()),
            };
            assert_eq!(rust, run_oracle(&args), "{args:?}");
        }
    });
}

#[test]
#[allow(clippy::too_many_lines)] // Keep the oracle cases beside their raw input rows.
fn stage2b_division_elimination_matches_c() {
    let x = Stage2Basic::map(0, 1);
    let one_unknown = Stage2Basic {
        div: &[&[0, 0, 0, 0]],
        ..x
    };
    let two_unknown = Stage2Basic {
        div: &[&[0, 0, 0, 0, 0], &[0, 0, 0, 0, 0]],
        ..x
    };
    let fixtures = [
        (
            "simplify",
            Stage2Basic {
                ineq: &[&[1, 1, 1], &[0, 0, -1], &[2, -1, -1]],
                ..one_unknown
            },
        ),
        (
            "simplify",
            Stage2Basic {
                eq: &[&[-1, 2]],
                ..x
            },
        ),
        (
            "drop-divs",
            Stage2Basic {
                ineq: &[&[0, 1, 3], &[1, 0, 4]],
                ..one_unknown
            },
        ),
        (
            "drop-divs",
            Stage2Basic {
                ineq: &[&[0, 1, 3], &[2, -1, -3]],
                ..one_unknown
            },
        ),
        (
            "drop-divs",
            Stage2Basic {
                eq: &[&[0, 1, 2, 4]],
                ..two_unknown
            },
        ),
        (
            "drop-divs",
            Stage2Basic {
                ineq: &[
                    &[0, 0, 1, 0],
                    &[2, 0, -1, 0],
                    &[0, 1, 2, 6],
                    &[0, -1, -2, -6],
                    &[0, 0, 0, 1],
                    &[10, 0, 0, -1],
                ],
                ..two_unknown
            },
        ),
        (
            "drop-divs",
            Stage2Basic {
                ineq: &[&[0, 1, 2], &[-2, 1, -3], &[10, -1, 0], &[-2, 1, 0]],
                ..one_unknown
            },
        ),
        (
            "drop-divs",
            Stage2Basic {
                ineq: &[&[0, 1, 2], &[1, 1, -2], &[3, 1, 0]],
                ..one_unknown
            },
        ),
        (
            "remove-unknown",
            Stage2Basic {
                ineq: &[&[0, 1, 3], &[1, 0, -2]],
                ..one_unknown
            },
        ),
        (
            "drop-unknown",
            Stage2Basic {
                ineq: &[&[0, 1, 3], &[1, 0, -2], &[3, -1, 0]],
                ..one_unknown
            },
        ),
    ];
    Context::with(|ctx| {
        for (op, fixture) in fixtures {
            let basic = fixture.basic_map(&ctx);
            let result = match op {
                "simplify" => basic.simplify(),
                "drop-divs" => basic.drop_redundant_divs(),
                "remove-unknown" => basic.remove_unknown_divs(),
                "drop-unknown" => basic.drop_constraints_involving_unknown_divs(),
                _ => unreachable!(),
            };
            let args = stage2_args(op, false, fixture);
            assert_eq!(
                stage2_map_result(&result.unwrap()),
                run_oracle(&args),
                "{args:?}"
            );
        }
    });
}

#[test]
fn stage2b_equality_removal_matches_c() {
    fn matrix(matrix: &IntMat) -> String {
        let count = matrix.cols();
        let entries = (0..matrix.rows())
            .flat_map(|i| {
                (0..count).map(move |j| matrix.element(i, j).to_i64().unwrap().to_string())
            })
            .collect::<Vec<_>>()
            .join(",");
        format!("{}|{count}|{entries}", matrix.rows())
    }
    let space = Stage2Basic::map(0, 2);
    Context::with(|ctx| {
        for fixture in [
            Stage2Basic {
                eq: &[&[-2, 2, 4]],
                ineq: &[&[3, -1, 1]],
                ..space
            },
            Stage2Basic {
                eq: &[&[-1, 2, 4]],
                ..space
            },
            Stage2Basic {
                ineq: &[&[0, 1, 0]],
                ..space
            },
        ] {
            let (set, forward, backward) = fixture.basic_set(&ctx).remove_equalities().unwrap();
            let result = format!(
                "{}\n{}\n{}",
                stage2_set_result(&set),
                matrix(&forward),
                matrix(&backward)
            );
            let args = stage2_args("remove-equalities", true, fixture);
            assert_eq!(result, run_oracle(&args), "{args:?}");
        }
    });
}

#[test]
#[allow(clippy::too_many_lines)] // Keep the oracle cases beside their raw input rows.
fn stage2b_basic_products_and_projection_match_c() {
    let shape = Stage2Basic::map(1, 1);
    let left = Stage2Basic {
        eq: &[&[-1, -2, 1]],
        ineq: &[&[0, 1, 0], &[6, -1, 0]],
        ..shape
    };
    let right = Stage2Basic {
        eq: &[&[3, -1, 1]],
        ineq: &[&[0, 1, 0], &[11, -1, 0]],
        ..shape
    };
    Context::with(|ctx| {
        for (op, a, b) in [
            ("intersect", left, right),
            ("apply-range", left, right),
            ("apply-domain", left, right),
            ("sum", left, right),
            (
                "intersect-domain",
                left,
                Stage2Basic {
                    ineq: &[&[-2, 1]],
                    ..Stage2Basic::map(0, 1)
                },
            ),
            (
                "intersect-range",
                left,
                Stage2Basic {
                    ineq: &[&[4, -1]],
                    ..Stage2Basic::map(0, 1)
                },
            ),
            (
                "intersect-params",
                Stage2Basic {
                    params: 1,
                    eq: &[&[0, 0, 1, -1]],
                    ..shape
                },
                Stage2Basic {
                    params: 1,
                    ineq: &[&[-1, 1]],
                    ..Stage2Basic::map(0, 0)
                },
            ),
        ] {
            let mut args = stage2_args(op, false, a);
            b.args(&mut args);
            let left = a.basic_map(&ctx);
            let result = match op {
                "intersect" => left.intersect(b.basic_map(&ctx)),
                "apply-range" => left.apply_range(b.basic_map(&ctx)),
                "apply-domain" => left.apply_domain(b.basic_map(&ctx)),
                "sum" => left.sum(b.basic_map(&ctx)),
                "intersect-domain" => left.intersect_domain(b.basic_set(&ctx)),
                "intersect-range" => left.intersect_range(b.basic_set(&ctx)),
                "intersect-params" => left.intersect_params(b.basic_set(&ctx)),
                _ => unreachable!(),
            };
            assert_eq!(
                stage2_map_result(&result.unwrap()),
                run_oracle(&args),
                "{args:?}"
            );
        }

        let rational = Stage2Basic {
            rational: true,
            ineq: &[&[0, 1, 1], &[1, 1, -2], &[2, -1, 0]],
            ..shape
        };
        for (op, fixture) in [
            ("project", left),
            ("project", rational),
            ("eliminate", left),
            ("eliminate", rational),
            ("remove-dims", rational),
        ] {
            let mut args = stage2_args(op, false, fixture);
            let basic = fixture.basic_map(&ctx);
            let result = match op {
                "project" => basic.project_out(MapDim::In, 0, 1),
                "eliminate" => basic.eliminate(MapDim::In, 0, 1),
                _ => basic.remove_dims(MapDim::In, 0, 1),
            };
            args.extend(["1", "0", "1"].map(str::to_owned));
            assert_eq!(
                stage2_map_result(&result.unwrap()),
                run_oracle(&args),
                "{args:?}"
            );
        }

        for op in [
            "domain",
            "range",
            "domain-map",
            "range-map",
            "equate",
            "order-ge",
            "order-gt",
            "fix-si",
            "fix-val",
            "floordiv",
        ] {
            let mut args = stage2_args(op, false, left);
            let map = left.basic_map(&ctx);
            let rust = match op {
                "domain" => stage2_set_result(&map.domain().unwrap()),
                "range" => stage2_set_result(&map.range().unwrap()),
                "domain-map" => stage2_map_result(&map.domain_map().unwrap()),
                "range-map" => stage2_map_result(&map.range_map().unwrap()),
                "equate" => stage2_map_result(&map.equate(MapDim::In, 0, MapDim::Out, 0).unwrap()),
                "order-ge" => {
                    stage2_map_result(&map.order_ge(MapDim::In, 0, MapDim::Out, 0).unwrap())
                }
                "order-gt" => {
                    stage2_map_result(&map.order_gt(MapDim::In, 0, MapDim::Out, 0).unwrap())
                }
                "fix-si" => {
                    args.push("3".into());
                    stage2_map_result(&map.fix_si(MapDim::Out, 0, 3).unwrap())
                }
                "fix-val" => {
                    args.push("3".into());
                    stage2_map_result(&map.fix_val(MapDim::Out, 0, ctx.val(3)).unwrap())
                }
                _ => {
                    args.push("2".into());
                    stage2_map_result(&map.floordiv_val(2).unwrap())
                }
            };
            assert_eq!(rust, run_oracle(&args), "{args:?}");
        }

        let input = Stage2Basic {
            ineq: &[&[-2, 1], &[5, -1]],
            ..Stage2Basic::map(0, 1)
        };
        let mut args = stage2_args("apply", true, input);
        left.args(&mut args);
        assert_eq!(
            stage2_set_result(&input.basic_set(&ctx).apply(left.basic_map(&ctx)).unwrap()),
            run_oracle(&args)
        );
        for op in ["lower", "upper", "params"] {
            let mut args = stage2_args(op, true, input);
            let set = input.basic_set(&ctx);
            let result = match op {
                "lower" => {
                    args.push("3".into());
                    set.lower_bound_val(SetDim::Set, 0, 3)
                }
                "upper" => {
                    args.push("3".into());
                    set.upper_bound_val(SetDim::Set, 0, 3)
                }
                _ => set.params(),
            };
            assert_eq!(
                stage2_set_result(&result.unwrap()),
                run_oracle(&args),
                "{args:?}"
            );
        }
    });
}

#[test]
fn stage2b_basic_set_intersect_params_matches_c_for_equal_spaces() {
    let shape = Stage2Basic::map(0, 1);
    let lower = Stage2Basic {
        ineq: &[&[0, 1]],
        ..shape
    };
    let upper = Stage2Basic {
        ineq: &[&[3, -1]],
        ..shape
    };
    Context::with(|ctx| {
        let mut args = stage2_args("intersect-params", true, lower);
        upper.args(&mut args);
        let result = lower
            .basic_set(&ctx)
            .intersect_params(upper.basic_set(&ctx));
        assert_eq!(stage2_set_result(&result.unwrap()), run_oracle(&args));
    });
}

#[test]
fn stage2b_affine_preimage_matches_c() {
    let bounds = Stage2Basic {
        ineq: &[&[0, 1], &[5, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let relation = Stage2Basic {
        eq: &[&[-1, -1, 1]],
        ..Stage2Basic::map(1, 1)
    };
    Context::with(|ctx| {
        let local = LocalSpace::from(ctx.set_space(0, 1));
        let map = ctx.map_space(0, 1, 1);
        let half = MultiAff::new(
            map.clone(),
            vec![Aff::from_coefficients(
                local.clone(),
                2,
                ctx.int_vec([1, 1]),
            )],
        );
        let div = local.add_division(3, ctx.int_vec([1, 1]));
        let floor = MultiAff::new(
            map,
            vec![Aff::from_coefficients(div, 1, ctx.int_vec([0, 0, 1]))],
        );
        for (text, aff) in [
            ("{ [x] -> [(x+1)/2] }", half),
            ("{ [x] -> [(floor((x+1)/3))] }", floor),
        ] {
            for (op, set, fixture) in [
                ("preimage", true, bounds),
                (
                    "preimage",
                    true,
                    Stage2Basic {
                        rational: true,
                        ..bounds
                    },
                ),
                ("preimage-domain", false, relation),
                ("preimage-range", false, relation),
            ] {
                let rust = match op {
                    "preimage" => stage2_set_result(
                        &fixture
                            .basic_set(&ctx)
                            .preimage_multi_aff(aff.clone())
                            .unwrap(),
                    ),
                    "preimage-domain" => stage2_map_result(
                        &fixture
                            .basic_map(&ctx)
                            .preimage_domain_multi_aff(aff.clone())
                            .unwrap(),
                    ),
                    _ => stage2_map_result(
                        &fixture
                            .basic_map(&ctx)
                            .preimage_range_multi_aff(aff.clone())
                            .unwrap(),
                    ),
                };
                let mut args = stage2_args(op, set, fixture);
                args.push(text.into());
                assert_eq!(rust, run_oracle(&args), "{args:?}");
            }
        }
    });
}

#[test]
fn stage2b_union_normalization_and_predicates_match_c() {
    let space = Stage2Basic::map(1, 1);
    let left = Stage2Basic {
        eq: &[&[0, -1, 1]],
        ineq: &[&[0, 1, 0], &[1, 1, 0]],
        ..space
    };
    let equal = Stage2Basic {
        eq: &[&[0, -1, 1]],
        ineq: &[&[0, 1, 0]],
        ..space
    };
    let disjoint = Stage2Basic {
        eq: &[&[-1, -1, 1]],
        ..space
    };
    Context::with(|ctx| {
        for (op, right) in [
            ("plain-equal", equal),
            ("plain-disjoint", disjoint),
            ("plain-disjoint", equal),
            ("union", equal),
            ("union", disjoint),
            ("union-normalize", disjoint),
        ] {
            let a = Map::from_basic_map(left.basic_map(&ctx));
            let b = Map::from_basic_map(right.basic_map(&ctx));
            let mut args = stage2_args(op, false, left);
            right.args(&mut args);
            let result = if op == "plain-equal" {
                u8::from(a.plain_is_equal(&b)).to_string()
            } else if op == "plain-disjoint" {
                u8::from(a.plain_is_disjoint(&b).unwrap()).to_string()
            } else {
                let map = if op == "union" {
                    a.union(b)
                } else {
                    a.add_basic_map(right.basic_map(&ctx)).normalize()
                };
                let parts = map
                    .unwrap()
                    .basic_maps()
                    .map(|part| stage2_map_result(&part))
                    .collect::<Vec<_>>();
                format!("PARTS|{}\n{}", parts.len(), parts.join("\n"))
            };
            assert_eq!(result, run_oracle(&args), "{args:?}");
        }
    });
}

#[test]
fn stage2b_tableau_pivot_orders_match_c_for_coupled_bounds() {
    Context::with(|ctx| {
        let mut seed = 31_u64;
        let mut coefficient = |radius: i64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            i64::try_from((seed >> 32) % u64::try_from(2 * radius + 1).unwrap()).unwrap() - radius
        };
        for rational in [false, true] {
            for _ in 0..28 {
                let rows = [
                    [-coefficient(3), 3, 0],
                    [5 + coefficient(3), -3, 0],
                    [-coefficient(3), 0, 3],
                    [5 + coefficient(3), 0, -3],
                    [coefficient(3), coefficient(4), coefficient(4)],
                    [coefficient(3), coefficient(4), coefficient(4)],
                ];
                let ineq: Vec<_> = rows.iter().map(<[i64; 3]>::as_slice).collect();
                let fixture = Stage2Basic {
                    rational,
                    ineq: &ineq,
                    ..Stage2Basic::map(0, 2)
                };
                let basic = fixture.basic_map(&ctx);
                for (op, result) in [
                    ("implicit", basic.clone().implicit_equalities()),
                    ("redundant", basic.clone().remove_redundancies()),
                ] {
                    let args = stage2_args(op, false, fixture);
                    assert_eq!(
                        stage2_map_result(&result.unwrap()),
                        run_oracle(&args),
                        "{args:?}"
                    );
                }
            }
        }
    });
}

#[test]
fn stage2b_division_dimension_dependencies_match_c() {
    let xy = Stage2Basic::map(0, 2);
    let fixtures = [
        Stage2Basic {
            div: &[&[4, 0, 1, 0, 0]],
            ineq: &[
                &[3, 1, 0, 0],
                &[0, 0, 1, -2],
                &[0, 1, 0, -4],
                &[3, -1, 0, 4],
            ],
            ..xy
        },
        Stage2Basic {
            div: &[&[2, 0, 1, 0, 0]],
            ineq: &[
                &[0, 1, 0, 0],
                &[1, -1, 0, 0],
                &[0, 2, -1, 6],
                &[1, -2, 1, -6],
            ],
            ..xy
        },
        Stage2Basic {
            div: &[&[4, 0, 1, 0, 0, 0], &[2, 0, 0, 1, 1, 0]],
            ineq: &[&[3, 1, 0, 0, 0], &[0, 0, 1, -2, 0], &[3, 0, 0, 0, -1]],
            ..xy
        },
    ];
    Context::with(|ctx| {
        for fixture in fixtures {
            for op in ["remove-involving", "drop-constraints"] {
                let basic = fixture.basic_set(&ctx);
                let result = if op == "remove-involving" {
                    basic.remove_divs_involving_dims(SetDim::Set, 0, 1)
                } else {
                    basic.drop_constraints_involving_dims(SetDim::Set, 0, 1)
                };
                let mut args = stage2_args(op, true, fixture);
                args.extend(["2", "0", "1"].map(str::to_owned));
                assert_eq!(
                    stage2_set_result(&result.unwrap()),
                    run_oracle(&args),
                    "{args:?}"
                );
            }
        }
    });
}

#[test]
fn stage2b_union_algebra_matches_c() {
    let space = Stage2Basic::map(1, 1);
    let left = Stage2Basic {
        eq: &[&[0, -2, 1]],
        ineq: &[&[0, 1, 0], &[4, -1, 0]],
        ..space
    };
    let right = Stage2Basic {
        eq: &[&[-1, -1, 1]],
        ineq: &[&[-1, 1, 0], &[3, -1, 0]],
        ..space
    };
    Context::with(|ctx| {
        let map = Map::from_basic_map(left.basic_map(&ctx)).add_basic_map(right.basic_map(&ctx));
        let af_space = ctx.map_space(0, 1, 1);
        let local = LocalSpace::from(ctx.set_space(0, 1));
        let affine = MultiAff::new(
            af_space,
            vec![Aff::from_coefficients(local, 2, ctx.int_vec([1, 1]))],
        );
        for op in [
            "project",
            "eliminate",
            "remove-dims",
            "domain",
            "range",
            "params",
            "domain-map",
            "range-map",
            "fix-si",
            "fix-val",
            "upper",
            "order-ge",
            "preimage-domain",
            "preimage-range",
        ] {
            let mut args = vec!["UNIONALGEBRA".into(), op.into(), "0".into()];
            left.args(&mut args);
            right.args(&mut args);
            let parts: Vec<_> = match op {
                "domain" => map
                    .clone()
                    .domain()
                    .unwrap()
                    .basic_sets()
                    .map(|p| stage2_set_result(&p))
                    .collect(),
                "range" => map
                    .clone()
                    .range()
                    .unwrap()
                    .basic_sets()
                    .map(|p| stage2_set_result(&p))
                    .collect(),
                "params" => map
                    .clone()
                    .params()
                    .unwrap()
                    .basic_sets()
                    .map(|p| stage2_set_result(&p))
                    .collect(),
                _ => {
                    let input = map.clone();
                    let result = match op {
                        "project" => input.project_out(MapDim::Out, 0, 1),
                        "eliminate" => input.eliminate(MapDim::Out, 0, 1),
                        "remove-dims" => input.remove_dims(MapDim::Out, 0, 1),
                        "domain-map" => input.domain_map(),
                        "range-map" => input.range_map(),
                        "fix-si" => input.fix_si(MapDim::Out, 0, 3),
                        "fix-val" => input.fix_val(MapDim::Out, 0, 3),
                        "upper" => input.upper_bound_val(MapDim::Out, 0, 3),
                        "order-ge" => input.order_ge(MapDim::In, 0, MapDim::Out, 0),
                        "preimage-domain" => {
                            args.push("{ [x] -> [(x+1)/2] }".into());
                            input.preimage_domain_multi_aff(affine.clone())
                        }
                        _ => {
                            args.push("{ [x] -> [(x+1)/2] }".into());
                            input.preimage_range_multi_aff(affine.clone())
                        }
                    };
                    result
                        .unwrap()
                        .basic_maps()
                        .map(|p| stage2_map_result(&p))
                        .collect()
                }
            };
            assert_eq!(
                format!("PARTS|{}\n{}", parts.len(), parts.join("\n")).trim_end(),
                run_oracle(&args),
                "{args:?}"
            );
        }
    });
}

#[test]
fn stage2b_preimage_aligns_component_divisions() {
    let fixture = Stage2Basic {
        eq: &[&[0, -1, 1]],
        ineq: &[&[0, 1, 1], &[7, -1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    Context::with(|ctx| {
        let space = ctx.map_space(0, 2, 2);
        let local = LocalSpace::from(ctx.set_space(0, 2));
        let even = local.clone().add_division(2, ctx.int_vec([0, 1, 0]));
        let third = local.add_division(3, ctx.int_vec([1, 0, 1]));
        let affine = MultiAff::new(
            space,
            vec![
                Aff::from_coefficients(even, 1, ctx.int_vec([0, 0, 0, 1])),
                Aff::from_coefficients(third, 1, ctx.int_vec([0, 0, 0, 1])),
            ],
        );
        let mut args = stage2_args("preimage", true, fixture);
        args.push("{ [x, y] -> [(floor(x/2)), (floor((y+1)/3))] }".into());
        let result = fixture.basic_set(&ctx).preimage_multi_aff(affine);
        assert_eq!(
            stage2_set_result(&result.unwrap()),
            run_oracle(&args),
            "{args:?}"
        );
    });
}

#[test]
fn stage2b_scaled_bounds_and_implicit_disjointness_match_c() {
    let fixed = Stage2Basic {
        ineq: &[&[0, 2], &[1, -2]],
        ..Stage2Basic::map(0, 1)
    };
    let other = Stage2Basic {
        ineq: &[&[-2, 2], &[3, -2]],
        ..fixed
    };
    Context::with(|ctx| {
        let a = Set::from_basic_set(fixed.basic_set(&ctx));
        let b = Set::from_basic_set(other.basic_set(&ctx));
        let mut args = stage2_args("plain-disjoint", true, fixed);
        other.args(&mut args);
        assert_eq!(
            u8::from(a.plain_is_disjoint(&b).unwrap()).to_string(),
            run_oracle(&args)
        );
    });
}

fn stage2c_args(
    op: &str,
    set: bool,
    mode: usize,
    first: bool,
    basic: Stage2Basic<'_>,
) -> Vec<String> {
    let mut args = vec![
        "INTEGER".into(),
        op.into(),
        usize::from(set).to_string(),
        mode.to_string(),
        usize::from(first).to_string(),
    ];
    basic.args(&mut args);
    args
}

#[test]
fn stage2c_reduced_bases_match_c() {
    let skinny = Stage2Basic {
        ineq: &[
            &[0, 1, 0],
            &[0, 0, 1],
            &[-1, 10, -1],
            &[4, -10, 1],
            &[9, 0, -1],
        ],
        ..Stage2Basic::map(0, 2)
    };
    let skewed = Stage2Basic {
        ineq: &[
            &[2, 1, 0, 0],
            &[19, -1, 0, 0],
            &[0, -7, 1, 0],
            &[4, 7, -1, 0],
            &[0, -3, -5, 1],
            &[2, 3, 5, -1],
        ],
        ..Stage2Basic::map(0, 3)
    };
    let subspace = Stage2Basic {
        eq: &[&[-3, -1, 1, 1]],
        ineq: &[
            &[0, 1, 0, 0],
            &[13, -1, 0, 0],
            &[0, -10, 1, 0],
            &[1, 10, -1, 0],
        ],
        ..Stage2Basic::map(0, 3)
    };
    Context::with(|ctx| {
        for first in [false, true] {
            ctx.set_gbr_only_first(first);
            for fixture in [skinny, skewed, subspace] {
                let args = stage2c_args("basis", true, 2, first, fixture);
                assert_eq!(
                    stage2_matrix(&fixture.basic_set(&ctx).reduced_basis().unwrap()),
                    run_oracle(&args),
                    "{args:?}"
                );
            }
        }
    });
}

fn stage2c_point(point: &Point) -> String {
    if point.is_void() {
        return "void".into();
    }
    let space = point.space();
    [
        (SetDim::Param, space.n_param()),
        (SetDim::Set, space.dim(SpaceDim::Set).unwrap_or(0)),
    ]
    .into_iter()
    .flat_map(|(dim, n)| (0..n).map(move |i| stage2_val(&point.coordinate(dim, i))))
    .collect::<Vec<_>>()
    .join(",")
}

#[test]
fn stage2c_sampling_and_emptiness_match_c() {
    let cases = [
        Stage2Basic {
            ineq: &[&[-1, 2], &[1, -2]],
            ..Stage2Basic::map(0, 1)
        },
        Stage2Basic {
            ineq: &[&[-2, 10, 0], &[3, -10, 0], &[-1, 0, 2], &[11, 0, -2]],
            ..Stage2Basic::map(0, 2)
        },
        Stage2Basic {
            ineq: &[&[-1, 3, 2], &[-1, -1, 2]],
            ..Stage2Basic::map(0, 2)
        },
        Stage2Basic {
            ineq: &[&[-1, 3, -3], &[8, -3, 3], &[-1, 1, 1]],
            ..Stage2Basic::map(0, 2)
        },
        Stage2Basic {
            ineq: &[
                &[0, 1, 0, 0, 0],
                &[3, -1, 0, 0, 0],
                &[-1, 3, 2, 0, 0],
                &[11, -3, -2, 0, 0],
                &[0, 0, 0, 1, 0],
                &[2, 0, 0, -1, 0],
                &[-1, 0, 0, 2, 3],
                &[7, 0, 0, -2, -3],
            ],
            ..Stage2Basic::map(0, 4)
        },
        Stage2Basic {
            div: &[&[2, 0, 1, 0, 0]],
            ineq: &[
                &[-1, 1, 0, 0],
                &[7, -1, 0, 0],
                &[0, 1, 0, -2],
                &[1, -1, 0, 2],
            ],
            eq: &[&[-1, 0, 1, -1]],
            ..Stage2Basic::map(0, 2)
        },
        Stage2Basic {
            ineq: &[
                &[0, 1, 0],
                &[0, 0, 1],
                &[-1, 10, -1],
                &[4, -10, 1],
                &[9, 0, -1],
            ],
            ..Stage2Basic::map(0, 2)
        },
        Stage2Basic {
            ineq: &[
                &[0, 1, 0],
                &[0, 0, 1],
                &[-1, 10, -1],
                &[4, -10, 1],
                &[4, 0, -1],
            ],
            ..Stage2Basic::map(0, 2)
        },
    ];
    Context::with(|ctx| {
        for (mode, gbr) in [
            isl::GbrMode::Never,
            isl::GbrMode::Once,
            isl::GbrMode::Always,
        ]
        .into_iter()
        .enumerate()
        {
            ctx.set_gbr(gbr);
            for fixture in cases {
                for op in ["empty", "point", "sample"] {
                    let basic = fixture.basic_set(&ctx);
                    let result = match op {
                        "empty" => u8::from(basic.is_empty().unwrap()).to_string(),
                        "point" => basic
                            .sample_point()
                            .unwrap()
                            .as_ref()
                            .map_or_else(|| "void".into(), stage2c_point),
                        _ => stage2_set_result(&basic.sample().unwrap()),
                    };
                    let args = stage2c_args(op, true, mode, false, fixture);
                    assert_eq!(result, run_oracle(&args), "{args:?}");
                }
            }
        }
    });
}

#[test]
fn stage2c_integer_equalities_and_hulls_match_c() {
    let cylinder = Stage2Basic {
        ineq: &[&[-1, 2, -2], &[3, -2, 2], &[0, 1, 0], &[4, -1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    let thin = Stage2Basic {
        ineq: &[&[-1, 2, -2], &[3, -2, 2], &[0, 1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    let even = Stage2Basic {
        div: &[&[0, 0, 0, 0]],
        eq: &[&[0, -1, 2]],
        ..Stage2Basic::map(0, 1)
    };
    let shifted = Stage2Basic {
        eq: &[&[4, -1, 2]],
        ..even
    };
    Context::with(|ctx| {
        for fixture in [cylinder, thin] {
            for op in ["detect", "hull"] {
                let bset = fixture.basic_set(&ctx);
                let result = if op == "detect" {
                    bset.detect_equalities()
                } else {
                    bset.affine_hull()
                };
                let args = stage2c_args(op, true, 2, false, fixture);
                assert_eq!(
                    stage2_set_result(&result.unwrap()),
                    run_oracle(&args),
                    "{args:?}"
                );
                let map_fixture = Stage2Basic {
                    inputs: 1,
                    outputs: 1,
                    ..fixture
                };
                let bmap = map_fixture.basic_map(&ctx);
                let result = if op == "detect" {
                    bmap.detect_equalities()
                } else {
                    bmap.affine_hull()
                };
                let args = stage2c_args(op, false, 2, false, map_fixture);
                assert_eq!(
                    stage2_map_result(&result.unwrap()),
                    run_oracle(&args),
                    "{args:?}"
                );
            }
        }
        let union = Set::from_basic_set(even.basic_set(&ctx))
            .union(Set::from_basic_set(shifted.basic_set(&ctx)));
        let mut args = stage2c_args("union-hull", true, 2, false, even);
        shifted.args(&mut args);
        assert_eq!(
            stage2_set_result(&union.unwrap().affine_hull().unwrap()),
            run_oracle(&args),
            "{args:?}"
        );
    });
}

#[test]
fn stage2c_integer_optima_match_c() {
    let triangle = Stage2Basic {
        ineq: &[&[0, 1, 0], &[0, 0, 1], &[10, -4, -3]],
        ..Stage2Basic::map(0, 2)
    };
    let gap = Stage2Basic {
        ineq: &[&[0, 0, 1], &[0, 5, -1], &[5, -5, -1]],
        ..Stage2Basic::map(0, 2)
    };
    let infeasible = Stage2Basic {
        ineq: &[&[-1, 2, 0], &[1, -2, 0]],
        ..Stage2Basic::map(0, 2)
    };
    let cone = Stage2Basic {
        eq: &[&[-1, -2, 1]],
        ineq: &[&[0, 1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    Context::with(|ctx| {
        for fixture in [triangle, gap, infeasible, cone] {
            let basic = fixture.basic_set(&ctx);
            let set = Set::from_basic_set(basic.clone());
            let objective = Aff::from_coefficients(
                LocalSpace::from(ctx.set_space(0, 2)),
                1,
                ctx.int_vec([0, 1, 1]),
            );
            let result = [
                set.min_val(&objective),
                basic.max_val(&objective),
                set.dim_max_val(0),
            ]
            .iter()
            .map(|v| stage2_val(v.as_ref().unwrap()))
            .collect::<Vec<_>>()
            .join(",");
            let mut args = stage2c_args("opt", true, 2, false, fixture);
            args.extend(["{ [x, y] -> [(x + y)] }".into(), "0".into()]);
            assert_eq!(result, run_oracle(&args), "{args:?}");
        }
        let local = LocalSpace::from(ctx.set_space(0, 2)).add_division(2, ctx.int_vec([0, 1, 1]));
        let objective = Aff::from_coefficients(local, 1, ctx.int_vec([0, 0, 0, 1]));
        let basic = triangle.basic_set(&ctx);
        let set = Set::from_basic_set(basic.clone());
        let result = [
            set.min_val(&objective),
            basic.max_val(&objective),
            set.dim_max_val(0),
        ]
        .iter()
        .map(|v| stage2_val(v.as_ref().unwrap()))
        .collect::<Vec<_>>()
        .join(",");
        let mut args = stage2c_args("opt", true, 2, false, triangle);
        args.extend(["{ [x, y] -> [(floor((x + y)/2))] }".into(), "0".into()]);
        assert_eq!(result, run_oracle(&args));
    });
}

fn stage2c_algebra_args(
    op: &str,
    left_set: bool,
    left: &[Stage2Basic<'_>],
    right: Option<(bool, &[Stage2Basic<'_>])>,
) -> Vec<String> {
    let right_code = right.map_or(-1, |(set, _)| i32::from(set));
    let mut args = vec![
        "INTEGER-ALGEBRA".into(),
        op.into(),
        u8::from(left_set).to_string(),
        right_code.to_string(),
        left.len().to_string(),
    ];
    for fixture in left {
        fixture.args(&mut args);
    }
    if let Some((_, fixtures)) = right {
        args.push(fixtures.len().to_string());
        for fixture in fixtures {
            fixture.args(&mut args);
        }
    }
    args
}

fn stage2c_union_render(parts: impl Iterator<Item = String>) -> String {
    let parts = parts.collect::<Vec<_>>();
    let mut output = format!("PARTS|{}", parts.len());
    for part in parts {
        output.push('\n');
        output.push_str(&part);
    }
    output
}

fn stage2c_map_render(map: &Map) -> String {
    stage2c_union_render(map.basic_maps().map(|part| stage2_map_result(&part)))
}

fn stage2c_set_render(set: &Set) -> String {
    stage2c_union_render(set.basic_sets().map(|part| stage2_set_result(&part)))
}

#[test]
fn stage2c_map_algebra_matches_c() {
    type Operation = (&'static str, fn(Map, Map) -> Map);

    let left = Stage2Basic {
        eq: &[&[-1, -2, 1]],
        ineq: &[&[0, 1, 0], &[4, -1, 0]],
        ..Stage2Basic::map(1, 1)
    };
    let right = Stage2Basic {
        eq: &[&[1, -1, 1]],
        ineq: &[&[1, 1, 0], &[7, -1, 0]],
        ..Stage2Basic::map(1, 1)
    };
    let domain = Stage2Basic {
        ineq: &[&[-1, 1], &[3, -1]],
        ..Stage2Basic::map(0, 1)
    };
    Context::with(|ctx| {
        let a = Map::from_basic_map(left.basic_map(&ctx));
        let b = Map::from_basic_map(right.basic_map(&ctx));
        let set = Set::from_basic_set(domain.basic_set(&ctx));
        let binary: &[Operation] = &[
            ("intersect", |a, b| a.intersect(b).unwrap()),
            ("apply-range", |a, b| a.apply_range(b).unwrap()),
            ("apply-domain", |a, b| a.apply_domain(b).unwrap()),
            ("sum", |a, b| a.sum(b).unwrap()),
            ("product", |a, b| a.product(b).unwrap()),
            ("flat-product", |a, b| a.flat_product(b).unwrap()),
            ("domain-product", |a, b| a.domain_product(b).unwrap()),
            ("range-product", |a, b| a.range_product(b).unwrap()),
            ("flat-domain-product", |a, b| {
                a.flat_domain_product(b).unwrap()
            }),
            ("flat-range-product", |a, b| {
                a.flat_range_product(b).unwrap()
            }),
            ("lex-lt", |a, b| a.lex_lt_map(b).unwrap()),
            ("lex-le", |a, b| a.lex_le_map(b).unwrap()),
            ("lex-gt", |a, b| a.lex_gt_map(b).unwrap()),
            ("lex-ge", |a, b| a.lex_ge_map(b).unwrap()),
            ("factor-domain", |a, b| {
                a.product(b).unwrap().factor_domain().unwrap()
            }),
            ("factor-range", |a, b| {
                a.product(b).unwrap().factor_range().unwrap()
            }),
            ("intersect-domain-factor-range", |a, b| {
                a.domain_product(b.clone())
                    .unwrap()
                    .intersect_domain_factor_range(b)
                    .unwrap()
            }),
        ];
        for (op, apply) in binary {
            let args = stage2c_algebra_args(op, false, &[left], Some((false, &[right])));
            assert_eq!(
                stage2c_map_render(&apply(a.clone(), b.clone())),
                run_oracle(&args),
                "{op}"
            );
        }
        for (op, result) in [
            ("domain", a.clone().intersect_domain(set.clone())),
            ("range", a.clone().intersect_range(set.clone())),
        ] {
            let args = stage2c_algebra_args(op, false, &[left], Some((true, &[domain])));
            assert_eq!(
                stage2c_map_render(&result.unwrap()),
                run_oracle(&args),
                "{op}"
            );
        }
        for (op, result) in [
            ("equate", a.clone().equate(MapDim::In, 0, MapDim::Out, 0)),
            ("oppose", a.clone().oppose(MapDim::In, 0, MapDim::Out, 0)),
            (
                "order-lt",
                a.clone().order_lt(MapDim::In, 0, MapDim::Out, 0),
            ),
            ("order-gt", a.order_gt(MapDim::In, 0, MapDim::Out, 0)),
        ] {
            let args = stage2c_algebra_args(op, false, &[left], None);
            assert_eq!(
                stage2c_map_render(&result.unwrap()),
                run_oracle(&args),
                "{op}"
            );
        }
    });
}

#[test]
fn stage2c_set_algebra_matches_c() {
    let left = Stage2Basic {
        ineq: &[&[0, 1], &[3, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let right = Stage2Basic {
        ineq: &[&[-1, 1], &[4, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let map = Stage2Basic {
        eq: &[&[1, -1, 1]],
        ..Stage2Basic::map(1, 1)
    };
    Context::with(|ctx| {
        let a = Set::from_basic_set(left.basic_set(&ctx));
        let b = Set::from_basic_set(right.basic_set(&ctx));
        for (op, result) in [
            ("intersect", a.clone().intersect(b.clone())),
            ("product", a.clone().product(b.clone())),
            ("flat-product", a.clone().flat_product(b.clone())),
            (
                "factor-domain",
                a.clone().product(b.clone()).unwrap().factor_domain(),
            ),
            (
                "factor-range",
                a.clone().product(b.clone()).unwrap().factor_range(),
            ),
            (
                "intersect-factor-domain",
                a.clone()
                    .product(b.clone())
                    .unwrap()
                    .intersect_factor_domain(a.clone()),
            ),
            ("sum", a.clone().sum(b.clone())),
        ] {
            let args = stage2c_algebra_args(op, true, &[left], Some((true, &[right])));
            assert_eq!(
                stage2c_set_render(&result.unwrap()),
                run_oracle(&args),
                "{op}"
            );
        }
        for (op, result) in [
            ("from", Map::from_domain_and_range(a.clone(), b.clone())),
            (
                "flatten-map",
                a.clone().product(b.clone()).unwrap().flatten_map(),
            ),
            ("lex-lt", a.clone().lex_lt_set(b.clone())),
            ("lex-le", a.clone().lex_le_set(b.clone())),
            ("lex-gt", a.clone().lex_gt_set(b.clone())),
            ("lex-ge", a.clone().lex_ge_set(b)),
        ] {
            let args = stage2c_algebra_args(op, true, &[left], Some((true, &[right])));
            assert_eq!(
                stage2c_map_render(&result.unwrap()),
                run_oracle(&args),
                "{op}"
            );
        }
        let args = stage2c_algebra_args("apply", true, &[left], Some((false, &[map])));
        let applied = a.clone().apply(Map::from_basic_map(map.basic_map(&ctx)));
        assert_eq!(stage2c_set_render(&applied.unwrap()), run_oracle(&args));

        let pma = PwMultiAff::from_multi_aff(MultiAff::new(
            MapSpace::anonymous(&ctx, 0, 1, 1),
            vec![Aff::from_coefficients(
                LocalSpace::from(ctx.set_space(0, 1)),
                1,
                ctx.int_vec([1, 2]),
            )],
        ));
        let mut args = stage2c_algebra_args("preimage", true, &[left], None);
        args.push("{ [x] -> [(1 + 2x)] }".into());
        assert_eq!(
            stage2c_set_render(&a.preimage_pw_multi_aff(pma).unwrap()),
            run_oracle(&args)
        );
    });
}

#[test]
fn stage2c_filtered_intersection_and_empty_removal_match_c() {
    let left = Stage2Basic {
        ineq: &[&[-1, 2, -2], &[5, -2, 2], &[0, 1, 0], &[4, -1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    let right = Stage2Basic {
        ineq: &[&[-1, 2, -2], &[1, -2, 2], &[0, 0, 1]],
        ..Stage2Basic::map(0, 2)
    };
    Context::with(|ctx| {
        let a = Set::from_basic_set(left.basic_set(&ctx));
        let b = Set::from_basic_set(right.basic_set(&ctx));
        assert!(!b.plain_is_empty());
        let args = stage2c_algebra_args("intersect", true, &[left], Some((true, &[right])));
        let result = a.clone().intersect(b.clone());
        assert!(result.clone().unwrap().plain_is_empty());
        assert_eq!(stage2c_set_render(&result.unwrap()), run_oracle(&args));

        let args = stage2c_algebra_args("remove-empty", true, &[left, right], None);
        let union = a.union(b);
        assert_eq!(
            stage2c_set_render(&union.clone().unwrap().remove_empty_parts().unwrap()),
            run_oracle(&args)
        );
        let args = stage2c_algebra_args("prove-and-remove-empty", true, &[left, right], None);
        for part in union.clone().unwrap().basic_sets() {
            let _ = part.is_empty();
        }
        assert_eq!(
            stage2c_set_render(&union.unwrap().remove_empty_parts().unwrap()),
            run_oracle(&args)
        );
    });
}

#[test]
fn stage2c_union_optimization_matches_c_across_disjuncts() {
    let lower = Stage2Basic {
        ineq: &[&[-3, 1, 0], &[6, -1, 0], &[0, 0, 1], &[2, 0, -1]],
        ..Stage2Basic::map(0, 2)
    };
    let higher = Stage2Basic {
        ineq: &[&[-8, 1, 0], &[11, -1, 0], &[0, 0, 1], &[2, 0, -1]],
        ..Stage2Basic::map(0, 2)
    };
    let trailing_infeasible = Stage2Basic {
        ineq: &[
            &[-1, 2, -2],
            &[1, -2, 2],
            &[0, 1, 0],
            &[4, -1, 0],
            &[0, 0, 1],
        ],
        ..Stage2Basic::map(0, 2)
    };
    Context::with(|ctx| {
        let objective = Aff::from_coefficients(
            LocalSpace::from(ctx.set_space(0, 2)),
            1,
            ctx.int_vec([0, 1, 0]),
        );
        for (left, right) in [(lower, higher), (lower, trailing_infeasible)] {
            let a = Set::from_basic_set(left.basic_set(&ctx));
            let b = Set::from_basic_set(right.basic_set(&ctx));
            let mut args = stage2c_args("union-opt", true, 2, false, left);
            right.args(&mut args);
            args.push("{ [x, y] -> [(x)] }".into());
            assert_eq!(
                stage2_val(&a.union(b).unwrap().min_val(&objective).unwrap()),
                run_oracle(&args)
            );
        }
    });
}

#[test]
fn stage2c_expression_optima_match_c() {
    Context::with(|ctx| {
        let space = ctx
            .set_space(1, 1)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "p");
        let local = LocalSpace::from(space.clone());
        let constant = Aff::from_coefficients(local.clone(), 1, ctx.int_vec([2, 0, 0]));
        let variable = Aff::from_coefficients(local, 1, ctx.int_vec([3, -1, 1]));
        let pa = PwAff::from_aff(constant.clone());
        let pb = PwAff::from_aff(variable.clone());
        let map_space = ctx
            .map_space(1, 1, 2)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "p")
            .try_into_map()
            .unwrap();
        let pma =
            PwMultiAff::from_multi_aff(MultiAff::new(map_space.clone(), vec![constant, variable]));
        let multi_pw = isl::MultiPwAff::new(map_space.clone(), vec![pa.clone(), pb.clone()], None);
        let upa = UnionPwAff::empty(space.clone().params()).add_pw_aff(pa.clone());
        let upb = UnionPwAff::empty(space.params()).add_pw_aff(pb);
        let multi_union = isl::MultiUnionPwAff::new(
            map_space.range(),
            vec![upa.clone().unwrap(), upb.unwrap()],
            None,
        );
        let scalar = [
            pa.clone().min_val(),
            pa.max_val(),
            upa.clone().unwrap().min_val(),
            upa.unwrap().max_val(),
        ];
        let multi = [
            pma.clone().min_multi_val(),
            pma.max_multi_val(),
            multi_pw.clone().min_multi_val(),
            multi_pw.max_multi_val(),
            multi_union.clone().min_multi_val(),
            multi_union.max_multi_val(),
        ];
        let results = scalar
            .iter()
            .map(|v| stage2_val(v.as_ref().unwrap()))
            .chain(multi.iter().map(|vals| {
                let vals = vals.as_ref().unwrap();
                let values = vals
                    .iter()
                    .map(|value| stage2_val(&value))
                    .collect::<Vec<_>>()
                    .join(",");
                format!("{}|{values}", vals.space().n_param())
            }))
            .collect::<Vec<_>>()
            .join("\n");
        let args = [
            "INTEGER-EXPRESSIONS",
            "[p] -> { [x] -> [(2)] }",
            "[p] -> { [x] -> [(2), (3 - p + x)] }",
        ]
        .map(str::to_owned);
        assert_eq!(results, run_oracle(&args));
    });
}

#[test]
fn stage2c_parameter_intersections_and_domain_ids_match_c() {
    use std::fmt::Write as _;

    let map = Stage2Basic {
        params: 1,
        eq: &[&[0, -1, -1, 1]],
        ..Stage2Basic::map(1, 1)
    };
    let set = Stage2Basic {
        params: 1,
        ineq: &[&[0, -1, 1], &[2, 1, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let params = Stage2Basic {
        params: 1,
        ineq: &[&[-1, 1], &[4, -1]],
        ..Stage2Basic::map(0, 0)
    };
    Context::with(|ctx| {
        let domain = Set::from_basic_set(params.basic_set(&ctx)).params();
        let args = stage2c_algebra_args("params", false, &[map], Some((true, &[params])));
        let relation =
            Map::from_basic_map(map.basic_map(&ctx)).intersect_params(domain.clone().unwrap());
        assert_eq!(stage2c_map_render(&relation.unwrap()), run_oracle(&args));
        let args = stage2c_algebra_args("params", true, &[set], Some((true, &[params])));
        let relation = Set::from_basic_set(set.basic_set(&ctx)).intersect_params(domain.unwrap());
        assert_eq!(stage2c_set_render(&relation.unwrap()), run_oracle(&args));

        let map = Stage2Basic {
            ineq: &[&[0, 1, 1, 0]],
            ..Stage2Basic::map(2, 1)
        };
        let domain = Stage2Basic {
            ineq: &[&[0, 1, 0]],
            ..Stage2Basic::map(0, 2)
        };
        let map_shape =
            ctx.map_space(0, 2, 1)
                .into_space()
                .set_dim_name(SpaceDim::In, 1, "retained");
        let local = map.local(map_shape);
        let relation = BasicMap::from_constraints(local.clone(), map.constraints(&local));
        let domain_shape = ctx
            .set_space(0, 2)
            .into_space()
            .set_dim_name(SpaceDim::Set, 0, "copied")
            .set_dim_name(SpaceDim::Set, 1, "ignored");
        let local = domain.local(domain_shape);
        let set = BasicSet::from_constraints(local.clone(), domain.constraints(&local));
        let result = Map::from_basic_map(relation).intersect_domain(Set::from_basic_set(set));
        let mut snapshot = format!(
            "{},{}\n",
            result
                .clone()
                .unwrap()
                .space()
                .dim_name(SpaceDim::In, 0)
                .unwrap(),
            result
                .clone()
                .unwrap()
                .space()
                .dim_name(SpaceDim::In, 1)
                .unwrap()
        );
        write!(snapshot, "{}", stage2c_map_render(&result.clone().unwrap())).unwrap();
        let args = stage2c_algebra_args("domain-ids", false, &[map], Some((true, &[domain])));
        assert_eq!(snapshot, run_oracle(&args));
        let part = result.unwrap().basic_maps().next().unwrap();
        assert_eq!(part.space().dim_name(SpaceDim::In, 0), Some("copied"));
        assert_eq!(part.space().dim_name(SpaceDim::In, 1), Some("retained"));
    });
}

#[test]
fn stage2c_projection_lex_prefix_and_map_preimages_match_c() {
    let domain = Stage2Basic {
        ineq: &[&[0, 1, -1], &[4, -1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    let relation = Stage2Basic {
        ineq: &[&[0, 1, -1], &[4, 0, -1]],
        ..Stage2Basic::map(1, 1)
    };
    Context::with(|ctx| {
        let args = stage2c_algebra_args("project-map", true, &[domain], None);
        let projection =
            Set::from_basic_set(domain.basic_set(&ctx)).project_onto_map(SetDim::Set, 1, 1);
        assert_eq!(stage2c_map_render(&projection.unwrap()), run_oracle(&args));

        let shape = Stage2Basic::map(3, 2);
        let space = MapSpace::anonymous(&ctx, 0, 3, 2);
        let mut args = stage2c_algebra_args("lex-prefix", false, &[shape], None);
        args.push("2".into());
        assert_eq!(
            stage2c_map_render(&Map::lex_le_first(space.clone(), 2).unwrap()),
            run_oracle(&args)
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| Map::lex_ge_first(space, 3)))
                .is_err()
        );

        let local = LocalSpace::from(ctx.set_space(0, 1));
        let expression = PwMultiAff::from_multi_aff(MultiAff::new(
            MapSpace::anonymous(&ctx, 0, 1, 1),
            vec![Aff::from_coefficients(local, 1, ctx.int_vec([1, 2]))],
        ));
        let map = Map::from_basic_map(relation.basic_map(&ctx));
        for (op, result) in [
            (
                "preimage-domain",
                map.clone().preimage_domain_pw_multi_aff(expression.clone()),
            ),
            (
                "preimage-range",
                map.preimage_range_pw_multi_aff(expression),
            ),
        ] {
            let mut args = stage2c_algebra_args(op, false, &[relation], None);
            args.push("{ [x] -> [(1 + 2x)] }".into());
            assert_eq!(
                stage2c_map_render(&result.unwrap()),
                run_oracle(&args),
                "{op}"
            );
        }
    });
}

#[test]
fn stage2c_map_hulls_make_joint_strides_explicit() {
    let left = Stage2Basic {
        div: &[&[0, 0, 0, 0, 0, 0], &[0, 0, 0, 0, 0, 0]],
        eq: &[&[0, -1, 0, 2, 4], &[0, 0, -1, 6, 2]],
        ..Stage2Basic::map(1, 1)
    };
    let right = Stage2Basic {
        eq: &[&[2, -1, 0, 2, 4], &[6, 0, -1, 6, 2]],
        ..left
    };
    Context::with(|ctx| {
        let map = Map::from_basic_map(left.basic_map(&ctx))
            .union(Map::from_basic_map(right.basic_map(&ctx)));
        let mut args = stage2c_args("union-hull", false, 2, false, left);
        right.args(&mut args);
        assert_eq!(
            stage2_map_result(&map.unwrap().affine_hull().unwrap()),
            run_oracle(&args)
        );
    });
}

fn stage2d_args(op: &str, ctx: &Context, is_set: bool, input: &[Stage2Basic<'_>]) -> Vec<String> {
    let mut args = vec![
        "STAGE2D".into(),
        op.into(),
        (ctx.pip_context() as u8).to_string(),
        u8::from(ctx.pip_symmetry()).to_string(),
        u8::from(is_set).to_string(),
        input.len().to_string(),
    ];
    for part in input {
        part.args(&mut args);
    }
    args
}

fn stage2d_part(
    args: &mut Vec<String>,
    local: &LocalSpace,
    constraints: &[Constraint],
    rational: bool,
) {
    let space = local.space();
    let (divs, _, definitions) = local_div_matrix_i64(local);
    let eq = constraints
        .iter()
        .filter(|c| c.kind() == ConstraintKind::Equality)
        .count();
    args.extend(
        [
            space.n_param(),
            space.dim(SpaceDim::In).unwrap_or(0),
            space
                .dim(if space.is_map() {
                    SpaceDim::Out
                } else {
                    SpaceDim::Set
                })
                .unwrap_or(0),
            divs,
            eq,
            constraints.len() - eq,
            usize::from(rational),
        ]
        .map(|n| n.to_string()),
    );
    args.extend(definitions.into_iter().flatten().map(|n| n.to_string()));
    for kind in [ConstraintKind::Equality, ConstraintKind::Inequality] {
        for row in constraints.iter().filter(|c| c.kind() == kind) {
            let coeff = row.coefficients();
            args.extend((0..coeff.len()).map(|i| coeff.element(i).to_i64().unwrap().to_string()));
        }
    }
}

fn stage2d_map(args: &mut Vec<String>, result: &Map) {
    args.push(result.n_basic_map().to_string());
    for part in result.basic_maps() {
        stage2d_part(
            args,
            part.local_space(),
            &part.constraints(),
            part.is_rational(),
        );
    }
}

fn stage2d_set(args: &mut Vec<String>, result: &Set) {
    args.push(result.n_basic_set().to_string());
    for part in result.basic_sets() {
        stage2d_part(
            args,
            part.local_space(),
            &part.constraints(),
            part.is_rational(),
        );
    }
}

fn stage2d_pip_maps() -> [Stage2Basic<'static>; 8] {
    let split = Stage2Basic {
        ineq: &[
            &[0, -1, 2, 3],
            &[0, 0, 1, 0],
            &[0, 0, 0, 1],
            &[5, 0, -1, 0],
            &[4, 0, 0, -1],
        ],
        ..Stage2Basic::map(1, 2)
    };
    let parallel = Stage2Basic {
        ineq: &[&[0, -1, 1], &[0, 1, 1], &[6, 0, -1]],
        ..Stage2Basic::map(1, 1)
    };
    let modulo = Stage2Basic {
        div: &[&[0, 0, 0, 0, 0]],
        eq: &[&[0, -1, 1, 5]],
        ineq: &[&[0, 0, 1, 0], &[4, 0, -1, 0]],
        ..Stage2Basic::map(1, 1)
    };
    let rational = Stage2Basic {
        rational: true,
        ineq: &[&[0, -1, 2], &[2, 1, -2]],
        ..Stage2Basic::map(1, 1)
    };
    let symmetric = Stage2Basic {
        ineq: &[&[0, -1, 0, 1], &[0, 0, -1, 1], &[6, 0, 0, -1]],
        ..Stage2Basic::map(2, 1)
    };
    let output_div = Stage2Basic {
        ineq: &[
            &[0, 1, -2, 0],
            &[1, -1, 2, 0],
            &[0, 0, 0, 1],
            &[2, 0, 0, -1],
        ],
        ..Stage2Basic::map(1, 2)
    };
    let output_mod_eq = Stage2Basic {
        eq: &[&[0, -1, 1, 5]],
        ineq: &[&[0, 0, 1, 0], &[4, 0, -1, 0]],
        ..Stage2Basic::map(1, 2)
    };
    let output_mod_ineq = Stage2Basic {
        div: &[&[6, 0, 1, 2, 0, 0]],
        ineq: &[
            &[-4, 1, 2, 0, -6],
            &[5, -1, -2, 0, 6],
            &[0, 0, 1, 0, 0],
            &[2, 0, -1, 0, 0],
            &[0, 0, 0, 1, 0],
            &[2, 0, 0, -1, 0],
        ],
        ..Stage2Basic::map(1, 2)
    };
    [
        split,
        parallel,
        modulo,
        rational,
        symmetric,
        output_div,
        output_mod_eq,
        output_mod_ineq,
    ]
}

#[test]
fn stage2d_parametric_lexopt_matches_c() {
    use isl::PipContext;

    let fixtures = stage2d_pip_maps();
    let split = fixtures[0];
    let domain = Stage2Basic {
        ineq: &[&[7, 1], &[25, -1]],
        ..Stage2Basic::map(0, 1)
    };
    for strategy in [PipContext::Gbr, PipContext::Lexmin] {
        for symmetry in [false, true] {
            let ctx = Context::with_options(
                isl::ContextOptions::default()
                    .with_pip_context(strategy)
                    .with_pip_symmetry(symmetry),
            );
            for fixture in fixtures {
                let basic = fixture.basic_map(&ctx);
                for maximize in [false, true] {
                    let (op, graph, pw) = if maximize {
                        (
                            "lexmax",
                            basic.clone().lexmax(),
                            basic.clone().lexmax_pw_multi_aff(),
                        )
                    } else {
                        (
                            "lexmin",
                            basic.clone().lexmin(),
                            basic.clone().lexmin_pw_multi_aff(),
                        )
                    };
                    let mut args = stage2d_args(op, &ctx, false, &[fixture]);
                    stage2d_map(&mut args, &graph.unwrap());
                    assert_eq!(run_oracle(&args), "1", "{op}, {strategy:?}, {symmetry}");
                    let mut args = stage2d_args(&format!("{op}-pw"), &ctx, false, &[fixture]);
                    stage2d_map(&mut args, &Map::from_pw_multi_aff(pw.unwrap()).unwrap());
                    assert_eq!(run_oracle(&args), "1", "{op}-pw, {strategy:?}, {symmetry}");
                }
            }
            for maximize in [false, true] {
                let basic = split.basic_map(&ctx);
                let dom = domain.basic_set(&ctx);
                let (graph, empty) = if maximize {
                    basic.partial_lexmax(dom)
                } else {
                    basic.partial_lexmin(dom)
                }
                .unwrap();
                let op = if maximize {
                    "partial-max"
                } else {
                    "partial-min"
                };
                let mut args = stage2d_args(op, &ctx, false, &[split]);
                args.push("1".into());
                domain.args(&mut args);
                stage2d_map(&mut args, &graph);
                stage2d_set(&mut args, &empty);
                assert_eq!(run_oracle(&args), "1\n1", "{op}, {strategy:?}, {symmetry}");
                let (pw, empty) = if maximize {
                    split
                        .basic_map(&ctx)
                        .partial_lexmax_pw_multi_aff(domain.basic_set(&ctx))
                } else {
                    split
                        .basic_map(&ctx)
                        .partial_lexmin_pw_multi_aff(domain.basic_set(&ctx))
                }
                .unwrap();
                let mut args = stage2d_args(&format!("{op}-pw"), &ctx, false, &[split]);
                args.push("1".into());
                domain.args(&mut args);
                stage2d_map(&mut args, &Map::from_pw_multi_aff(pw).unwrap());
                stage2d_set(&mut args, &empty);
                assert_eq!(
                    run_oracle(&args),
                    "1\n1",
                    "{op}-pw, {strategy:?}, {symmetry}"
                );
            }
        }
    }
}

#[test]
fn stage2d_difference_and_quantifiers_match_c() {
    let even = Stage2Basic {
        eq: &[&[0, -1, 2]],
        div: &[&[0, 0, 0, 0]],
        ..Stage2Basic::map(0, 1)
    };
    let lower = Stage2Basic {
        ineq: &[&[3, 1], &[1, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let upper = Stage2Basic {
        ineq: &[&[1, 1], &[3, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let multiple_unknowns = Stage2Basic {
        params: 2,
        div: &[&[0, 0, 0, 0, 0, 0, 0], &[0, 0, 0, 0, 0, 0, 0]],
        eq: &[&[0, 1, -1, 0, 0, 0]],
        ineq: &[
            &[0, 1, 0, 0, -2, -3],
            &[1, -1, 0, 0, 2, 3],
            &[0, 0, 0, 0, 1, 0],
            &[0, 0, 0, 0, 0, 1],
            &[0, 0, 0, 1, -1, -1],
        ],
        ..Stage2Basic::map(0, 1)
    };
    for strategy in [isl::PipContext::Gbr, isl::PipContext::Lexmin] {
        let ctx = Context::with_options(isl::ContextOptions::default().with_pip_context(strategy));
        let evens = Set::from_basic_set(even.basic_set(&ctx));
        let odd = evens.clone().complement();
        let mut args = stage2d_args("complement", &ctx, true, &[even]);
        stage2d_set(&mut args, &odd.clone().unwrap());
        assert_eq!(run_oracle(&args), "1");
        assert!(
            evens
                .clone()
                .union(odd.unwrap())
                .unwrap()
                .is_universe()
                .unwrap()
        );

        let overlapped = Set::from_basic_set(lower.basic_set(&ctx))
            .union(Set::from_basic_set(upper.basic_set(&ctx)));
        let difference = overlapped.clone().unwrap().subtract(evens);
        let mut args = stage2d_args("subtract", &ctx, true, &[lower, upper]);
        args.push("1".into());
        even.args(&mut args);
        stage2d_set(&mut args, &difference.unwrap());
        assert_eq!(run_oracle(&args), "1");

        let disjoint = overlapped.unwrap().make_disjoint();
        assert!(disjoint.clone().unwrap().is_disjoint());
        let parts = disjoint.clone().unwrap().basic_sets().collect::<Vec<_>>();
        for (i, part) in parts.iter().enumerate() {
            assert!(
                parts[..i]
                    .iter()
                    .all(|other| part.is_disjoint_from(other).unwrap())
            );
        }
        let mut args = stage2d_args("make-disjoint", &ctx, true, &[lower, upper]);
        stage2d_set(&mut args, &disjoint.unwrap());
        assert_eq!(run_oracle(&args), "1");

        for input in [even, multiple_unknowns] {
            let basic = input.basic_set(&ctx);
            let computed = basic.clone().compute_divs();
            assert!(computed.clone().unwrap().divs_known());
            for (op, output) in [
                ("compute", computed),
                ("align", Set::from_basic_set(basic.clone()).align_divs()),
                ("lift", Set::from_basic_set(basic).lift()),
            ] {
                let mut args = stage2d_args(op, &ctx, true, &[input]);
                stage2d_set(&mut args, &output.unwrap());
                assert_eq!(run_oracle(&args), "1", "{op}, {strategy:?}");
            }
        }
    }
}

fn stage2d_bools<const N: usize>(values: [bool; N]) -> String {
    values.map(|b| u8::from(b).to_string()).join("|")
}

#[test]
fn stage2d_semantic_predicates_and_deltas_match_c() {
    let ctx = Context::new();
    let translate = Stage2Basic {
        eq: &[&[-2, -1, 1]],
        ..Stage2Basic::map(1, 1)
    };
    let reflect = Stage2Basic {
        eq: &[&[0, 1, 1]],
        ..Stage2Basic::map(1, 1)
    };
    let diagonal = Stage2Basic {
        eq: &[&[0, -1, 1]],
        ..Stage2Basic::map(1, 1)
    };
    let band = Stage2Basic {
        ineq: &[&[0, -1, 1], &[3, 1, -1]],
        ..Stage2Basic::map(1, 1)
    };
    for inputs in [
        &[translate][..],
        &[translate, reflect][..],
        &[diagonal][..],
        &[band][..],
    ] {
        let a = inputs
            .iter()
            .map(|case| Map::from_basic_map(case.basic_map(&ctx)))
            .reduce(|a, b| a.union(b).unwrap())
            .unwrap();
        let b = Map::from_basic_map(band.basic_map(&ctx));
        let mut args = stage2d_args("predicates", &ctx, false, inputs);
        args.push("1".into());
        band.args(&mut args);
        let rust = stage2d_bools([
            a.is_subset(&b).unwrap(),
            a.is_strict_subset(&b).unwrap(),
            a.is_equal(&b).unwrap(),
            a.is_disjoint_from(&b).unwrap(),
            a.is_universe().unwrap(),
            a.is_single_valued().unwrap(),
            a.is_injective().unwrap(),
            a.is_bijective().unwrap(),
            a.is_identity().unwrap(),
            a.is_translation().unwrap(),
        ]);
        assert_eq!(rust, run_oracle(&args));
        let mut args = stage2d_args("deltas", &ctx, false, inputs);
        stage2d_set(&mut args, &a.clone().deltas().unwrap());
        assert_eq!(run_oracle(&args), "1");
        let mut args = stage2d_args("deltas-map", &ctx, false, inputs);
        stage2d_map(&mut args, &a.deltas_map().unwrap());
        assert_eq!(run_oracle(&args), "1");
    }
}

#[test]
fn stage2d_set_predicates_and_point_membership_match_c() {
    let ctx = Context::new();
    let even = Stage2Basic {
        eq: &[&[0, -1, 2]],
        div: &[&[0, 0, 0, 0]],
        ..Stage2Basic::map(0, 1)
    };
    let odd = Stage2Basic {
        eq: &[&[1, -1, 2]],
        ..even
    };
    let interval = Stage2Basic {
        ineq: &[&[0, 1], &[4, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let singleton = Stage2Basic {
        eq: &[&[-2, 1]],
        ..Stage2Basic::map(0, 1)
    };
    for inputs in [
        &[even][..],
        &[even, odd][..],
        &[interval][..],
        &[singleton][..],
    ] {
        let a = inputs
            .iter()
            .map(|case| Set::from_basic_set(case.basic_set(&ctx)))
            .reduce(|a, b| a.union(b).unwrap())
            .unwrap();
        let b = Set::from_basic_set(interval.basic_set(&ctx));
        let mut args = stage2d_args("predicates", &ctx, true, inputs);
        args.push("1".into());
        interval.args(&mut args);
        let rust = stage2d_bools([
            a.is_subset(&b).unwrap(),
            a.is_strict_subset(&b).unwrap(),
            a.is_equal(&b).unwrap(),
            a.is_disjoint_from(&b).unwrap(),
            a.is_universe().unwrap(),
            a.is_singleton().unwrap(),
            a.is_box().unwrap(),
        ]);
        assert_eq!(rust, run_oracle(&args));
        for x in [-3_i64, 0, 2, 5] {
            let mut args = stage2d_args("contains", &ctx, true, inputs);
            args.push(x.to_string());
            let point = Point::new(SetSpace::anonymous(&ctx, 0, 1), 1, ctx.int_vec([x]));
            assert_eq!(
                u8::from(a.contains_point(&point).unwrap()).to_string(),
                run_oracle(&args)
            );
        }
    }
}

fn stage2d_union_fixtures() -> [Stage2Basic<'static>; 2] {
    let first = Stage2Basic {
        params: 1,
        ineq: &[
            &[0, 1, 0, 0],
            &[0, -1, 2, 0],
            &[4, 0, -1, 0],
            &[0, 0, 0, 1],
            &[5, 0, 0, -1],
        ],
        ..Stage2Basic::map(0, 2)
    };
    let second = Stage2Basic {
        ineq: &[
            &[3, 1, 0, 0],
            &[1, -1, 0, 2],
            &[4, 0, 0, -1],
            &[0, 0, 1, 0],
            &[6, 0, -1, 0],
        ],
        ..first
    };
    [first, second]
}

#[test]
fn stage2d_set_union_optima_match_c() {
    let ctx = Context::new();
    let [first, second] = stage2d_union_fixtures();
    let domain = Stage2Basic {
        params: 1,
        ineq: &[&[5, 1], &[14, -1]],
        ..Stage2Basic::map(0, 0)
    };
    let set = Set::from_basic_set(first.basic_set(&ctx))
        .union(Set::from_basic_set(second.basic_set(&ctx)));
    let dom = Set::from_basic_set(domain.basic_set(&ctx)).params();
    for (op, graph) in [
        ("lexmin", set.clone().unwrap().lexmin().unwrap()),
        ("lexmax", set.clone().unwrap().lexmax().unwrap()),
        (
            "lexmin-pw",
            Set::from_pw_multi_aff(set.clone().unwrap().lexmin_pw_multi_aff().unwrap()).unwrap(),
        ),
        (
            "lexmax-pw",
            Set::from_pw_multi_aff(set.clone().unwrap().lexmax_pw_multi_aff().unwrap()).unwrap(),
        ),
    ] {
        let mut args = stage2d_args(op, &ctx, true, &[first, second]);
        stage2d_set(&mut args, &graph);
        assert_eq!(run_oracle(&args), "1");
    }
    for (op, (graph, empty)) in [
        (
            "partial-min",
            set.clone()
                .unwrap()
                .partial_lexmin(dom.clone().unwrap())
                .unwrap(),
        ),
        (
            "partial-max",
            set.clone()
                .unwrap()
                .partial_lexmax(dom.clone().unwrap())
                .unwrap(),
        ),
    ] {
        let mut args = stage2d_args(op, &ctx, true, &[first, second]);
        args.push("1".into());
        domain.args(&mut args);
        stage2d_set(&mut args, &graph);
        stage2d_set(&mut args, &empty);
        assert_eq!(run_oracle(&args), "1\n1");
    }
    for (op, graph) in [
        (
            "dim-min",
            Set::from_pw_aff(set.clone().unwrap().dim_min(1).unwrap()),
        ),
        (
            "dim-max",
            Set::from_pw_aff(set.unwrap().dim_max(1).unwrap()),
        ),
    ] {
        let mut args = stage2d_args(op, &ctx, true, &[first, second]);
        args.push("1".into());
        stage2d_set(&mut args, &graph.unwrap());
        assert_eq!(run_oracle(&args), "1");
    }
}

#[test]
fn stage2d_map_side_differences_and_dimension_optima_match_c() {
    let ctx = Context::new();
    let [first, second] = stage2d_union_fixtures();
    let map_a = Stage2Basic {
        inputs: 1,
        params: 0,
        ..first
    };
    let map_b = Stage2Basic {
        inputs: 1,
        params: 0,
        ..second
    };
    let map = Map::from_basic_map(map_a.basic_map(&ctx))
        .union(Map::from_basic_map(map_b.basic_map(&ctx)));
    let domain = Stage2Basic {
        ineq: &[&[5, 1], &[14, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let dom = Set::from_basic_set(domain.basic_set(&ctx));
    let range = Stage2Basic {
        ineq: &[&[-1, 1, 0], &[3, -1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    for (op, excluded, graph) in [
        (
            "subtract-domain",
            domain,
            map.clone().unwrap().subtract_domain(dom.clone()),
        ),
        (
            "subtract-range",
            range,
            map.clone()
                .unwrap()
                .subtract_range(Set::from_basic_set(range.basic_set(&ctx))),
        ),
    ] {
        let mut args = stage2d_args(op, &ctx, false, &[map_a, map_b]);
        args.push("1".into());
        excluded.args(&mut args);
        stage2d_map(&mut args, &graph.unwrap());
        assert_eq!(run_oracle(&args), "1");
    }
    for (op, graph) in [
        (
            "dim-min",
            Map::from_pw_aff(map.clone().unwrap().dim_min(1).unwrap()),
        ),
        (
            "dim-max",
            Map::from_pw_aff(map.unwrap().dim_max(1).unwrap()),
        ),
    ] {
        let mut args = stage2d_args(op, &ctx, false, &[map_a, map_b]);
        args.push("1".into());
        stage2d_map(&mut args, &graph.unwrap());
        assert_eq!(run_oracle(&args), "1");
    }
}

#[test]
fn stage2d_piecewise_equality_matches_c() {
    use isl::MultiPwAff;

    let ctx = Context::new();
    let space = MapSpace::anonymous(&ctx, 0, 1, 1);
    let local = LocalSpace::from(space.clone().domain().into_space());
    let linear = Aff::from_coefficients(local.clone(), 1, ctx.int_vec([1, 1]));
    let positive = Stage2Basic {
        ineq: &[&[0, 1]],
        ..Stage2Basic::map(0, 1)
    };
    let negative = Stage2Basic {
        ineq: &[&[-1, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let left = PwMultiAff::from_multi_aff(MultiAff::new(space.clone(), vec![linear.clone()]));
    let split = left
        .clone()
        .intersect_domain(Set::from_basic_set(positive.basic_set(&ctx)))
        .unwrap()
        .add_disjoint(
            left.clone()
                .intersect_domain(Set::from_basic_set(negative.basic_set(&ctx)))
                .unwrap(),
        );
    let unsplit_scalar = PwAff::from_aff(linear);
    let split_scalar = Map::from_pw_multi_aff(split.clone().unwrap())
        .unwrap()
        .dim_min(0);

    let c_left = "{ [x] -> [(1+x)] }";
    let c_right = "{ [x] -> [(1+x)] : x >= 0; [x] -> [(1+x)] : x < 0 }";
    for (kind, actual) in [
        (
            "scalar",
            unsplit_scalar.is_equal(split_scalar.clone().unwrap()),
        ),
        ("piecewise-multi", left.is_equal(split.unwrap())),
    ] {
        let args = ["STAGE2D-AFF-EQUAL", kind, c_left, c_right].map(str::to_owned);
        assert_eq!(u8::from(actual.unwrap()).to_string(), run_oracle(&args));
        assert!(actual.unwrap());
    }
    let a = MultiPwAff::new(space.clone(), vec![unsplit_scalar], None);
    let b = MultiPwAff::new(space.clone(), vec![split_scalar.unwrap()], None);
    let args = [
        "STAGE2D-AFF-EQUAL",
        "multi",
        "{ [x] -> [1+x] }",
        "{ [x] -> [(1+x : x >= 0; 1+x : x < 0)] }",
    ]
    .map(str::to_owned);
    assert_eq!(
        u8::from(a.is_equal(&b).unwrap()).to_string(),
        run_oracle(&args)
    );

    let nan = Aff::nan_on_domain(local);
    let scalar_nan = PwAff::from_aff(nan.clone());
    let multi_nan = PwMultiAff::from_multi_aff(MultiAff::new(space.clone(), vec![nan.clone()]));
    for (kind, actual) in [
        ("scalar", scalar_nan.is_equal(&scalar_nan)),
        ("piecewise-multi", multi_nan.is_equal(&multi_nan)),
    ] {
        let c_nan = "{ [x] -> [(NaN)] }";
        let args = ["STAGE2D-AFF-EQUAL", kind, c_nan, c_nan].map(str::to_owned);
        assert_eq!(u8::from(actual.unwrap()).to_string(), run_oracle(&args));
        assert!(!actual.unwrap());
    }
    let nan = MultiPwAff::new(space.clone(), vec![scalar_nan], None);
    let args = [
        "STAGE2D-AFF-EQUAL",
        "multi",
        "{ [x] -> [NaN] }",
        "{ [x] -> [NaN] }",
    ]
    .map(str::to_owned);
    assert_eq!(
        u8::from(nan.is_equal(&nan).unwrap()).to_string(),
        run_oracle(&args)
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| Map::from_pw_multi_aff(
            multi_nan
        )))
        .is_err()
    );
}

#[test]
fn stage2d_affine_composition_and_projection() {
    let ctx = Context::new();
    let input = MapSpace::anonymous(&ctx, 0, 1, 1);
    let local = LocalSpace::from(input.clone().domain().into_space());
    let div_local = local.clone().add_division(2, ctx.int_vec([0, 1]));
    let floor = Aff::from_coefficients(div_local, 1, ctx.int_vec([0, 0, 1]));
    let function = PwMultiAff::from_multi_aff(MultiAff::new(input.clone(), vec![floor]));
    let addition = Aff::from_coefficients(local.clone(), 1, ctx.int_vec([1, 2]));
    let inner = MultiAff::new(input.clone(), vec![addition.clone()]);
    let single = Aff::from_coefficients(local, 1, ctx.int_vec([0, 1]));
    let desired = PwMultiAff::from_multi_aff(MultiAff::new(input, vec![single]));
    assert!(
        function
            .clone()
            .pullback_multi_aff(inner)
            .unwrap()
            .is_equal(&desired)
            .unwrap()
    );
    assert!(
        function
            .substitute(0, &PwAff::from_aff(addition))
            .unwrap()
            .is_equal(&desired)
            .unwrap()
    );

    let limited = Stage2Basic {
        ineq: &[&[0, 0, 1], &[3, 0, -1]],
        eq: &[&[0, -1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    let map = MapSpace::anonymous(&ctx, 0, 2, 1);
    let local = LocalSpace::from(map.clone().domain().into_space());
    let zero = Aff::zero_on_domain(local);
    let expression = PwMultiAff::from_multi_aff(MultiAff::new(map, vec![zero]))
        .intersect_domain(Set::from_basic_set(limited.basic_set(&ctx)));
    let reduced = expression.unwrap().project_out(MapDim::In, 1, 1);
    let expected = Stage2Basic {
        eq: &[&[0, 1, 0], &[0, 0, 1]],
        ..Stage2Basic::map(1, 1)
    };
    assert!(
        Map::from_pw_multi_aff(reduced.unwrap())
            .unwrap()
            .is_equal(Map::from_basic_map(expected.basic_map(&ctx)))
            .unwrap()
    );
}

#[test]
fn stage2d_projected_divisions_and_parameter_compression_match_c() {
    let original = Stage2Basic {
        params: 2,
        eq: &[&[0, 1, -1, 0, 0, 0], &[0, 0, 0, -1, 2, 3]],
        ineq: &[
            &[0, 0, 0, 0, 1, 0],
            &[0, 0, 0, 0, 0, 1],
            &[0, 1, 0, 0, -1, -1],
        ],
        ..Stage2Basic::map(0, 3)
    };
    for strategy in [isl::PipContext::Gbr, isl::PipContext::Lexmin] {
        let ctx = Context::with_options(isl::ContextOptions::default().with_pip_context(strategy));
        let projected = original.basic_set(&ctx).project_out(SetDim::Set, 1, 2);
        let known = projected.unwrap().compute_divs();
        assert!(known.clone().unwrap().divs_known());
        let mut args = stage2d_args("project-compute", &ctx, true, &[original]);
        args.extend(["1".to_owned(), "2".to_owned()]);
        stage2d_set(&mut args, &known.clone().unwrap());
        assert_eq!(run_oracle(&args), "1", "{strategy:?}");
        let lifted = known.unwrap().lift();
        assert_eq!(
            lifted.clone().unwrap().space().tuple_name(SpaceTuple::Set),
            Some("lifted")
        );
        assert!(
            lifted
                .unwrap()
                .basic_sets()
                .all(|part| part.local_space().n_div() == 0)
        );
    }
}

#[test]
fn stage2d_small_parametric_integer_programs_match_c() {
    let mut state: u64 = 0x4031_ada1_db52_5270;
    let mut coefficient = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        i64::try_from((state >> 33) % 13).unwrap() - 6
    };
    for strategy in [isl::PipContext::Gbr, isl::PipContext::Lexmin] {
        let ctx = Context::with_options(isl::ContextOptions::default().with_pip_context(strategy));
        for _ in 0..24 {
            let mut rows = vec![
                [4, 1, 0, 0],
                [5, -1, 0, 0],
                [0, 0, 1, 0],
                [4, 0, -1, 0],
                [0, 0, 0, 1],
                [6, 0, 0, -1],
            ];
            for _ in 0..3 {
                rows.push([coefficient(), coefficient(), coefficient(), coefficient()]);
            }
            let bounds = rows.iter().map(<[i64; 4]>::as_slice).collect::<Vec<_>>();
            let fixture = Stage2Basic {
                ineq: &bounds,
                ..Stage2Basic::map(1, 2)
            };
            let map = fixture.basic_map(&ctx);
            for (op, optimum) in [("lexmin", map.clone().lexmin()), ("lexmax", map.lexmax())] {
                let mut args = stage2d_args(op, &ctx, false, &[fixture]);
                stage2d_map(&mut args, &optimum.unwrap());
                assert_eq!(run_oracle(&args), "1", "{op}, {strategy:?}, {rows:?}");
            }
        }
    }
}

#[test]
fn stage2d_basic_set_partial_optima_match_c() {
    let fixture = Stage2Basic {
        params: 2,
        ineq: &[&[0, -1, 0, 1], &[0, 0, -1, 1], &[6, 0, 0, -1]],
        ..Stage2Basic::map(0, 1)
    };
    let context = Stage2Basic {
        params: 2,
        ineq: &[&[3, 1, 0], &[12, -1, 0], &[3, 0, 1], &[12, 0, -1]],
        ..Stage2Basic::map(0, 0)
    };
    let ctx = Context::new();
    let basic = fixture.basic_set(&ctx);
    for (op, optimum) in [
        ("lexmin", basic.clone().lexmin()),
        ("lexmax", basic.clone().lexmax()),
    ] {
        let mut args = stage2d_args(op, &ctx, true, &[fixture]);
        stage2d_set(&mut args, &optimum.unwrap());
        assert_eq!(run_oracle(&args), "1");
    }
    let parameters = context.basic_set(&ctx).params();
    for (op, (pma, remainder)) in [
        (
            "partial-min-pw",
            basic
                .clone()
                .partial_lexmin_pw_multi_aff(parameters.clone().unwrap())
                .unwrap(),
        ),
        (
            "partial-max-pw",
            basic
                .partial_lexmax_pw_multi_aff(parameters.unwrap())
                .unwrap(),
        ),
    ] {
        let mut args = stage2d_args(op, &ctx, true, &[fixture]);
        args.push("1".into());
        context.args(&mut args);
        stage2d_set(&mut args, &Set::from_pw_multi_aff(pma).unwrap());
        stage2d_set(&mut args, &remainder);
        assert_eq!(run_oracle(&args), "1\n1");
        assert!(!remainder.is_empty().unwrap());
    }
}

#[test]
fn stage2d_nonparametric_optimum_rows_match_c() {
    let ctx = Context::new();
    let fixture = Stage2Basic {
        ineq: &[&[4, 3], &[16, -3]],
        ..Stage2Basic::map(0, 1)
    };
    let basic = fixture.basic_set(&ctx);
    for (op, optimum) in [
        ("lexmin", basic.clone().lexmin()),
        ("lexmax", basic.lexmax()),
    ] {
        let mut args = stage2d_args(op, &ctx, true, &[fixture]);
        args.push("structure".into());
        assert_eq!(stage2c_set_render(&optimum.unwrap()), run_oracle(&args));
    }
}

#[test]
fn stage2d_parametric_split_rows_match_c() {
    let ctx = Context::with_options(isl::ContextOptions::default().with_pip_symmetry(false));
    let fixture = stage2d_pip_maps()[0];
    let result = fixture.basic_map(&ctx).lexmin();
    let mut args = stage2d_args("lexmin", &ctx, false, &[fixture]);
    args.push("structure".into());
    assert_eq!(stage2c_map_render(&result.unwrap()), run_oracle(&args));
}

fn stage2e_args(operation: &str, set: bool, operands: &[&str]) -> Vec<String> {
    ["STAGE2E", operation, if set { "1" } else { "0" }]
        .into_iter()
        .chain(operands.iter().copied())
        .map(str::to_owned)
        .collect()
}

fn stage2e_check_set(operation: &str, operands: &[&str], actual: &Set) {
    let mut args = stage2e_args(operation, true, operands);
    stage2d_set(&mut args, actual);
    assert_eq!(run_oracle(&args), "1", "{operation}: {operands:?}");
}

fn stage2e_check_map(operation: &str, operands: &[&str], actual: &Map) {
    let mut args = stage2e_args(operation, false, operands);
    stage2d_map(&mut args, actual);
    assert_eq!(run_oracle(&args), "1", "{operation}: {operands:?}");
}

#[test]
fn stage2e_hulls_keep_input_directions_and_distinguish_shifted_bounds() {
    let ctx = Context::new();
    let a = Stage2Basic {
        ineq: &[&[-1, 1, 0], &[-1, 0, 1]],
        ..Stage2Basic::map(0, 2)
    };
    let b = Stage2Basic {
        eq: &[&[-2, 0, 1]],
        ineq: &[&[-3, 1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    let set = Set::from_basic_set(a.basic_set(&ctx)).add_basic_set(b.basic_set(&ctx));
    let text = "{ [x,y] : x >= 1 and y >= 1; [x,2] : x >= 3 }";
    let map_a = Stage2Basic {
        inputs: 1,
        outputs: 1,
        ..a
    };
    let map_b = Stage2Basic {
        inputs: 1,
        outputs: 1,
        ..b
    };
    let map = Map::from_basic_map(map_a.basic_map(&ctx)).add_basic_map(map_b.basic_map(&ctx));
    let map_text = "{ [x] -> [y] : x >= 1 and y >= 1; [x] -> [2] : x >= 3 }";
    for (op, set_hull, map_hull) in [
        (
            "hull-shifted",
            set.clone().simple_hull(),
            map.clone().simple_hull(),
        ),
        (
            "hull-unshifted",
            set.clone().unshifted_simple_hull(),
            map.clone().unshifted_simple_hull(),
        ),
        (
            "hull-plain",
            set.plain_unshifted_simple_hull(),
            map.plain_unshifted_simple_hull(),
        ),
    ] {
        stage2e_check_set(op, &[text], &Set::from_basic_set(set_hull.unwrap()));
        stage2e_check_map(op, &[map_text], &Map::from_basic_map(map_hull.unwrap()));
    }
}

#[test]
fn stage2e_simple_hull_and_gist_preserve_required_strides() {
    let ctx = Context::new();
    let stride = |divisor: i64, offset: i64| {
        let div = &[&[divisor, -offset, 1, 0][..]];
        let eq = &[&[-offset, 1, -divisor][..]];
        Stage2Basic {
            div,
            eq,
            ..Stage2Basic::map(0, 1)
        }
        .basic_set(&ctx)
    };
    for divisor in [2, 4] {
        let subject = stride(12, 0);
        let context = stride(divisor, 0);
        let result = Set::from_basic_set(subject.gist(context).unwrap());
        let text = format!("{{ [x] : x mod {divisor} = 0 }}");
        stage2e_check_set("gist-basic", &["{ [x] : x mod 12 = 0 }", &text], &result);
    }
    let set = Set::from_basic_set(stride(4, 0)).add_basic_set(stride(4, 2));
    for (op, hull) in [
        ("hull-shifted", set.clone().simple_hull()),
        ("hull-unshifted", set.clone().unshifted_simple_hull()),
        ("hull-plain", set.plain_unshifted_simple_hull()),
    ] {
        stage2e_check_set(
            op,
            &["{ [x] : x mod 4 = 0; [x] : x mod 4 = 2 }"],
            &Set::from_basic_set(hull.unwrap()),
        );
    }
}

#[test]
fn stage2e_gist_compresses_equalities_and_uses_union_context_bounds() {
    let ctx = Context::new();
    let subject = Stage2Basic {
        ineq: &[&[1, 0, 1], &[-2, 1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    let context = Stage2Basic {
        eq: &[&[0, 2, -1]],
        ineq: &[&[0, 1, 0]],
        ..Stage2Basic::map(0, 2)
    };
    stage2e_check_set(
        "gist-basic",
        &[
            "{ [x,y] : y >= -1 and x >= 2 }",
            "{ [x,y] : y = 2x and x >= 0 }",
        ],
        &Set::from_basic_set(
            subject
                .basic_set(&ctx)
                .gist(context.basic_set(&ctx))
                .unwrap(),
        ),
    );
    let left = Stage2Basic {
        ineq: &[&[0, 1, 0], &[-1, 0, 1]],
        ..Stage2Basic::map(0, 2)
    };
    let right = Stage2Basic {
        ineq: &[&[-1, 1, 0], &[-1, 0, -1]],
        ..Stage2Basic::map(0, 2)
    };
    let context = Set::from_basic_set(left.basic_set(&ctx)).add_basic_set(right.basic_set(&ctx));
    let subject = Set::from_basic_set(subject.basic_set(&ctx));
    let operands = [
        "{ [x,y] : y >= -1 and x >= 2 }",
        "{ [x,y] : x >= 0 and y >= 1; [x,y] : x >= 1 and y <= -1 }",
    ];
    stage2e_check_set(
        "gist-union",
        &operands,
        &subject.clone().gist(context.clone()).unwrap(),
    );
    stage2e_check_set(
        "gist-plain",
        &operands,
        &subject.plain_gist(context).unwrap(),
    );
}

#[test]
fn stage2e_map_gist_contexts_align_and_keep_the_other_tuple() {
    let ctx = Context::new();
    let map = Stage2Basic {
        params: 1,
        ineq: &[&[0, 1, 0, 0], &[0, 0, 1, 0], &[0, 0, 0, 1], &[0, 0, -1, 1]],
        ..Stage2Basic::map(1, 1)
    };
    let local = map.local(ctx.map_space(1, 1, 1).into_space().set_dim_name(
        SpaceDim::Param,
        0,
        "p0",
    ));
    let map = Map::from_basic_map(BasicMap::from_constraints(
        local.clone(),
        map.constraints(&local),
    ));
    let side = Stage2Basic {
        params: 1,
        ineq: &[&[0, 0, 1]],
        ..Stage2Basic::map(0, 1)
    };
    let local = side.local(
        ctx.set_space(1, 1)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "p0"),
    );
    let side = Set::from_basic_set(BasicSet::from_constraints(
        local.clone(),
        side.constraints(&local),
    ));
    let params = Set::from_basic_set(BasicSet::from_constraints(
        LocalSpace::from(map.space().clone().params()),
        vec![Constraint::inequality(
            LocalSpace::from(map.space().clone().params()),
            ctx.int_vec([0, 1]),
        )],
    ));
    let source = "[p0] -> { [x] -> [y] : p0 >= 0 and x >= 0 and y >= 0 and y >= x }";
    for (op, result, context) in [
        (
            "gist-domain",
            map.clone().gist_domain(side.clone()),
            "[p0] -> { [x] : x >= 0 }",
        ),
        (
            "gist-range",
            map.clone().gist_range(side),
            "[p0] -> { [y] : y >= 0 }",
        ),
        (
            "gist-params",
            map.gist_params(params),
            "[p0] -> { : p0 >= 0 }",
        ),
    ] {
        stage2e_check_map(op, &[source, context], &result.unwrap());
    }
}

#[test]
fn stage2e_piecewise_arithmetic_and_comparisons_match_c() {
    let ctx = Context::new();
    let local = LocalSpace::from(ctx.set_space(0, 1));
    let x = Aff::var_on_domain(local.clone(), SetDim::Set, 0);
    let left_domain = Set::from_basic_set(
        Stage2Basic {
            ineq: &[&[0, 1], &[6, -1]],
            ..Stage2Basic::map(0, 1)
        }
        .basic_set(&ctx),
    );
    let right_domain = Set::from_basic_set(
        Stage2Basic {
            ineq: &[&[-2, 1], &[8, -1]],
            ..Stage2Basic::map(0, 1)
        }
        .basic_set(&ctx),
    );
    let left = PwAff::from_piece(
        left_domain.clone(),
        x.clone().scale_val(2).add_constant_val(1),
    );
    let right = PwAff::from_piece(right_domain, x.clone().neg().add_constant_val(10));
    let operands = [
        "{ [x] -> [(2x+1)] : 0 <= x <= 6 }",
        "{ [x] -> [(10-x)] : 2 <= x <= 8 }",
    ];
    for (op, value) in [
        ("pw-add", left.clone().unwrap().add(right.clone().unwrap())),
        ("pw-sub", left.clone().unwrap().sub(right.clone().unwrap())),
        ("pw-min", left.clone().unwrap().min(right.clone().unwrap())),
        ("pw-max", left.clone().unwrap().max(right.clone().unwrap())),
        (
            "pw-union-add",
            left.clone().unwrap().union_add(right.clone().unwrap()),
        ),
        ("pw-mod", left.clone().unwrap().mod_val(3)),
    ] {
        stage2e_check_map(op, &operands, &Map::from_pw_aff(value.unwrap()).unwrap());
    }
    stage2e_check_map(
        "pw-compare",
        &operands,
        &left
            .clone()
            .unwrap()
            .lt_map(right.clone().unwrap())
            .unwrap(),
    );
    let rational = PwAff::from_aff(x.clone().scale_down_val(2));
    let zero = PwAff::from_aff(Aff::zero_on_domain(local));
    stage2e_check_map(
        "pw-compare",
        &["{ [x] -> [(0)] }", "{ [y] -> [(y/2)] }"],
        &zero.lt_map(rational).unwrap(),
    );
    let fractional = PwAff::from_aff(x.clone().add_constant_val(1).scale_down_val(2));
    stage2e_check_set(
        "pw-pos-set",
        &["{ [x] -> [((x+1)/2)] }", "{ [x] -> [(0)] }"],
        &fractional.pos_set().unwrap(),
    );
    let condition = left_domain.indicator_function();
    stage2e_check_map(
        "indicator",
        &["{ [x] : 0 <= x <= 6 }"],
        &Map::from_pw_aff(condition.clone().unwrap()).unwrap(),
    );
    let value = condition.unwrap().cond(left.unwrap(), right.unwrap());
    stage2e_check_map(
        "pw-cond",
        &[
            "{ [x] -> [(1)] : 0 <= x <= 6; [x] -> [(0)] : x < 0 or x > 6 }",
            operands[0],
            operands[1],
        ],
        &Map::from_pw_aff(value.unwrap()).unwrap(),
    );
    let a = PwAff::from_aff(x.add_constant_val(1).scale_down_val(3));
    for (op, value) in [("pw-floor", a.clone().floor()), ("pw-ceil", a.ceil())] {
        stage2e_check_map(
            op,
            &["{ [x] -> [((x+1)/3)] }", operands[1]],
            &Map::from_pw_aff(value.unwrap()).unwrap(),
        );
    }
}

#[test]
fn stage2e_multi_piecewise_conversion_preimages_and_bounds_match_c() {
    let ctx = Context::new();
    let local = LocalSpace::from(ctx.set_space(0, 1));
    let x = Aff::var_on_domain(local, SetDim::Set, 0);
    let mapping = MultiAff::new(
        MapSpace::anonymous(&ctx, 0, 1, 1),
        vec![x.clone().scale_val(2).add_constant_val(1)],
    );
    let mapping = isl::MultiPwAff::from_multi_aff(mapping);
    let converted = PwMultiAff::from_multi_pw_aff(mapping.clone());
    let mapping = isl::MultiPwAff::from_pw_multi_aff(converted.unwrap());
    let text = "{ [x] -> [(2x+1)] }";
    stage2e_check_map(
        "mpa-convert",
        &[text],
        &Map::from_multi_pw_aff(mapping.clone().unwrap()).unwrap(),
    );
    let set = Set::from_basic_set(
        Stage2Basic {
            ineq: &[&[-1, 1], &[7, -1]],
            ..Stage2Basic::map(0, 1)
        }
        .basic_set(&ctx),
    );
    stage2e_check_set(
        "mpa-preimage",
        &[text, "{ [x] : 1 <= x <= 7 }"],
        &set.preimage_multi_pw_aff(mapping.clone().unwrap()).unwrap(),
    );
    let map = Map::universe(MapSpace::anonymous(&ctx, 0, 1, 1));
    stage2e_check_map(
        "mpa-upper",
        &[text, "{ [x] -> [y] }"],
        &map.clone()
            .upper_bound_multi_pw_aff(mapping.clone().unwrap())
            .unwrap(),
    );
    stage2e_check_map(
        "mpa-lower",
        &[text, "{ [x] -> [y] }"],
        &map.lower_bound_multi_pw_aff(mapping.unwrap()).unwrap(),
    );
}

#[test]
fn stage2e_union_composition_and_predicates_match_c() {
    let ctx = Context::new();
    let a = Stage2Basic {
        eq: &[&[1, 1, -1]],
        ..Stage2Basic::map(1, 1)
    };
    let b_data = Stage2Basic {
        eq: &[&[0, 2, -1]],
        ..Stage2Basic::map(1, 1)
    };
    let a = UnionMap::from_basic_map(a.basic_map(&ctx));
    let b = UnionMap::from_basic_map(b_data.basic_map(&ctx));
    let text = ["{ [x] -> [x+1] }", "{ [x] -> [2x] }"];
    for (op, result) in [
        ("union-compose", a.clone().apply_range(b.clone())),
        ("union-add", a.clone().union(b.clone())),
        ("union-intersect", a.clone().intersect(b.clone())),
        ("union-subtract", a.clone().subtract(b.clone())),
        ("union-gist", a.clone().gist(b.clone())),
    ] {
        stage2e_check_map(op, &text, &result.unwrap().as_map().unwrap());
    }
    let local = LocalSpace::from(ctx.map_space(0, 1, 1).set_range_tuple_name("other"));
    let different_target = Map::from_basic_map(BasicMap::from_constraints(
        local.clone(),
        b_data.constraints(&local),
    ));
    let both = a.clone().add_map(different_target);
    assert!(!both.is_single_valued().unwrap());
    let oracle = stage2e_args(
        "union-predicates",
        false,
        &["{ [x] -> [x+1]; [x] -> other[2x] }", text[0]],
    );
    assert_eq!(
        run_oracle(&oracle),
        format!(
            "{}|{}|{}",
            u8::from(both.is_subset(&a).unwrap()),
            u8::from(both.is_equal(&a).unwrap()),
            u8::from(both.is_single_valued().unwrap())
        ),
    );
}

#[test]
fn stage2e_integer_gist_tightens_compressed_rows_and_removes_integer_redundancy() {
    let ctx = Context::new();
    for (source, context_text, row, equality, context_rows) in [
        (
            "{ [x,y] : x >= -1 }",
            "{ [x,y] : x = 2y and y <= 10 }",
            [1, 1, 0],
            &[&[0, 1, -2][..]][..],
            &[&[10, 0, -1][..]][..],
        ),
        (
            "{ [x,y] : x >= 0 }",
            "{ [x,y] : 0 <= x+2y and 2y <= x+2 }",
            [0, 1, 0],
            &[][..],
            &[&[0, 1, 2][..], &[2, 1, -2][..]][..],
        ),
    ] {
        let subject = Stage2Basic {
            ineq: &[&row],
            ..Stage2Basic::map(0, 2)
        }
        .basic_set(&ctx);
        let context = Stage2Basic {
            eq: equality,
            ineq: context_rows,
            ..Stage2Basic::map(0, 2)
        }
        .basic_set(&ctx);
        let result = Set::from_basic_set(subject.gist(context).unwrap());
        stage2e_check_set("gist-basic", &[source, context_text], &result);
    }
}

#[test]
fn stage2e_union_expression_conversions_and_optima_match_c() {
    let ctx = Context::new();
    let space = MapSpace::anonymous(&ctx, 0, 1, 2);
    let local = LocalSpace::from(ctx.set_space(0, 1));
    let x = Aff::var_on_domain(local, SetDim::Set, 0);
    let left = MultiAff::new(space.clone(), vec![x.clone(), x.clone().neg()]);
    let right = MultiAff::new(
        space,
        vec![x.clone().scale_val(3), x.clone().add_constant_val(1)],
    );
    let left_text = "{ [x] -> [(x),(-x)] }";
    let right_text = "{ [x] -> [(3x),(x+1)] }";
    let a = UnionPwMultiAff::from_multi_aff(left.clone());
    let b = UnionPwMultiAff::from_multi_aff(right);
    stage2e_check_map(
        "upma-add",
        &[left_text, right_text],
        &UnionMap::from_union_pw_multi_aff(a.clone().unwrap().add(b.unwrap()).unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );
    let value = isl::MultiUnionPwAff::from_union_pw_multi_aff(a.unwrap());
    stage2e_check_map(
        "mupa-graph",
        &["[{ [x] -> [(x)] }, { [x] -> [(-x)] }]"],
        &UnionMap::from_multi_union_pw_aff(value.clone().unwrap().unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );
    let domain = UnionSet::from_basic_set(
        Stage2Basic {
            ineq: &[&[2, 1], &[5, -1]],
            ..Stage2Basic::map(0, 1)
        }
        .basic_set(&ctx),
    );
    let args = stage2e_args(
        "mupa-opt",
        false,
        &[
            "{ [x] : -2 <= x <= 5 }",
            "[{ [x] -> [(x)] }, { [x] -> [(-x)] }]",
        ],
    );
    let min = domain.min_multi_union_pw_aff(&value.clone().unwrap().unwrap());
    let max = domain.max_multi_union_pw_aff(&value.unwrap().unwrap());
    assert_eq!(
        run_oracle(&args),
        format!(
            "{},{}|{},{}",
            min.clone().unwrap().at(0).to_i64().unwrap(),
            max.clone().unwrap().at(0).to_i64().unwrap(),
            min.unwrap().at(1).to_i64().unwrap(),
            max.unwrap().at(1).to_i64().unwrap()
        )
    );
    stage2e_check_map(
        "upa-add",
        &["{ [x] -> [(x)] }", "{ [x] -> [(x+1)] }"],
        &UnionMap::from_union_pw_aff(
            UnionPwAff::from_aff(x.clone())
                .unwrap()
                .add(UnionPwAff::from_aff(x.add_constant_val(1)).unwrap())
                .unwrap(),
        )
        .unwrap()
        .as_map()
        .unwrap(),
    );
}

#[test]
fn stage2e_union_lexopt_preimages_and_deltas_match_c() {
    let ctx = Context::new();
    let map = Stage2Basic {
        ineq: &[&[0, -1, 1], &[3, 1, -1]],
        ..Stage2Basic::map(1, 1)
    };
    let union = UnionMap::from_basic_map(map.basic_map(&ctx));
    let text = "{ [x] -> [y] : x <= y <= x+3 }";
    for (op, result) in [
        ("union-lexmin", union.clone().lexmin()),
        ("union-lexmax", union.clone().lexmax()),
    ] {
        stage2e_check_map(op, &[text, "{ }"], &result.unwrap().as_map().unwrap());
    }
    stage2e_check_set(
        "union-deltas",
        &[text, "{ }"],
        &union.clone().deltas().unwrap().as_set().unwrap(),
    );
    let local = LocalSpace::from(ctx.set_space(0, 1));
    let value = Aff::var_on_domain(local, SetDim::Set, 0).scale_val(2);
    let multi = UnionPwMultiAff::from_aff(value);
    stage2e_check_map(
        "union-preimage",
        &[text, "{ }", "{ [x] -> [(2x)] }"],
        &union
            .preimage_domain_union_pw_multi_aff(multi.unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );
}

#[test]
fn stage2e_affine_gist_and_piecewise_pullbacks_match_c() {
    let ctx = Context::new();
    let local = LocalSpace::from(ctx.set_space(0, 1));
    let x = Aff::var_on_domain(local, SetDim::Set, 0);
    let value = PwAff::from_aff(x.clone().scale_down_val(3).floor());
    let domain = Set::from_basic_set(
        Stage2Basic {
            eq: &[&[-7, 1]],
            ..Stage2Basic::map(0, 1)
        }
        .basic_set(&ctx),
    );
    stage2e_check_map(
        "pw-gist",
        &["{ [x] -> [(floor(x/3))] }", "{ [x] -> [(0)] }", "{ [7] }"],
        &Map::from_pw_aff(value.clone().gist(domain).unwrap()).unwrap(),
    );
    let inner = PwMultiAff::from_pw_aff(PwAff::from_aff(x.scale_val(2).add_constant_val(1)));
    stage2e_check_map(
        "pw-pullback",
        &[
            "{ [x] -> [(floor(x/3))] }",
            "{ [x] -> [(0)] }",
            "{ [x] -> [(2x+1)] }",
        ],
        &Map::from_pw_aff(value.pullback_pw_multi_aff(inner).unwrap()).unwrap(),
    );
}

#[test]
fn stage2e_union_set_operations_match_c() {
    let ctx = Context::new();
    let interval = |lo: i64, hi: i64| {
        let lower = [-lo, 1];
        let upper = [hi, -1];
        UnionSet::from_basic_set(
            Stage2Basic {
                ineq: &[&lower, &upper],
                ..Stage2Basic::map(0, 1)
            }
            .basic_set(&ctx),
        )
    };
    let left = interval(0_i64, 5);
    let right = interval(3_i64, 9);
    let text = ["{ [x] : 0 <= x <= 5 }", "{ [x] : 3 <= x <= 9 }"];
    for (op, actual) in [
        ("union-add", left.clone().union(right.clone())),
        ("union-intersect", left.clone().intersect(right.clone())),
        ("union-subtract", left.clone().subtract(right.clone())),
        ("union-gist", left.gist(right)),
    ] {
        stage2e_check_set(op, &text, &actual.unwrap().as_set().unwrap());
    }
}

#[test]
fn stage2e_zero_output_conversion_retains_the_explicit_domain() {
    let ctx = Context::new();
    let domain = Set::from_basic_set(
        Stage2Basic {
            ineq: &[&[-3, 1], &[6, -1]],
            ..Stage2Basic::map(0, 1)
        }
        .basic_set(&ctx),
    );
    let space = MapSpace::anonymous(&ctx, 0, 1, 0);
    let value = isl::MultiPwAff::new(space, Vec::new(), Some(domain.clone()));
    let common = PwMultiAff::from_multi_pw_aff(value);
    assert!(
        common
            .clone()
            .unwrap()
            .domain()
            .unwrap()
            .is_equal(&domain)
            .unwrap()
    );
    let separate = isl::MultiPwAff::from_pw_multi_aff(common.unwrap());
    assert!(
        separate
            .clone()
            .unwrap()
            .domain()
            .unwrap()
            .is_equal(&domain)
            .unwrap()
    );
    let union = isl::MultiUnionPwAff::from_multi_pw_aff(separate.unwrap());
    let union_domain = UnionSet::from_set(domain);
    assert!(
        union
            .clone()
            .unwrap()
            .domain()
            .unwrap()
            .is_equal(&union_domain)
            .unwrap()
    );
    let restored = UnionPwMultiAff::from_multi_union_pw_aff(union.clone().unwrap());
    assert!(
        restored
            .unwrap()
            .domain()
            .unwrap()
            .is_equal(&union_domain)
            .unwrap()
    );
    stage2e_check_map(
        "mupa-graph",
        &["([] : { [x] : 3 <= x <= 6 })"],
        &UnionMap::from_multi_union_pw_aff(union.unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );
}

#[test]
fn stage2e_set_bounds_apply_parameter_expressions() {
    let ctx = Context::new();
    let space = ctx
        .set_space(1, 1)
        .into_space()
        .set_dim_name(SpaceDim::Param, 0, "p");
    let local = LocalSpace::from(space.clone().params());
    let bound = Aff::var_on_domain(local, SetDim::Param, 0).scale_down_val(2);
    let value = isl::MultiPwAff::new_in_space(space.clone(), vec![PwAff::from_aff(bound)], None);
    let set = Set::universe(SetSpace::try_from_space(space).unwrap());
    for (op, result) in [
        (
            "mpa-lower",
            set.clone().lower_bound_multi_pw_aff(value.clone()),
        ),
        ("mpa-upper", set.upper_bound_multi_pw_aff(value)),
    ] {
        stage2e_check_set(
            op,
            &["[p] -> { [(p/2)] }", "[p] -> { [x] }"],
            &result.unwrap(),
        );
    }
}

#[test]
fn stage2e_union_map_comparison_at_affine_tuples_matches_c() {
    let ctx = Context::new();
    let space = MapSpace::anonymous(&ctx, 0, 1, 1);
    let relation = UnionMap::from_map(Map::universe(space.clone()));
    let mapping = isl::MultiUnionPwAff::from_multi_aff(MultiAff::identity(space));
    let operands = ["{ [x] -> [y] }", "{ }", "[{ [x] -> [(x)] }]"];
    for (op, result) in [
        (
            "union-eq-at",
            relation
                .clone()
                .eq_at_multi_union_pw_aff(mapping.clone().unwrap()),
        ),
        (
            "union-lex-at",
            relation.lex_lt_at_multi_union_pw_aff(mapping.unwrap()),
        ),
    ] {
        stage2e_check_map(op, &operands, &result.unwrap().as_map().unwrap());
    }
}

fn stage3a_args(op: &str, is_set: bool, text: &str) -> Vec<String> {
    ["STAGE3A", op, if is_set { "1" } else { "0" }, text]
        .into_iter()
        .map(str::to_owned)
        .collect()
}

fn stage3a_input(
    ctx: &Context,
    args: &[String],
    is_set: bool,
) -> (Space, Vec<BasicMap>, Vec<BasicSet>) {
    stage3_relation_rows(ctx, &run_oracle(args), is_set, None)
}

fn stage3_relation_rows(
    ctx: &Context,
    output: &str,
    is_set: bool,
    space: Option<Space>,
) -> (Space, Vec<BasicMap>, Vec<BasicSet>) {
    let mut tokens = output
        .split_whitespace()
        .map(|token| token.parse::<i64>().unwrap());
    let [params, inputs, outputs, n] =
        std::array::from_fn(|_| usize::try_from(tokens.next().unwrap()).unwrap());
    let space = space.unwrap_or_else(|| {
        if is_set {
            ctx.set_space(params, outputs).into_space()
        } else {
            ctx.map_space(params, inputs, outputs).into_space()
        }
    });
    let mut maps = Vec::new();
    let mut sets = Vec::new();
    for _ in 0..n {
        let [divs, equalities, inequalities, rational] =
            std::array::from_fn(|_| usize::try_from(tokens.next().unwrap()).unwrap());
        let width = 1 + params + inputs + outputs + divs;
        let mut rows = |count, width| {
            (0..count)
                .map(|_| tokens.by_ref().take(width).collect::<Vec<_>>())
                .collect::<Vec<_>>()
        };
        let div = rows(divs, width + 1);
        let eq = rows(equalities, width);
        let ineq = rows(inequalities, width);
        let div: Vec<_> = div.iter().map(Vec::as_slice).collect();
        let eq: Vec<_> = eq.iter().map(Vec::as_slice).collect();
        let ineq: Vec<_> = ineq.iter().map(Vec::as_slice).collect();
        let part = Stage2Basic {
            params,
            inputs,
            outputs,
            rational: rational != 0,
            div: &div,
            eq: &eq,
            ineq: &ineq,
        };
        let local = part.local(space.clone());
        let constraints = part.constraints(&local);
        if is_set {
            sets.push(BasicSet::from_constraints(local, constraints).set_rational(part.rational));
        } else {
            maps.push(BasicMap::from_constraints(local, constraints).set_rational(part.rational));
        }
    }
    assert!(tokens.next().is_none());
    (space, maps, sets)
}

fn stage3a_read_set(ctx: &Context, args: &[String]) -> Set {
    let (space, _, sets) = stage3a_input(ctx, args, true);
    sets.into_iter().fold(
        Set::empty(SetSpace::try_from_space(space).unwrap()),
        Set::add_basic_set,
    )
}

fn stage3a_read_map(ctx: &Context, args: &[String]) -> Map {
    let (space, maps, _) = stage3a_input(ctx, args, false);
    maps.into_iter().fold(
        Map::empty(MapSpace::try_from_space(space).unwrap()),
        Map::add_basic_map,
    )
}

fn stage3a_compare_coalesce(ctx: &Context, mut args: Vec<String>, input: &Set) -> usize {
    let coalesced = input
        .clone()
        .coalesce()
        .unwrap_or_else(|err| panic!("{args:?}: {err}"));
    args.push(u8::from(ctx.coalesce_bounded_wrapping()).to_string());
    args.push(u8::from(ctx.coalesce_preserve_locals()).to_string());
    stage2d_set(&mut args, &coalesced);
    assert_eq!(
        run_oracle(&args),
        format!("{} 1", coalesced.n_basic_set()),
        "{args:?}"
    );
    coalesced.n_basic_set()
}

#[test]
fn stage3a_coalesce_options_are_live() {
    let ctx = Context::new();
    let args = stage3a_args("coalesce", true, "{ [0:1,0:1]; [0,2:3] }");
    let input = stage3a_read_set(&ctx, &args);
    for (option, count) in [(true, 2), (false, 1)] {
        ctx.set_coalesce_bounded_wrapping(option);
        assert_eq!(stage3a_compare_coalesce(&ctx, args.clone(), &input), count);
    }

    let args = stage3a_args(
        "coalesce",
        true,
        "{ [i] : exists j : i = 4j and 0 <= i <= 100; [i] : exists j : 1 <= i <= 100 and 4j+1 <= i <= 4j+2 }",
    );
    let input = stage3a_read_set(&ctx, &args);
    for (option, count) in [(false, 1), (true, 2)] {
        ctx.set_coalesce_preserve_locals(option);
        assert_eq!(stage3a_compare_coalesce(&ctx, args.clone(), &input), count);
    }
}

#[test]
fn stage3a_coalesce_preserves_shared_intersections() {
    let ctx = Context::new();
    let cases = [
        ("{ [a,b] : b <= 0 or a <= 1 }", "{ [a,b] : -1 <= -a < b }"),
        (
            "{ [a,b,c] : b <= 0 }",
            "{ [a,b,c] : -1 <= -a < b and (c >= 0 or c < 0) }",
        ),
        (
            "{ [a,b,c] : c <= 0 }",
            "{ [a,b,c] : 0 <= a <= b <= c or (0 <= b <= c and a > 0) }",
        ),
    ];
    for (left, right) in cases {
        let lhs = stage3a_read_set(&ctx, &stage3a_args("coalesce", true, left));
        let rhs = stage3a_read_set(&ctx, &stage3a_args("coalesce", true, right));
        let input = lhs.intersect(rhs);
        let shared = input.clone();
        let mut before = Vec::new();
        stage2d_set(&mut before, &shared.clone().unwrap());
        let mut args = stage3a_args("intersection", true, left);
        args.push(right.into());
        stage3a_compare_coalesce(&ctx, args, &input.clone().unwrap());
        let mut after = Vec::new();
        stage2d_set(&mut after, &shared.clone().unwrap());
        assert_eq!(after, before);
        assert!(
            input
                .unwrap()
                .coalesce()
                .unwrap()
                .is_equal(shared.unwrap())
                .unwrap()
        );
    }
}

#[test]
fn stage3a_map_to_affine_matches_c() {
    let ctx = Context::new();
    let cases = [
        (false, "{ [x] -> [y = 3x+1] }", true),
        (false, "{ [x] -> [y = floor(x/3)] }", true),
        (false, "{ [x] -> [y] : 0 <= x-3y <= 2 }", true),
        (
            false,
            "{ [x] -> [y] : (y-x) % 4 = 0 and x <= 2y <= x+7 }",
            true,
        ),
        (false, "{ [x] -> [x] : x >= 0; [x] -> [-x] : x < 0 }", true),
        (
            false,
            "{ [a,b,c,d] -> s0[a,b,e,f] : (a-2c) % 3 = 0 and (b-5d-4) % 9 = 0 and (f-d) % 9 = 0 and 0 <= f <= 8 and -5-2a <= 9e <= -2-2a }",
            true,
        ),
        (
            false,
            "{ [a,b] -> [c] : (c-a-b) % 5 = 0 and -a <= c <= 4-a }",
            true,
        ),
        (
            false,
            "{ [a,b] -> [c] : exists d : 18d = -3-a+2c and 1 <= c <= 3 }",
            true,
        ),
        (false, "{ [x] -> [y] : x <= y <= x+1 }", false),
        (true, "[n] -> { [1+2n, floor(n/3)] }", true),
        (true, "[n] -> { [y] : 0 <= n-3y <= 2 }", true),
        (
            true,
            "[n] -> { [y] : (y-n) % 4 = 0 and n <= 2y <= n+7 }",
            true,
        ),
        (true, "[n] -> { [n] : n >= 0; [-n] : n < 0 }", true),
        (true, "[n] -> { [y] : n <= y <= n+1 }", false),
        (
            true,
            "[N] -> { [i] : exists a : i = 4a and N-1 <= i <= N }",
            true,
        ),
        (
            true,
            "[N] -> { [i,j] : exists a : i = 4a and N-1 <= i, 2j <= N }",
            true,
        ),
        (
            true,
            "[a,b] -> { [c,d] : (c-a) % 4 = 0 and (d-b) % 32 = 0 and 5 <= c <= 8 and c-3 <= d <= c+28 }",
            true,
        ),
    ];
    for (is_set, text, valid) in cases {
        let mut args = stage3a_args("extract", is_set, text);
        let result = if is_set {
            stage3a_read_set(&ctx, &args).as_pw_multi_aff()
        } else {
            stage3a_read_map(&ctx, &args).as_pw_multi_aff()
        };
        if valid {
            let result = result.unwrap_or_else(|e| panic!("{text}: {e}"));
            if is_set {
                stage2d_set(&mut args, &Set::from_pw_multi_aff(result.unwrap()).unwrap());
            } else {
                stage2d_map(&mut args, &Map::from_pw_multi_aff(result.unwrap()).unwrap());
            }
            assert_eq!(run_oracle(&args), "1", "{text}");
        } else {
            assert!(matches!(result, Ok(None)), "{text}: {result:?}");
            args.push("invalid".into());
            assert_eq!(run_oracle(&args), "invalid", "{text}");
        }
    }
}

#[test]
fn stage3a_basic_set_equalities_match_c() {
    let ctx = Context::new();
    for text in [
        "[n] -> { [a,b] : a = n+1 and 2b = a+2 }",
        "[n] -> { [a] : (a-n) % 5 = 0 and 2 <= a <= 6 }",
    ] {
        let mut args = stage3a_args("basic-equalities", true, text);
        let (_, _, sets) = stage3a_input(&ctx, &args, true);
        let actual = MultiAff::from_basic_set_equalities(sets.into_iter().next().unwrap()).unwrap();
        stage2d_set(&mut args, &Set::from_multi_aff(actual).unwrap());
        assert_eq!(run_oracle(&args), "1", "{text}");
    }
}

#[test]
fn stage3a_coalesce_and_extraction_are_interruptible() {
    let ctx = Context::new();
    let input = stage3a_read_map(
        &ctx,
        &stage3a_args(
            "extract",
            false,
            "{ [x] -> [x] : x >= 0; [x] -> [-x] : x < 0 }",
        ),
    );
    assert!(matches!(
        ctx.with_max_operations(6, |_| input.clone().coalesce()),
        Err(isl::LimitError::QuotaExceeded { .. })
    ));
    assert!(matches!(
        ctx.with_max_operations(6, |_| input.clone().as_pw_multi_aff()),
        Err(isl::LimitError::QuotaExceeded { .. })
    ));
    ctx.cancel_token().cancel();
    assert!(matches!(
        input.clone().coalesce(),
        Err(isl::LimitError::Aborted)
    ));
    assert!(matches!(
        input.as_pw_multi_aff(),
        Err(isl::LimitError::Aborted)
    ));
}

// Coalescing cases from isl_test.c, including cases without a forced collapse.
const STAGE3A_COALESCE_CASES: &[(bool, &str)] = &[
    (
        true,
        "{[x,y]: x >= 0 & x <= 10 & y >= 0 & y <= 10 or y >= x & x >= 2 & 5 >= y }",
    ),
    (
        true,
        "{[x,y]: y >= 0 & 2x + y <= 30 & y <= 10 & x >= 0 or x + y >= 10 & y <= x & x + y <= 20 & y >= 0}",
    ),
    (
        false,
        "{[x,y]: y >= 0 & 2x + y <= 30 & y <= 10 & x >= 0 or x + y >= 10 & y <= x & x + y <= 19 & y >= 0}",
    ),
    (
        true,
        "{[x,y]: y >= 0 & x <= 5 & y <= x or y >= 0 & x >= 6 & x <= 10 & y <= x}",
    ),
    (
        false,
        "{[x,y]: y >= 0 & x <= 5 & y <= x or y >= 0 & x >= 7 & x <= 10 & y <= x}",
    ),
    (
        false,
        "{[x,y]: y >= 0 & x <= 5 & y <= x or y >= 0 & x >= 6 & x <= 10 & y + 1 <= x}",
    ),
    (
        true,
        "{[x,y]: y >= 0 & x <= 5 & y <= x or y >= 0 & x = 6 & y <= 6}",
    ),
    (
        false,
        "{[x,y]: y >= 0 & x <= 5 & y <= x or y >= 0 & x = 7 & y <= 6}",
    ),
    (
        true,
        "{[x,y]: y >= 0 & x <= 5 & y <= x or y >= 0 & x = 6 & y <= 5}",
    ),
    (
        false,
        "{[x,y]: y >= 0 & x <= 5 & y <= x or y >= 0 & x = 6 & y <= 7}",
    ),
    (
        true,
        "[n] -> { [i] : i = 1 and n >= 2 or 2 <= i and i <= n }",
    ),
    (
        false,
        "{[x,y] : x >= 0 and y >= 0 or 0 <= y and y <= 5 and x = -1}",
    ),
    (
        true,
        "[n] -> { [i] : 1 <= i and i <= n - 1 or 2 <= i and i <= n }",
    ),
    (
        false,
        concat!(
            "[n] -> { [[i0] -> [o0]] : exists (e0 = [(i0)/4], e1 = [(o0)/4], e2 = [(n)/2], e3 = [(-2 + i0)/4], ",
            "e4 = [(-2 + o0)/4], e5 = [(-2n + i0)/4]: 2e2 = n and 4e3 = -2 + i0 and 4e4 = -2 + o0 and i0 >= 8 + ",
            "2n and o0 >= 2 + i0 and o0 <= 56 + 2n and o0 <= -12 + 4n and i0 <= 57 + 2n and i0 <= -11 + 4n and ",
            "o0 >= 6 + 2n and 4e0 <= i0 and 4e0 >= -3 + i0 and 4e1 <= o0 and 4e1 >= -3 + o0 and 4e5 <= -2n + i0 ",
            "and 4e5 >= -3 - 2n + i0);[[i0] -> [o0]] : exists (e0 = [(i0)/4], e1 = [(o0)/4], e2 = [(n)/2], e3 = ",
            "[(-2 + i0)/4], e4 = [(-2 + o0)/4], e5 = [(-2n + i0)/4]: 2e2 = n and 4e3 = -2 + i0 and 4e4 = -2 + ",
            "o0 and 2e0 >= 3 + n and e0 <= -4 + n and 2e0 <= 27 + n and e1 <= -4 + n and 2e1 <= 27 + n and 2e1 ",
            ">= 2 + n and e1 >= 1 + e0 and i0 >= 7 + 2n and i0 <= -11 + 4n and i0 <= 57 + 2n and 4e0 <= -2 + i0 ",
            "and 4e0 >= -3 + i0 and o0 >= 6 + 2n and o0 <= -11 + 4n and o0 <= 57 + 2n and 4e1 <= -2 + o0 and ",
            "4e1 >= -3 + o0 and 4e5 <= -2n + i0 and 4e5 >= -3 - 2n + i0 ) }",
        ),
    ),
    (
        false,
        concat!(
            "[n, m] -> { [o0, o2, o3] : (o3 = 1 and o0 >= 1 + m and o0 <= n + m and o2 <= m and o0 >= 2 + n and ",
            "o2 >= 3) or (o0 >= 2 + n and o0 >= 1 + m and o0 <= n + m and n >= 1 and o3 <= -1 + o2 and o3 >= 1 ",
            "- m + o2 and o3 >= 2 and o3 <= n) }",
        ),
    ),
    (
        false,
        concat!(
            "[M, N] -> { [[i0, i1, i2, i3, i4, i5, i6] -> [o0, o1, o2, o3, o4, o5, o6]] : (o6 <= -4 + 2M - 2N + ",
            "i0 + i1 - i2 + i6 - o0 - o1 + o2 and o3 <= -2 + i3 and o6 >= 2 + i0 + i3 + i6 - o0 - o3 and o6 >= ",
            "2 - M + N + i3 + i4 + i6 - o3 - o4 and o0 <= -1 + i0 and o4 >= 4 - 3M + 3N - i0 - i1 + i2 + 2i3 + ",
            "i4 + o0 + o1 - o2 - 2o3 and o6 <= -3 + 2M - 2N + i3 + i4 - i5 + i6 - o3 - o4 + o5 and 2o6 <= -5 + ",
            "5M - 5N + 2i0 + i1 - i2 - i5 + 2i6 - 2o0 - o1 + o2 + o5 and o6 >= 2i0 + i1 + i6 - 2o0 - o1 and 3o6 ",
            "<= -5 + 4M - 4N + 2i0 + i1 - i2 + 2i3 + i4 - i5 + 3i6 - 2o0 - o1 + o2 - 2o3 - o4 + o5) or (N >= 2 ",
            "and o3 <= -1 + i3 and o0 <= -1 + i0 and o6 >= i3 + i6 - o3 and M >= 0 and 2o6 >= 1 + i0 + i3 + 2i6 ",
            "- o0 - o3 and o6 >= 1 - M + i0 + i6 - o0 and N >= 2M and o6 >= i0 + i6 - o0) }",
        ),
    ),
    (
        false,
        concat!(
            "[M, N] -> { [o0] : (o0 = 0 and M >= 1 and N >= 2) or (o0 = 0 and M >= 1 and N >= 2M and N >= 2 + ",
            "M) or (o0 = 0 and M >= 2 and N >= 3) or (M = 0 and o0 = 0 and N >= 3) }",
        ),
    ),
    (
        false,
        concat!(
            "{ [i0, i1, i2, i3] : (i1 = 10i0 and i0 >= 1 and 10i0 <= 100 and i3 <= 9 + 10 i2 and i3 >= 1 + 10i2 ",
            "and i3 >= 0) or (i1 <= 9 + 10i0 and i1 >= 1 + 10i0 and i2 >= 0 and i0 >= 0 and i1 <= 100 and i3 <= ",
            "9 + 10i2 and i3 >= 1 + 10i2) }",
        ),
    ),
    (
        false,
        "[M] -> { [i1] : (i1 >= 2 and i1 <= M) or (i1 = M and M >= 1) }",
    ),
    (
        false,
        "{[x,y] : x,y >= 0; [x,y] : 10 <= x <= 20 and y >= -1 }",
    ),
    (
        true,
        "{ [x, y] : (x >= 1 and y >= 1 and x <= 2 and y <= 2) or (y = 3 and x = 1) }",
    ),
    (
        true,
        concat!(
            "[M] -> { [i0, i1, i2, i3, i4] : (i1 >= 3 and i4 >= 2 + i2 and i2 >= 2 and i0 >= 2 and i3 >= 1 + i2 ",
            "and i0 <= M and i1 <= M and i3 <= M and i4 <= M) or (i1 >= 2 and i4 >= 1 + i2 and i2 >= 2 and i0 ",
            ">= 2 and i3 >= 1 + i2 and i0 <= M and i1 <= -1 + M and i3 <= M and i4 <= -1 + M) }",
        ),
    ),
    (
        true,
        concat!(
            "{ [x, y] : (x >= 0 and y >= 0 and x <= 10 and y <= 10) or (x >= 1 and y >= 1 and x <= 11 and y <= ",
            "11) }",
        ),
    ),
    (false, "{[x,0] : x >= 0; [x,1] : x <= 20}"),
    (true, "{ [x, 1 - x] : 0 <= x <= 1; [0,0] }"),
    (true, "{ [0,0]; [i,i] : 1 <= i <= 10 }"),
    (false, "{ [0,0]; [i,j] : 1 <= i,j <= 10 }"),
    (true, "{ [0,0]; [i,2i] : 1 <= i <= 10 }"),
    (false, "{ [0,0]; [i,2i] : 2 <= i <= 10 }"),
    (false, "{ [1,0]; [i,2i] : 1 <= i <= 10 }"),
    (false, "{ [0,1]; [i,2i] : 1 <= i <= 10 }"),
    (
        false,
        "{ [a, b] : exists e : 2e = a and a >= 0 and (a <= 3 or (b <= 0 and b >= -4 + a)) }",
    ),
    (
        false,
        concat!(
            "{ [i, j, i', j'] : i <= 2 and j <= 2 and j' >= -1 + 2i + j - 2i' and i' <= -1 + i and j >= 1 and ",
            "j' <= i + j - i' and i >= 1; [1, 1, 1, 1] }",
        ),
    ),
    (
        true,
        "{ [i,j] : exists a,b : i = 2a and j = 3b; [i,j] : exists a : j = 3a }",
    ),
    (
        true,
        concat!(
            "{ [a, b, c] : (c <= 7 - b and b <= 1 and b >= 0 and c >= 3 + b and b <= 3 + 8a and b >= -26 + 8a ",
            "and a >= 3) or (b <= 1 and c <= 7 and b >= 0 and c >= 4 + b and b <= 3 + 8a and b >= -26 + 8a and ",
            "a >= 3) }",
        ),
    ),
    (
        true,
        concat!(
            "{ [a, 0, c] : c >= 1 and c <= 29 and c >= -1 + 8a and c <= 6 + 8a and a >= 3; [a, -1, c] : c >= 1 ",
            "and c <= 30 and c >= 8a and c <= 7 + 8a and a >= 3 and a <= 4 }",
        ),
    ),
    (
        true,
        "{ [x,y] : 0 <= x <= 2 and y >= 0 and x + 2y <= 4; [x,0] : 3 <= x <= 4 }",
    ),
    (
        true,
        "{ [x,y] : 0 <= x <= 3 and y >= 0 and x + 3y <= 6; [x,0] : 4 <= x <= 5 }",
    ),
    (
        false,
        "{ [x,y] : 0 <= x <= 2 and y >= 0 and x + 2y <= 4; [x,0] : 3 <= x <= 5 }",
    ),
    (
        false,
        "{ [x,y] : 0 <= x <= 2 and y >= 0 and x + y <= 4; [x,0] : 3 <= x <= 4 }",
    ),
    (
        true,
        concat!(
            "{ [i0, i1] : i0 <= 122 and i0 >= 1 and 128i1 >= -249 + i0 and i1 <= 0; [i0, 0] : i0 >= 123 and i0 ",
            "<= 124 }",
        ),
    ),
    (true, "{ [0,0]; [1,1] }"),
    (
        true,
        "[n] -> { [k] : 16k <= -1 + n and k >= 1; [0] : n >= 2 }",
    ),
    (
        true,
        concat!(
            "{ [k, ii, k - ii] : ii >= -6 + k and ii <= 6 and ii >= 1 and ii <= k;[k, 0, k] : k <= 6 and k >= 1 ",
            "}",
        ),
    ),
    (
        true,
        "{ [i,j] : i = 4 j and 0 <= i <= 100;[i,j] : 1 <= i <= 100 and i >= 4j + 1 and i <= 4j + 2 }",
    ),
    (
        true,
        "{ [x,y] : x % 2 = 0 and y % 2 = 0; [x,x] : x % 2 = 0 }",
    ),
    (
        true,
        concat!(
            "[n] -> { [1] : n >= 0;[x] : exists (e0 = floor((x)/2): x >= 2 and 2e0 >= -1 + x and 2e0 <= x and ",
            "2e0 <= n) }",
        ),
    ),
    (
        true,
        concat!(
            "[n] -> { [x, y] : exists (e0 = floor((x)/2), e1 = floor((y)/3): 3e1 = y and x >= 2 and 2e0 >= -1 + ",
            "x and 2e0 <= x and 2e0 <= n);[1, y] : exists (e0 = floor((y)/3): 3e0 = y and n >= 0) }",
        ),
    ),
    (
        true,
        concat!(
            "[t1] -> { [i0] : (exists (e0 = floor((63t1)/64): 128e0 >= -134 + 127t1 and t1 >= 2 and 64e0 <= ",
            "63t1 and 64e0 >= -63 + 63t1)) or t1 = 1 }",
        ),
    ),
    (
        true,
        concat!(
            "{ [i, i] : exists (e0 = floor((1 + 2i)/3): 3e0 <= 2i and 3e0 >= -1 + 2i and i <= 9 and i >= 1);[0, ",
            "0] }",
        ),
    ),
    (
        true,
        concat!(
            "{ [t1] : exists (e0 = floor((-11 + t1)/2): 2e0 = -11 + t1 and t1 >= 13 and t1 <= 16);[t1] : t1 <= ",
            "15 and t1 >= 12 }",
        ),
    ),
    (true, "{ [x,y] : x = 3y and 0 <= y <= 2; [-3,-1] }"),
    (true, "{ [x,y] : 2x = 3y and 0 <= y <= 4; [-3,-2] }"),
    (false, "{ [x,y] : 2x = 3y and 0 <= y <= 4; [-2,-2] }"),
    (false, "{ [x,y] : 2x = 3y and 0 <= y <= 4; [-3,-1] }"),
    (
        true,
        concat!(
            "{ [i] : exists j : i = 4 j and 0 <= i <= 100;[i] : exists j : 1 <= i <= 100 and i >= 4j + 1 and i ",
            "<= 4j + 2 }",
        ),
    ),
    (
        true,
        "{ [c0] : (exists (e0 : c0 - 1 <= 3e0 <= c0)) or (exists (e0 : 3e0 = -2 + c0)) }",
    ),
    (
        false,
        concat!(
            "[n, b0, t0] -> { [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12] : (exists (e0 = ",
            "floor((-32b0 + i4)/1048576), e1 = floor((i8)/32): 1048576e0 = -32b0 + i4 and 32e1 = i8 and n <= ",
            "2147483647 and b0 <= 32767 and b0 >= 0 and 32b0 <= -2 + n and t0 <= 31 and t0 >= 0 and i0 >= 8 + n ",
            "and 3i4 <= -96 + 3t0 + i0 and 3i4 >= -95 - n + 3t0 + i0 and i8 >= -157 + i0 - 4i4 and i8 >= 0 and ",
            "i8 <= -33 + i0 - 4i4 and 3i8 <= -91 + 4n - i0)) or (exists (e0 = floor((-32b0 + i4)/1048576), e1 = ",
            "floor((i8)/32): 1048576e0 = -32b0 + i4 and 32e1 = i8 and n <= 2147483647 and b0 <= 32767 and b0 >= ",
            "0 and 32b0 <= -2 + n and t0 <= 31 and t0 >= 0 and i0 <= 7 + n and 4i4 <= -3 + i0 and 3i4 <= -96 + ",
            "3t0 + i0 and 3i4 >= -95 - n + 3t0 + i0 and i8 >= -157 + i0 - 4i4 and i8 >= 0 and i8 <= -4 + i0 - ",
            "3i4 and i8 <= -41 + i0));[i0, i1, i2, i3, 0, i5, i6, i7, i8, i9, i10, i11, i12] : (exists (e0 = ",
            "floor((i8)/32): b0 = 0 and 32e0 = i8 and n <= 2147483647 and t0 <= 31 and t0 >= 0 and i0 >= 11 and ",
            "i0 >= 96 - 3t0 and i0 <= 95 + n - 3t0 and i0 <= 7 + n and i8 >= -40 + i0 and i8 <= -10 + i0)) }",
        ),
    ),
    (
        false,
        concat!(
            "{ [i0, i1, i2] : (exists (e0, e1 = floor((i0)/32), e2 = floor((i1)/32): 32e1 = i0 and 32e2 = i1 ",
            "and i1 >= -31 + i0 and i1 <= 31 + i0 and i2 >= -30 + i0 and i2 >= -30 + i1 and 32e0 >= -30 + i0 ",
            "and 32e0 >= -30 + i1 and 32e0 >= -31 + i2 and 32e0 <= 30 + i2 and 32e0 <= 31 + i1 and 32e0 <= 31 + ",
            "i0)) or i0 >= 0 }",
        ),
    ),
    (true, "{ [a, b, c] : 2b = 1 + a and 2c = 2 + a; [0, 0, 0] }"),
    (
        true,
        concat!(
            "{ [a, a, b, c] : 32*floor((a)/32) = a and 2*floor((b)/2) = b and 2*floor((c)/2) = c and 0 <= a <= ",
            "192;[224, 224, b, c] : 2*floor((b)/2) = b and 2*floor((c)/2) = c }",
        ),
    ),
    (
        true,
        "[n] -> { [a,b] : (exists e : 1 <= a <= 7e and 9e <= b <= n) or (0 <= a <= b <= n) }",
    ),
    (
        true,
        "{ [a, b] : 0 <= a <= 2 and b >= 0 and ((0 < b <= 13) or (2*floor((a + b)/2) >= -5 + a + 2b)) }",
    ),
    (
        true,
        "{ [a] : (2 <= a <= 5) or (a mod 2 = 1 and 1 <= a <= 5) }",
    ),
    (
        true,
        concat!(
            "{ [a, b, c] : (b = -1 + a and 0 < a <= 3 and 9*floor((-4a + 2c)/9) <= -3 - 4a + 2c) or (exists (e0 ",
            "= floor((-16 + 2c)/9): a = 4 and b = 3 and 9e0 <= -19 + 2c)) }",
        ),
    ),
    (
        true,
        concat!(
            "{ [a, b, c] : (b = -1 + a and 0 < a <= 3 and 9*floor((-4a + 2c)/9) <= -3 - 4a + 2c) or (a = 4 and ",
            "b = 3 and 9*floor((-16 + 2c)/9) <= -19 + 2c) }",
        ),
    ),
    (
        false,
        concat!(
            "{ [a, b, c] : (b <= 2 and b <= -2 + a) or (b = -1 + a and 0 < a <= 3 and 9*floor((-4a + 2c)/9) <= ",
            "-3 - 4a + 2c) or (exists (e0 = floor((-16 + 2c)/9): a = 4 and b = 3 and 9e0 <= -19 + 2c)) }",
        ),
    ),
    (
        true,
        "{ [y, x] : (x - y) mod 3 = 2 and 2 <= y <= 200 and 0 <= x <= 2;[1, 0] }",
    ),
    (
        true,
        "{ [x, y] : (x - y) mod 3 = 2 and 2 <= y <= 200 and 0 <= x <= 2;[0, 1] }",
    ),
    (true, "{ [1, y] : -1 <= y <= 1; [x, -x] : 0 <= x <= 1 }"),
    (true, "{ [1, y] : 0 <= y <= 1; [x, -x] : 0 <= x <= 1 }"),
    (
        true,
        concat!(
            "{ [x, y] : 0 <= x <= 10 and x - 4*floor(x/4) <= 1 and y <= 0; [x, y] : 0 <= x <= 10 and x - ",
            "4*floor(x/4) > 1 and y <= 0; [x, y] : 0 <= x <= 10 and x - 5*floor(x/5) <= 1 and 0 < y; [x, y] : 0 ",
            "<= x <= 10 and x - 5*floor(x/5) > 1 and 0 < y }",
        ),
    ),
    (
        true,
        concat!(
            "{ [x, 0] : 0 <= x <= 10 and x mod 2 = 0; [x, 0] : 0 <= x <= 10 and x mod 2 = 1; [x, y] : 0 <= x <= ",
            "10 and 1 <= y <= 10 }",
        ),
    ),
    (
        true,
        "{ [a] : a <= 8 and (a mod 10 = 7 or a mod 10 = 8 or a mod 10 = 9) }",
    ),
    (
        true,
        "{ [x, y] : 2y = -x and x <= 0 or x <= -1 and 2y <= -x - 1 and 2y >= x - 1 }",
    ),
    (
        false,
        "{ [x, y] : 2y = -x and x <= 0 or x <= -2 and 2y <= -x - 1 and 2y >= x - 1 }",
    ),
    (
        true,
        "{ [a] : (a <= 0 and 3*floor((a)/3) = a) or (a < 0 and 3*floor((a)/3) < a) }",
    ),
    (
        true,
        "{ [a] : (a <= 0 and 3*floor((a)/3) = a) or (a < -1 and 3*floor((a)/3) < a) }",
    ),
    (
        true,
        concat!(
            "{ [a, b] : a <= 1024 and b >= 0 and ((-31 - a + b <= 32*floor((-1 - a)/32) <= -33 + b and ",
            "32*floor((-1 - a)/32) <= -16 + b + 16*floor((-1 - a)/16))or (2 <= a <= 15 and b < a)) }",
        ),
    ),
    (
        true,
        "{ [a] : a > 0 and ((16*floor((a)/16) < a and 32*floor((a)/32) < a) or a <= 15) }",
    ),
    (
        true,
        concat!(
            "{ [a, b, c, d] : (-a + d) mod 64 = 0 and a <= 8 and b <= 1 and 10 - a <= c <= 3 and d >= 5 and 9 - ",
            "64b <= d <= 70;[a, b = 1, c, d] : (-a + d) mod 64 = 0 and a <= 8 and c >= 4 and 10 - a <= c <= 5 ",
            "and 5 <= d <= 73 - c }",
        ),
    ),
    (
        true,
        concat!(
            "[n, m] -> { S_0[i] : (-n + i) mod 3 = 0 and m >= 3 + n and i >= n and 3*floor((2 + n + 2m)/3) <= n ",
            "+ 3m - i; S_0[n] : n <= m <= 2 + n }",
        ),
    ),
    (
        true,
        concat!(
            "{ [a, b] : exists (e0: 0 <= a <= 1 and b >= 0 and 2e0 >= -5 + a + 2b and 2e0 >= -1 + a + b and 2e0 ",
            "<= a + b); [a, b] : exists (e0: 0 <= a <= 1 and 2e0 >= -5 + a + 2b and 2e0 >= -1 - a + b and 2e0 ",
            "<= -a + b and 2e0 < -a + 2b) }",
        ),
    ),
    (
        true,
        "{ [i, j, i - 8j] : 8 <= i <= 63 and -7 + i <= 8j <= i; [i, 0, i] : 0 <= i <= 7 }",
    ),
    (true, "{ [a, b] : a >= 0 and 0 <= b <= 1 - a; [1, 1] }"),
    (false, "{ [a, b] : a >= 0 and 0 <= b <= 1 - a; [0, 2] }"),
    (false, "{ [a, b] : a >= 0 and 0 <= b <= 1 - a; [-1, 3] }"),
    (true, "{ [a, b] : a, b >= 0 and a + 2b <= 2; [1, 1] }"),
    (false, "{ [a, b] : a, b >= 0 and a + 2b <= 2; [2, 1] }"),
    (
        false,
        concat!(
            "{ [a, c] : (2 + a) mod 4 = 0 or (c = 4 + a and 4 * floor((a)/4) = a and a >= 0 and a <= 4) or (c = ",
            "3 + a and 4 * floor((-1 + a)/4) = -1 + a and a > 0 and a <= 5) }",
        ),
    ),
    (
        true,
        "{ [1, 0, 0]; [a, b, c] : -1 <= -a < b <= 0 and 2c > b }",
    ),
    (
        false,
        concat!(
            "{ [j, a, l] : a mod 2 = 0 and j <= 29 and a >= 2 and 2a <= -5 + j and 32j + 2a + 2 <= 4l < 33j; ",
            "[j, 0, l] : 4 <= j <= 29 and -3 + 33j <= 4l <= 33j }",
        ),
    ),
    (false, "{ [0:1, 0:1]; [0, 2:3] }"),
    (
        true,
        "{ [a] : (a = 0 or ((1 + a) mod 2 = 0 and 0 < a <= 15) or ((a) mod 2 = 0 and 0 < a <= 15)) }",
    ),
    (true, "{ rat: [0:2]; rat: [1:3] }"),
    (
        true,
        "{ [a = 1:14] : a mod 4 = 0 and 4*floor((1 + a)/4) <= a; [0] }",
    ),
    (
        false,
        "{ [a = 4:6, b = 1:7, 8] : a mod 2 = 1 and b mod 2 = 1;[a = 1:7, 1:7, a] }",
    ),
    (
        true,
        "{ [a] : a mod 2 = 0 and (a <= 3 or a >= 12 or 4 <= a <= 11) }",
    ),
    (
        true,
        "{ [a] : 0 < a <= 341 or (0 < a <= 700 and 360*floor(a/360) >= -340 + a) }",
    ),
    (
        false,
        "{ [a] : 0 < a <= 341 or (0 < a <= 701 and 360*floor(a/360) >= -340 + a) }",
    ),
];

#[test]
fn stage3a_coalesce_matches_upstream_cases() {
    let ctx = Context::new();
    for &(single, text) in STAGE3A_COALESCE_CASES {
        let args = stage3a_args("coalesce", true, text);
        let input = stage3a_read_set(&ctx, &args);
        let count = stage3a_compare_coalesce(&ctx, args, &input);
        if single {
            assert_eq!(count, 1, "{text}");
        }
    }
}

#[test]
fn stage3a_coalescing_on_unreduced_unions_matches_c() {
    let ctx = Context::new();
    // The explicit basic-set union preserves the implicit equalities that
    // parsing a single set expression can promote before coalescing.
    let cases = [
        (
            "{ [x,y] : x,y >= 0 and x+2y <= 1 and 2x+y <= 1 }",
            "{ [x,0] : -1 <= x <= 1 and x % 2 = 1 }",
        ),
        (
            "{ [a,b,c=0:17] : a <= 7 and 2b <= 11-a and c <= -7+2a and 2c >= -3+3a-2b }",
            "{ [a,b,c] : c > -15a and c >= -7+2a and c < 0 and 3c <= -5+5a-3b and 2b >= 11-a }",
        ),
        (
            "{ [a,b,c] : 2c <= -a and b >= -a and b <= 5 and 6c > -7a and 11c >= -5a-b and a <= 3 }",
            "{ [a,b,c] : 6c > -7a and b >= -a and b <= 5 and 11c >= -5a-b and a >= 4 and 2b <= a and 2c <= -a }",
        ),
    ];
    for (left, right) in cases {
        let mut args = stage3a_args("basic-union", true, left);
        args.push(right.into());
        let input = stage3a_read_set(&ctx, &args);
        stage3a_compare_coalesce(&ctx, args, &input);
    }

    let origin = stage3a_read_set(&ctx, &stage3a_args("coalesce", true, "{ [0,0,0] }"));
    let sibling = stage3a_read_set(
        &ctx,
        &stage3a_args("coalesce", true, "{ [a,b,a+b] : a,b >= 0 and a+b > 0 }"),
    );
    let union = origin.union(sibling.clone());
    let mut before = Vec::new();
    stage2d_set(&mut before, &sibling);
    stage3a_compare_coalesce(
        &ctx,
        stage3a_args(
            "coalesce",
            true,
            "{ [0,0,0]; [a,b,a+b] : a,b >= 0 and a+b > 0 }",
        ),
        &union.unwrap(),
    );
    let mut after = Vec::new();
    stage2d_set(&mut after, &sibling);
    assert_eq!(before, after);
}

#[test]
fn stage3a_unbounded_wrappings_match_c() {
    let options = isl::ContextOptions::default().with_coalesce_bounded_wrapping(false);
    Context::with_configured(options, |ctx| {
        let cases = [
            (
                1,
                "{ [x,y,z] : y+2 >= 0 and x-y+1 >= 0 and -x-y+1 >= 0 and -3 <= z <= 3; [x,y,z] : -x+z+20 >= 0 and -x-z+20 >= 0 and x-z+20 >= 0 and x+z+20 >= 0 and -10 <= y <= 0 }",
            ),
            (1, "{ [x,y] : 0 <= x,y <= 10; [5,y] : 4 <= y <= 11 }"),
            (1, "{ [x,0,0] : -5 <= x <= 5; [0,y,1] : -5 <= y <= 5 }"),
            (
                1,
                "{ [x,y] : 0 <= x <= 10 and -1 <= y <= 0 and x+y >= 0; [0,1] }",
            ),
            (
                1,
                "{ [x,y] : 0 <= x,y <= 4 or (2 <= x,y <= 5 and x+y <= 9) }",
            ),
            (1, "{ [0:1,0:1]; [0,2:3]; [1,-2:-1] }"),
            (1, "{ [0:3,0:1]; [1:2,2:5] }"),
            (1, "{ [0:3,0:1]; [0:2,2:5] }"),
            (1, "{ [0:3,0:1]; [1:3,2:5] }"),
            (2, "{ [0:3,0:1]; [1:4,2:5] }"),
            (2, "{ [0:3,0:1]; [1:5,2:5] }"),
        ];
        for (count, text) in cases {
            let args = stage3a_args("coalesce", true, text);
            let input = stage3a_read_set(&ctx, &args);
            assert_eq!(
                stage3a_compare_coalesce(&ctx, args, &input),
                count,
                "{text}"
            );
        }
    });
}

fn stage3a_container_args(op: &str, text: &str, extra: &[&str]) -> Vec<String> {
    ["STAGE3A-CONTAINER", op, text]
        .into_iter()
        .chain(extra.iter().copied())
        .map(str::to_owned)
        .collect()
}

fn stage3a_container_map(op: &str, text: &str, extra: &[&str], actual: &Map) -> (usize, usize) {
    let mut args = stage3a_container_args(op, text, extra);
    stage2d_map(&mut args, actual);
    let output = run_oracle(&args);
    let mut tokens = output.split_whitespace();
    let count = tokens.next().unwrap().parse().unwrap();
    let disjuncts = tokens.next().unwrap().parse().unwrap();
    assert_eq!(tokens.next(), Some("1"), "{op} {text}: {output}");
    (count, disjuncts)
}

#[test]
fn stage3a_container_coalescing_matches_c() -> isl::LimitResult<()> {
    let ctx = Context::new();
    let interval = |lo, hi| -> isl::LimitResult<Set> {
        Set::universe(SetSpace::anonymous(&ctx, 0, 1))
            .lower_bound_val(SetDim::Set, 0, lo)?
            .upper_bound_val(SetDim::Set, 0, hi)
    };
    let a = interval(0, 2)?;
    let b = interval(3, 5)?;
    let base = Aff::var_on_domain(LocalSpace::from(a.space().clone()), SetDim::Set, 0);
    let split = PwAff::from_piece(a.clone(), base.clone())?
        .add_disjoint(PwAff::from_piece(b.clone(), base)?)?;
    let text = "{ [x] -> [(x)] : 0 <= x <= 2; [x] -> [(x)] : 3 <= x <= 5 }";

    let pw = split.clone().coalesce()?;
    let graph = Map::from_pw_aff(pw.clone())?;
    assert_eq!(
        stage3a_container_map("pw-aff", text, &[], &graph).0,
        pw.clone().len()
    );
    assert_eq!(pw.clone().len(), 1);
    assert_eq!(pw.domain()?.n_basic_set(), 1);

    let pma = PwMultiAff::from_pw_aff(split.clone());
    let coalesced = pma.clone().coalesce()?;
    let graph = Map::from_pw_multi_aff(coalesced.clone())?;
    assert_eq!(
        stage3a_container_map("pw-multi-aff", text, &[], &graph).0,
        coalesced.clone().len()
    );
    assert_eq!(coalesced.domain()?.n_basic_set(), 1);

    let input = isl::MultiPwAff::from_pw_multi_aff(pma.clone())?;
    let output = input.coalesce()?;
    let graph = Map::from_multi_pw_aff(output.clone())?;
    assert_eq!(
        stage3a_container_map("multi-pw-aff", text, &[], &graph).0,
        output.clone().at(0).len()
    );
    assert_eq!(output.at(0).domain()?.n_basic_set(), 1);

    let union_scalar = UnionPwAff::from_pw_aff(split)?.coalesce()?;
    let entry = union_scalar.clone().entries().next().unwrap();
    assert_eq!(
        stage3a_container_map(
            "union-pw-aff",
            text,
            &[],
            &UnionMap::from_union_pw_aff(union_scalar)?.as_map()?
        )
        .0,
        entry.len()
    );
    assert_eq!(entry.domain()?.n_basic_set(), 1);

    let union_tuple = UnionPwMultiAff::from_pw_multi_aff(pma.clone())?.coalesce()?;
    let entry = union_tuple.clone().entries().next().unwrap();
    assert_eq!(
        stage3a_container_map(
            "union-pw-multi-aff",
            text,
            &[],
            &UnionMap::from_union_pw_multi_aff(union_tuple)?.as_map()?
        )
        .0,
        entry.len()
    );
    assert_eq!(entry.domain()?.n_basic_set(), 1);

    let mupa = isl::MultiUnionPwAff::from_multi_pw_aff(isl::MultiPwAff::from_pw_multi_aff(pma)?)?
        .coalesce()?;
    let entry = mupa.clone().at(0).entries().next().unwrap();
    let graph = UnionMap::from_multi_union_pw_aff(mupa)?.as_map()?;
    assert_eq!(
        stage3a_container_map("multi-union-pw-aff", text, &[], &graph).0,
        entry.len()
    );
    assert_eq!(entry.domain()?.n_basic_set(), 1);

    let union = UnionMap::from_map(stage3a_read_map(
        &ctx,
        &stage3a_args("coalesce", false, text),
    ));
    let sibling = union.clone().as_map()?;
    let actual = union.coalesce()?.as_map()?;
    assert_eq!(
        stage3a_container_map("union-map", text, &[], &actual.clone()).1,
        actual.clone().n_basic_map()
    );
    assert_eq!(sibling.n_basic_map(), 2);
    assert!(actual.is_equal(sibling)?);

    let actual = UnionSet::from_set(a.union(b)?).coalesce()?.as_set()?;
    let mut args =
        stage3a_container_args("union-set", "{ [x] : 0 <= x <= 2; [x] : 3 <= x <= 5 }", &[]);
    stage2d_set(&mut args, &actual.clone());
    assert_eq!(run_oracle(&args), format!("0 {} 1", actual.n_basic_set()));

    let nan = Aff::nan_on_domain(LocalSpace::from(interval(0, 0)?.space().clone()));
    let distinct = PwAff::from_piece(interval(0, 2)?, nan.clone())?
        .add_disjoint(PwAff::from_piece(interval(3, 5)?, nan)?)?;
    assert_eq!(distinct.coalesce()?.len(), 2);
    Ok(())
}

#[test]
fn stage3a_union_affine_extraction_matches_c() {
    let ctx = Context::new();
    let text = "{ [x] -> [y = floor(x/3), z = x] : x >= 0 }";
    let map = stage3a_read_map(&ctx, &stage3a_args("extract", false, text));
    let union = UnionMap::from_map(map.clone());
    let value = union.clone().as_union_pw_multi_aff().unwrap().unwrap();
    let graph = UnionMap::from_union_pw_multi_aff(value.clone())
        .unwrap()
        .as_map();
    stage3a_container_map("from-union-map", text, &[], &graph.unwrap());
    for coordinates in [union.as_multi_union_pw_aff(), value.as_multi_union_pw_aff()] {
        let graph = UnionMap::from_multi_union_pw_aff(coordinates.unwrap().unwrap())
            .unwrap()
            .as_map();
        stage3a_container_map("coordinates-from-union-map", text, &[], &graph.unwrap());
    }

    let text = "[n] -> { [2n,n+1] : n >= 0 }";
    let set = stage3a_read_set(&ctx, &stage3a_args("coalesce", true, text));
    let value = UnionPwMultiAff::from_union_set(UnionSet::from_set(set))
        .unwrap()
        .unwrap();
    let actual = Set::from_pw_multi_aff(value.entries().next().unwrap());
    let mut args = stage3a_container_args("from-union-set", text, &[]);
    stage2d_set(&mut args, &actual.unwrap());
    assert_eq!(run_oracle(&args), "1 1 1");

    let text = "{ [x,y] : 0 <= x <= 4 and y = x+1 }";
    let set = stage3a_read_set(&ctx, &stage3a_args("coalesce", true, text));
    let union = UnionSet::from_set(set);
    assert!(
        UnionPwMultiAff::from_union_set(union.clone())
            .unwrap()
            .is_none()
    );
    let identity = union.identity_union_pw_multi_aff();
    stage3a_container_map(
        "union-set-identity",
        text,
        &[],
        &UnionMap::from_union_pw_multi_aff(identity.unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );

    let empty = UnionMap::empty(ctx.params_space(0));
    assert!(
        empty
            .clone()
            .as_union_pw_multi_aff()
            .unwrap()
            .unwrap()
            .is_empty()
            .unwrap()
    );
    assert!(empty.as_multi_union_pw_aff().unwrap().is_none());
    let mut args = stage3a_container_args("coordinates-from-union-map", "{ }", &[]);
    args.push("invalid".into());
    assert_eq!(run_oracle(&args), "invalid");

    let a = ctx
        .set_space(0, 1)
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "A");
    let b = ctx
        .set_space(0, 1)
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "B");
    let x = ctx
        .set_space(0, 1)
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "X");
    let y = ctx
        .set_space(0, 1)
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "Y");
    let graph = |from: &Space, to: &Space| {
        let space = MapSpace::from_domain_and_range(
            SetSpace::try_from_space(from.clone()).unwrap(),
            SetSpace::try_from_space(to.clone()).unwrap(),
        );
        let zero = Aff::zero_on_domain(LocalSpace::from(from.clone()));
        Map::from_multi_aff(MultiAff::new(space, vec![zero]))
    };
    let mixed = UnionMap::from_map(graph(&a, &x).unwrap()).add_map(graph(&b, &y).unwrap());
    assert!(mixed.clone().as_union_pw_multi_aff().is_ok());
    assert!(mixed.as_multi_union_pw_aff().unwrap().is_none());
    let mut args = stage3a_container_args(
        "coordinates-from-union-map",
        "{ A[i] -> X[0]; B[i] -> Y[0] }",
        &[],
    );
    args.push("invalid".into());
    assert_eq!(run_oracle(&args), "invalid");

    let conflicting = UnionMap::from_map(graph(&a, &x).unwrap()).add_map(graph(&a, &y).unwrap());
    assert!(conflicting.as_union_pw_multi_aff().unwrap().is_none());
    let mut args = stage3a_container_args("from-union-map", "{ A[i] -> X[0]; A[i] -> Y[0] }", &[]);
    args.push("invalid".into());
    assert_eq!(run_oracle(&args), "invalid");
}

#[test]
fn stage3a_parametric_liftings_match_c() {
    let ctx = Context::new();
    let params = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
    let domain_space = SetSpace::set_from_params(params.clone()).insert_set_dims(0, 1);
    let domain = Set::universe(domain_space)
        .lower_bound_val(SetDim::Set, 0, 0)
        .unwrap()
        .upper_bound_val(SetDim::Set, 0, 3);
    let domain = UnionSet::from_set(domain.unwrap());
    let p = Aff::var_on_domain(LocalSpace::from(params.clone()), SetDim::Param, 0);
    let pa = PwAff::from_aff(p.clone().scale_down_val(3).floor());
    let text = "[p] -> { [x] : 0 <= x <= 3 }";
    let lifted = UnionPwAff::pw_aff_on_domain(domain.clone(), pa);
    stage3a_container_map(
        "pw-aff-on-domain",
        text,
        &["[p] -> { [(floor(p/3))] }"],
        &UnionMap::from_union_pw_aff(lifted.unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );

    let range = SetSpace::set_from_params(params.clone()).insert_set_dims(0, 2);
    let value = MultiVal::new(range.clone(), vec![ctx.val(4), ctx.val(-2)]);
    let lifted = isl::MultiUnionPwAff::multi_val_on_domain(domain.clone(), value);
    stage3a_container_map(
        "multi-val-on-domain",
        text,
        &["[p] -> { [4,-2] }"],
        &UnionMap::from_multi_union_pw_aff(lifted.unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );

    let ma = MultiAff::new_in_space(
        range.clone().into_space(),
        vec![p.clone(), p.clone().add_constant_val(1)],
    );
    let lifted = isl::MultiUnionPwAff::multi_aff_on_domain(domain.clone(), ma.clone());
    stage3a_container_map(
        "multi-aff-on-domain",
        text,
        &["[p] -> { [(p),(p+1)] }"],
        &UnionMap::from_multi_union_pw_aff(lifted.unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );

    let nonnegative = Set::universe(SetSpace::try_from_space(params.clone()).unwrap())
        .lower_bound_val(SetDim::Param, 0, 0);
    let negative = Set::universe(SetSpace::try_from_space(params.clone()).unwrap())
        .upper_bound_val(SetDim::Param, 0, -1);
    let reflected = MultiAff::new_in_space(range.into_space(), vec![p.clone().neg(), p]);
    let value = PwMultiAff::from_piece(nonnegative.unwrap(), ma)
        .unwrap()
        .add_disjoint(PwMultiAff::from_piece(negative.unwrap(), reflected).unwrap());
    let lifted = isl::MultiUnionPwAff::pw_multi_aff_on_domain(domain.clone(), value.unwrap());
    stage3a_container_map(
        "pw-multi-aff-on-domain",
        text,
        &["[p] -> { [(p),(p+1)] : p >= 0; [(-p),(p)] : p < 0 }"],
        &UnionMap::from_multi_union_pw_aff(lifted.unwrap())
            .unwrap()
            .as_map()
            .unwrap(),
    );

    let zero = isl::MultiUnionPwAff::multi_val_on_domain(
        domain.clone(),
        MultiVal::zero(SetSpace::set_from_params(params)),
    );
    assert!(
        zero.clone()
            .unwrap()
            .explicit_domain()
            .unwrap()
            .is_equal(&domain)
            .unwrap()
    );
    let graph = UnionMap::from_multi_union_pw_aff(zero.unwrap())
        .unwrap()
        .as_map();
    stage3a_container_map(
        "multi-val-on-domain",
        text,
        &["[p] -> { [] }"],
        &graph.unwrap(),
    );
}

#[test]
fn stage3a_parameter_set_rejections_and_aff_div_merging() {
    let ctx = Context::new();
    let param_space = SetSpace::try_from_space(ctx.params_space(1)).unwrap();
    let param_bset = BasicSet::universe(param_space.clone());
    let param_set = Set::from_basic_set(param_bset.clone());
    let param_empty = Set::empty(param_space);
    let param_uset = UnionSet::from_set(param_set.clone());

    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            MultiAff::from_basic_set_equalities(param_bset)
        }))
        .is_err()
    );
    assert!(PwMultiAff::from_set(param_set).unwrap().is_none());
    assert!(PwMultiAff::from_set(param_empty).unwrap().is_none());
    assert!(
        UnionPwMultiAff::from_union_set(param_uset.clone())
            .unwrap()
            .is_none()
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(
            || param_uset.identity_union_pw_multi_aff()
        ))
        .is_err()
    );

    let dom_space = SetSpace::anonymous(&ctx, 0, 2);
    let ls = LocalSpace::from(dom_space.clone().into_space());
    let x = Aff::var_on_domain(ls.clone(), SetDim::Set, 0);
    let y = Aff::var_on_domain(ls.clone(), SetDim::Set, 1);
    let d1 = x.clone().add(y.clone()).scale_down_val(2).floor();
    let d2 = x.clone().scale_down_val(2).floor();
    let combined = d1.add(d2.clone());
    assert_eq!(combined.local_space().n_div(), 2);
    let y_zero = Set::from_basic_set(BasicSet::from_constraints(
        ls,
        vec![Constraint::equality(
            LocalSpace::from(dom_space.into_space()),
            ctx.int_vec([0, 0, 1]),
        )],
    ));
    let simplified = combined.gist(y_zero.clone());
    let expected = d2.clone().scale_val(2);
    assert_eq!(simplified.clone().unwrap().local_space().n_div(), 1);
    assert!(simplified.unwrap().plain_is_equal(&expected));

    let nested = d2.add_constant_val(1).scale_down_val(3).floor();
    let flat_expected = x.add_constant_val(2).scale_down_val(6).floor();
    let nested_gisted = nested.gist(y_zero);
    assert_eq!(nested_gisted.clone().unwrap().local_space().n_div(), 1);
    assert!(nested_gisted.unwrap().plain_is_equal(&flat_expected));
}

fn stage3b_args(ctx: &Context, op: &str, is_set: bool, input: &str) -> Vec<String> {
    vec![
        "STAGE3B".into(),
        op.into(),
        u8::from(is_set).to_string(),
        (ctx.convex_hull() as u8).to_string(),
        input.into(),
    ]
}

fn stage3b_set(ctx: &Context, args: &[String], space: Option<Space>) -> Set {
    let (space, _, sets) = stage3_relation_rows(ctx, &run_oracle(args), true, space);
    sets.into_iter().fold(
        Set::empty(SetSpace::try_from_space(space).unwrap()),
        Set::add_basic_set,
    )
}

fn stage3b_map(ctx: &Context, args: &[String], space: Option<Space>) -> Map {
    let (space, maps, _) = stage3_relation_rows(ctx, &run_oracle(args), false, space);
    maps.into_iter().fold(
        Map::empty(MapSpace::try_from_space(space).unwrap()),
        Map::add_basic_map,
    )
}

// Inputs from isl_test.c. The C oracle computes the reference hull on each input.
const STAGE3B_CONVEX: [&str; 5] = [
    "{ [i0, i1, i2] : (i2 = 1 and i0 = 0 and i1 >= 0) or
        (i0 = 1 and i1 = 0 and i2 = 1) or (i0 = 0 and i1 = 0 and i2 = 0) }",
    "[n] -> { [i0, i1, i0] : i0 <= -4 + n;
        [i0, i0, i2] : n = 6 and i0 >= 0 and i2 <= 7 - i0 and i2 <= 5 and i2 >= 4;
        [3, i1, 3] : n = 5 and i1 <= 2 and i1 >= 0 }",
    "{ [x, y] : 3y <= 2x and y >= -2 + 2x and 2y >= 2 - x }",
    "{ [x, y, z] : 0 <= x, y, z <= 10;
        [x, y, 0] : x >= 0 and y > 0; [x, y, 0] : x >= 0 and y < 0 }",
    "{ [a, b, c] : a <= 1 and -a < b <= 1 and 0 <= c <= 2 - a - b and c <= a;
        [0, 2, 0]; [3, 1, 0] }",
];

#[test]
fn stage3b_upstream_convex_hulls_match_c_with_both_algorithms() {
    let ctx = Context::new();
    let source = std::env::var_os("ISL_SOURCE_ROOT").map_or_else(
        || std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(".."),
        std::path::PathBuf::from,
    );
    for algorithm in [
        ConvexHullAlgorithm::Wrap,
        ConvexHullAlgorithm::FourierMotzkin,
    ] {
        ctx.set_convex_hull(algorithm);
        for i in 0..16 {
            let path = source.join(format!("test_inputs/convex{i}.polylib"));
            stage3b_check_convex(&ctx, "polylib", path.to_str().unwrap());
        }
        for input in STAGE3B_CONVEX {
            stage3b_check_convex(&ctx, "convex", input);
        }
    }
}

fn stage3b_check_convex(ctx: &Context, operation: &str, input: &str) {
    let mut args = stage3b_args(ctx, operation, true, input);
    let hull = stage3b_set(ctx, &args, None)
        .convex_hull()
        .unwrap_or_else(|error| panic!("{:?} {input}: {error}", ctx.convex_hull()));
    stage2d_set(&mut args, &Set::from_basic_set(hull));
    assert_eq!(run_oracle(&args), "1", "{args:?}");
}

#[test]
fn stage3b_upstream_dual_cones_match_c() {
    let ctx = Context::new();
    let coefficients = [
        "{ rat: [i] : 0 <= i <= 10 }",
        "{ rat: [i] : FALSE }",
        "{ rat: [i] : }",
        "{ [0:,1,2:3] }",
        "[M, N] -> { [x = (1 - N):-1, -4x:(M - 4x)] }",
        "{ rat : [x, y] : 1 <= 2x <= 9 and 2 <= 3y <= 16 }",
        "{ [x, y, z] : 3y <= 2x - 2 and y >= -2 + 2x and 2y >= 2 - x }",
    ];
    for input in coefficients {
        let mut args = stage3b_args(&ctx, "basic-coefficients", true, input);
        let set = stage3b_set(&ctx, &args, None);
        let basic = set
            .basic_sets()
            .next()
            .unwrap_or_else(|| BasicSet::empty(set.set_space()));
        let dual = basic
            .coefficients()
            .unwrap_or_else(|error| panic!("{input}: {error}"));
        assert!(dual.is_rational());
        stage2d_set(&mut args, &Set::from_basic_set(dual));
        assert_eq!(run_oracle(&args), "1", "{args:?}");
    }

    let space = MapSpace::anonymous(&ctx, 0, 1, 1).wrap().into_space();
    let solutions = [
        "{ rat: coefficients[[cst] -> [a]] : cst >= 0 and 10a + cst >= 0 }",
        "{ rat: coefficients[[cst] -> [a]] : FALSE }",
        "{ rat: coefficients[[cst] -> [a]] }",
    ];
    for input in solutions {
        let mut args = stage3b_args(&ctx, "basic-solutions", true, input);
        let set = stage3b_set(&ctx, &args, Some(space.clone()));
        let basic = set
            .basic_sets()
            .next()
            .unwrap_or_else(|| BasicSet::empty(SetSpace::try_from_space(space.clone()).unwrap()));
        let dual = basic
            .solutions()
            .unwrap_or_else(|error| panic!("{input}: {error}"));
        assert!(dual.is_rational());
        stage2d_set(&mut args, &Set::from_basic_set(dual));
        assert_eq!(run_oracle(&args), "1", "{args:?}");
    }
}

#[test]
fn stage3b_boundedness_matches_c() {
    let ctx = Context::new();
    let sets = [
        ("[p] -> { [x,y] : x = p and y >= 0 }", SetDim::Set, 1),
        ("[p] -> { [x,y] : p <= x <= 2p and y = x }", SetDim::Set, 0),
        ("[p] -> { [x] : p <= x <= p+3 }", SetDim::Param, 0),
        ("{ [x] : x < 0; [x] : x > 10 }", SetDim::Set, 0),
        ("{ [x] : x % 3 = 1 }", SetDim::Set, 0),
        ("{ [x] : false }", SetDim::Set, 0),
    ];
    for (input, dim, pos) in sets {
        let mut args = stage3b_args(&ctx, "bounds", true, input);
        let set = stage3b_set(&ctx, &args, None);
        let mut result = vec![set.is_bounded(), set.dim_is_bounded(dim, pos)];
        for part in set.basic_sets() {
            result.extend([
                part.is_bounded(),
                part.dim_is_bounded(dim, pos),
                part.dim_has_lower_bound(dim, pos),
                part.dim_has_upper_bound(dim, pos),
            ]);
        }
        args.extend([
            if dim == SetDim::Param { "0" } else { "2" }.into(),
            pos.to_string(),
        ]);
        stage3b_compare_bounds(&args, result.into_iter().collect::<Result<_, _>>().unwrap());
    }
    let maps = [
        (
            "[p] -> { [x] -> [y,z] : x <= y <= x+p and z = y }",
            MapDim::Out,
            0,
        ),
        ("{ [x] -> [y] : x <= y }", MapDim::Out, 0),
        (
            "{ [x] -> [y] : x >= 0 and y <= -x; [x] -> [y = x] : x < 0 }",
            MapDim::In,
            0,
        ),
        ("{ [x] -> [y] : (x+y) % 3 = 0 }", MapDim::Out, 0),
        ("{ [x] -> [y] : false }", MapDim::Out, 0),
    ];
    for (input, dim, pos) in maps {
        let mut args = stage3b_args(&ctx, "bounds", false, input);
        let map = stage3b_map(&ctx, &args, None);
        let mut result = vec![map.image_is_bounded(), map.dim_is_bounded(dim, pos)];
        for part in map.basic_maps() {
            result.extend([
                part.image_is_bounded(),
                part.dim_is_bounded(dim, pos),
                part.dim_has_lower_bound(dim, pos),
                part.dim_has_upper_bound(dim, pos),
            ]);
        }
        let dim = match dim {
            MapDim::Param => "0",
            MapDim::In => "1",
            MapDim::Out => "2",
        };
        args.extend([dim.into(), pos.to_string()]);
        stage3b_compare_bounds(&args, result.into_iter().collect::<Result<_, _>>().unwrap());
    }
}

fn stage3b_compare_bounds(args: &[String], result: Vec<bool>) {
    let expected = result
        .into_iter()
        .map(|bounded| if bounded { "1" } else { "0" })
        .collect::<Vec<_>>()
        .join(" ");
    assert_eq!(run_oracle(args), expected, "{args:?}");
}

#[test]
fn stage3b_lineality_and_hull_variants_match_c() {
    let ctx = Context::new();
    for (op, input) in [
        ("lineality", "[p] -> { [x,y] : (x-p) % 3 = 0 and y >= x-p }"),
        (
            "combined-lineality",
            "{ [x,y,z] : x = 1 and z >= 2; [x,y,z] : y = 0 and z <= 0 }",
        ),
        ("combined-lineality", "{ [x,y] : false }"),
        (
            "polyhedral",
            "{ [x] : (x % 2 = 0 and 0 <= x <= 6) or (x % 3 = 1 and 4 <= x <= 13) }",
        ),
        (
            "bounded-simple",
            "[p] -> { [x,y] : -10p <= x+10y <= 10p and -10p <= x-10y <= 10p;
                                 [x,y] : -10p <= 10x+y <= 10p and -10p <= 10x-y <= 10p }",
        ),
    ] {
        let mut args = stage3b_args(&ctx, op, true, input);
        let set = stage3b_set(&ctx, &args, None);
        let hull = match op {
            "lineality" => set.basic_sets().next().unwrap().lineality_space(),
            "combined-lineality" => set.combined_lineality_space(),
            "polyhedral" => set.polyhedral_hull(),
            "bounded-simple" => {
                assert!(!set.clone().simple_hull().unwrap().is_bounded().unwrap());
                let result = set.bounded_simple_hull();
                assert!(
                    result.as_ref().is_ok_and(|set| set.is_bounded().unwrap()),
                    "{result:?}"
                );
                result
            }
            _ => unreachable!(),
        }
        .unwrap_or_else(|error| panic!("{args:?}: {error}"));
        stage2d_set(&mut args, &Set::from_basic_set(hull));
        assert_eq!(run_oracle(&args), "1", "{args:?}");
    }
    for (op, input) in [
        ("lineality", "[p] -> { [x] -> [y,z] : y = x+p and z >= y }"),
        (
            "combined-lineality",
            "{ [x] -> [y,z] : x = 1 and z >= 2; [x] -> [y,z] : y = 0 and z <= 0 }",
        ),
        (
            "convex",
            "[p] -> { [x] -> [y] : y = x + floor(p/2); [x] -> [y] : y = x + floor(p/3) + 2 }",
        ),
        (
            "polyhedral",
            "{ [x] -> [y] : (y-x) % 3 = 0 and x <= y <= x+7;
                           [x] -> [y] : (y-x) % 2 = 1 and x+2 <= y <= x+9 }",
        ),
    ] {
        let mut args = stage3b_args(&ctx, op, false, input);
        let map = stage3b_map(&ctx, &args, None);
        let hull = match op {
            "lineality" => map.basic_maps().next().unwrap().lineality_space(),
            "combined-lineality" => map.combined_lineality_space(),
            "convex" => map.convex_hull(),
            "polyhedral" => map.polyhedral_hull(),
            _ => unreachable!(),
        }
        .unwrap_or_else(|error| panic!("{args:?}: {error}"));
        stage2d_map(&mut args, &Map::from_basic_map(hull));
        assert_eq!(run_oracle(&args), "1", "{args:?}");
    }
}

#[test]
fn stage3b_union_hulls_match_c_by_tuple_space() {
    let ctx = Context::new();
    let a = ctx
        .set_space(0, 2)
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "A");
    let b = ctx
        .set_space(0, 1)
        .into_space()
        .set_tuple_name(SpaceTuple::Set, "B");
    let set_a = stage3b_set(
        &ctx,
        &stage3b_args(
            &ctx,
            "convex",
            true,
            "{ A[x,y] : x = 0 and y >= 0; A[x,y] : x = 2 and y <= 2 }",
        ),
        Some(a.clone()),
    );
    let set_b = stage3b_set(
        &ctx,
        &stage3b_args(&ctx, "convex", true, "{ B[y] : y = 1; B[y] : y = 4 }"),
        Some(b.clone()),
    );
    let union = UnionSet::from_set(set_a).add_set(set_b);
    let input = "{ A[x,y] : x = 0 and y >= 0; A[x,y] : x = 2 and y <= 2;
                   B[y] : y = 1; B[y] : y = 4 }";
    for (op, result) in [
        ("union-lineality", union.clone().combined_lineality_space()),
        ("union-polyhedral", union.polyhedral_hull()),
    ] {
        let mut args = stage3b_args(&ctx, op, true, input);
        for (model, space) in [("{ A[x,y] }", a.clone()), ("{ B[y] }", b.clone())] {
            args.push(model.into());
            stage2d_set(
                &mut args,
                &result
                    .clone()
                    .unwrap()
                    .extract_set(SetSpace::try_from_space(space).unwrap()),
            );
        }
        assert_eq!(result.unwrap().len(), 2);
        assert_eq!(run_oracle(&args), "2\n1\n1", "{args:?}");
    }

    let a = ctx
        .map_space(0, 1, 1)
        .into_space()
        .set_tuple_name(SpaceTuple::Out, "A");
    let b = ctx
        .map_space(0, 1, 2)
        .into_space()
        .set_tuple_name(SpaceTuple::Out, "B");
    let map_a = stage3b_map(
        &ctx,
        &stage3b_args(&ctx, "polyhedral", false, "{ [x] -> A[x]; [x] -> A[x+2] }"),
        Some(a.clone()),
    );
    let map_b = stage3b_map(
        &ctx,
        &stage3b_args(
            &ctx,
            "polyhedral",
            false,
            "{ [x] -> B[y,z] : y >= x and z = 1; [x] -> B[y,z] : y >= 2x and z = 2 }",
        ),
        Some(b.clone()),
    );
    let result = UnionMap::from_map(map_a).add_map(map_b).polyhedral_hull();
    let input = "{ [x] -> A[x]; [x] -> A[x+2];
                   [x] -> B[y,z] : y >= x and z = 1; [x] -> B[y,z] : y >= 2x and z = 2 }";
    let mut args = stage3b_args(&ctx, "union-polyhedral", false, input);
    for (model, space) in [("{ [x] -> A[y] }", a), ("{ [x] -> B[y,z] }", b)] {
        args.push(model.into());
        stage2d_map(
            &mut args,
            &result
                .clone()
                .unwrap()
                .extract_map(MapSpace::try_from_space(space).unwrap()),
        );
    }
    assert_eq!(result.unwrap().len(), 2);
    assert_eq!(run_oracle(&args), "2\n1\n1", "{args:?}");
}

#[test]
fn stage3b_set_and_union_duals_match_c() {
    let ctx = Context::new();
    let a = ctx
        .set_space(1, 1)
        .into_space()
        .set_dim_name(SpaceDim::Param, 0, "p")
        .set_dim_name(SpaceDim::Set, 0, "x")
        .set_tuple_name(SpaceTuple::Set, "A");
    let b = a.clone().set_tuple_name(SpaceTuple::Set, "B");
    let input_a = "[p] -> { rat: A[x] : p <= x <= p+2 }";
    let input_b = "[p] -> { rat: B[x] : p+1 <= x <= p+3 }";
    let set_a = stage3b_set(
        &ctx,
        &stage3b_args(&ctx, "coefficients", true, input_a),
        Some(a.clone()),
    );
    let set_b = stage3b_set(
        &ctx,
        &stage3b_args(&ctx, "coefficients", true, input_b),
        Some(b.clone()),
    );
    let union = UnionSet::from_set(set_a).add_set(set_b);
    let coeff = union.clone().coefficients();
    assert_eq!(coeff.clone().unwrap().parameter_space().n_param(), 0);
    assert_eq!(coeff.clone().unwrap().len(), 2);
    let mut args = stage3b_args(
        &ctx,
        "union-coefficients",
        true,
        "[p] -> { rat: A[x] : p <= x <= p+2; rat: B[x] : p+1 <= x <= p+3 }",
    );
    for (model, name) in [
        ("{ coefficients[[c_cst, c_p] -> A[c_x]] }", "A"),
        ("{ coefficients[[c_cst, c_p] -> B[c_x]] }", "B"),
    ] {
        args.push(model.into());
        let entry = coeff
            .clone()
            .unwrap()
            .entries()
            .find(|entry| {
                entry
                    .space()
                    .clone()
                    .try_into_set()
                    .unwrap()
                    .unwrap()
                    .range()
                    .as_space()
                    .tuple_name(SpaceTuple::Set)
                    == Some(name)
            })
            .unwrap();
        stage2d_set(&mut args, &entry);
    }
    assert_eq!(run_oracle(&args), "2\n1\n1", "{args:?}");

    let solutions = coeff.unwrap().solutions();
    assert!(solutions.clone().unwrap().is_equal(&union).unwrap());
    let mut args = stage3b_args(
        &ctx,
        "union-solutions",
        true,
        "{ rat: coefficients[[c_cst,c_p] -> A[c_x]] : c_p+c_x = 0 and
                c_cst >= 0 and c_cst+2c_x >= 0;
           rat: coefficients[[c_cst,c_p] -> B[c_x]] : c_p+c_x = 0 and
                c_cst+c_x >= 0 and c_cst+3c_x >= 0 }",
    );
    for (model, space) in [("[p] -> { A[x] }", a), ("[p] -> { B[x] }", b)] {
        args.push(model.into());
        stage2d_set(
            &mut args,
            &solutions
                .clone()
                .unwrap()
                .extract_set(SetSpace::try_from_space(space).unwrap()),
        );
    }
    assert_eq!(run_oracle(&args), "2\n1\n1", "{args:?}");

    let mut args = stage3b_args(
        &ctx,
        "coefficients",
        true,
        "{ [x] : 0 <= x <= 2; [x] : 4 <= x <= 5 }",
    );
    let result = stage3b_set(&ctx, &args, None).coefficients();
    stage2d_set(&mut args, &Set::from_basic_set(result.unwrap()));
    assert_eq!(run_oracle(&args), "1", "{args:?}");

    let space = MapSpace::anonymous(&ctx, 0, 1, 1).wrap().into_space();
    let mut args = stage3b_args(
        &ctx,
        "solutions",
        true,
        "{ [[c] -> [a]] : c >= 0 and a = 1;
        [[c] -> [a]] : c >= 0 and a = -1 }",
    );
    let result = stage3b_set(&ctx, &args, Some(space)).solutions();
    stage2d_set(&mut args, &Set::from_basic_set(result.unwrap()));
    assert_eq!(run_oracle(&args), "1", "{args:?}");
}

fn stage3c_oracle(op: &str, input: &str, position: Option<usize>) -> String {
    let mut args = ["STAGE3C", op, input].map(str::to_owned).to_vec();
    args.extend(position.map(|pos| pos.to_string()));
    run_oracle(&args)
}

fn stage3c_space(ctx: &Context, line: &str) -> Space {
    let mut fields = line.split('|');
    let kind = fields.next().unwrap();
    let mut dims = fields
        .next()
        .unwrap()
        .split(',')
        .map(|n| n.parse().unwrap());
    let [params, inputs, outputs] = std::array::from_fn(|_| dims.next().unwrap());
    let mut space = match kind {
        "M" => ctx.map_space(params, inputs, outputs).into_space(),
        "S" => ctx.set_space(params, outputs).into_space(),
        "P" => ctx.params_space(params),
        _ => panic!("unexpected space kind {kind}"),
    };
    let mut tuples = fields.next().unwrap().split(',');
    let input = tuples.next().unwrap();
    let output = tuples.next().unwrap();
    if kind == "M" && input != "-" {
        space = space.set_tuple_name(SpaceTuple::In, input);
    }
    if kind != "P" && output != "-" {
        space = space.set_tuple_name(
            if kind == "M" {
                SpaceTuple::Out
            } else {
                SpaceTuple::Set
            },
            output,
        );
    }
    let out_dim = if kind == "M" {
        SpaceDim::Out
    } else {
        SpaceDim::Set
    };
    for (dim, names) in [SpaceDim::Param, SpaceDim::In, out_dim]
        .into_iter()
        .zip(fields)
    {
        for (i, name) in names.split(',').enumerate() {
            if !name.is_empty() && name != "-" {
                space = space.set_dim_name(dim, i, name);
            }
        }
    }
    space
}

fn stage3c_input(
    ctx: &Context,
    input: &str,
    is_set: bool,
) -> (Space, Vec<BasicMap>, Vec<BasicSet>) {
    let op = if is_set { "input-set" } else { "input-map" };
    let output = stage3c_oracle(op, input, None);
    let (space, rows) = output.split_once('\n').unwrap();
    stage3_relation_rows(ctx, rows, is_set, Some(stage3c_space(ctx, space)))
}

fn stage3c_set(ctx: &Context, input: &str) -> Set {
    let (space, _, sets) = stage3c_input(ctx, input, true);
    sets.into_iter().fold(
        Set::empty(SetSpace::try_from_space(space).unwrap()),
        Set::add_basic_set,
    )
}

fn stage3c_map(ctx: &Context, input: &str) -> Map {
    let (space, maps, _) = stage3c_input(ctx, input, false);
    maps.into_iter().fold(
        Map::empty(MapSpace::try_from_space(space).unwrap()),
        Map::add_basic_map,
    )
}

fn stage3c_aff(space: Space, line: &str) -> Aff {
    let ctx = space.ctx().clone();
    let mut values = line.split_whitespace().map(|n| n.parse::<i64>().unwrap());
    let n = usize::try_from(values.next().unwrap()).unwrap();
    let denominator = values.next().unwrap();
    let width = 1 + space.total_dim() + n;
    let coefficients = ctx.int_vec(values.by_ref().take(width));
    let divisions: Vec<_> = (0..n)
        .map(|_| values.by_ref().take(width + 1).collect::<Vec<_>>())
        .collect();
    let divisions: Vec<_> = divisions.iter().map(Vec::as_slice).collect();
    let local = Stage2Basic {
        div: &divisions,
        ..Stage2Basic::map(0, 0)
    }
    .local(space);
    assert!(values.next().is_none());
    if denominator == 0 {
        Aff::nan_on_domain(local)
    } else {
        Aff::from_coefficients(local, denominator, coefficients)
    }
}

#[test]
fn stage3c_strides_match_c() {
    let ctx = Context::new();
    for (is_set, text, pos) in [
        (true, "{ [x] : 0 <= x <= 10 }", 0),
        (true, "{ [x] : x mod 6 = 2 }", 0),
        (true, "{ [x] : x mod 6 = 2 and x mod 10 = 6 }", 0),
        (true, "[p] -> { [x] : (x-p) mod 4 = 1 }", 0),
        (true, "{ [x,y] : (x-y) mod 5 = 2 }", 0),
        (true, "{ [x] : x = 17 }", 0),
        (
            false,
            "[p] -> { D[x] -> R[y,z] : (z-x-p) mod 6 = 1 and y = x }",
            1,
        ),
        (false, "{ D[x] -> R[y] : (y-2x) mod 4 = 1 }", 0),
    ] {
        let op = if is_set { "stride-set" } else { "stride-map" };
        let output = stage3c_oracle(op, text, Some(pos));
        let mut lines = output.lines();
        let stride = ctx.val(lines.next().unwrap().parse::<i64>().unwrap());
        let info = if is_set {
            let set = stage3c_set(&ctx, text);
            let c_stride = lines.next().unwrap().parse::<i64>().unwrap();
            assert_eq!(set.stride(pos).unwrap().to_i64(), Some(c_stride), "{text}");
            set.stride_info(pos)
        } else {
            stage3c_map(&ctx, text).range_stride_info(pos)
        };
        assert_eq!(info.clone().unwrap().stride(), stride, "{text}");
        let reference = stage3c_aff(
            info.clone().unwrap().offset().local_space().space().clone(),
            lines.next().unwrap(),
        );
        let actual = info.unwrap().offset().clone();
        let actual = PwAff::from_aff(actual.mod_val(&stride));
        let reference = PwAff::from_aff(reference.mod_val(&stride));
        assert!(actual.is_equal(&reference).unwrap(), "{text}");
    }
}

#[test]
fn stage3c_fixed_boxes_match_c() {
    let ctx = Context::new();
    for text in [
        "{ S[x, y] : 0 <= x, y < 10 }",
        "[N] -> { S[x, y] : N <= x, y < N + 10 }",
        "{ S[x, y] : 0 <= x + y, x - y < 10 }",
        "{ [i=0:10] : exists (e0, e1: 3e1 >= 1 + 2e0 and 8e1 <= -1 + 5i - 5e0 and 2e1 >= 1 + 2i - 5e0) }",
        "[N] -> { [w = 0:17] : exists (e0: w < 2N and -1 + w <= e0 <= w and 2e0 >= N + w and w <= 2e0 <= 15 + w) }",
        "[N] -> { [N//2:N//2+4] }",
        "[N] -> { [N//2+N//3:N//2+N//3+4] }",
        "[N] -> { [a=0:59, b=0:1] : 15N - a <= 60b <= 59 + 15N - a and -22 + 20b <= 20*floor((-1 + 15N - a)/60) < 20b and 60*floor((-1 + 15N - a)/60) <= -46 + 15N - a }",
        "{ [i=-3:7] : i mod 4 = 0 }",
        "[N] -> { [i, N - 4i] : -14 + N <= 16i <= 1 + N }",
        "{ S[x] : x >= 0 }",
        "{ S[x] : 1 = 0 }",
        "{ [] }",
    ] {
        let set = stage3c_set(&ctx, text);
        let hull = set
            .simple_fixed_box_hull()
            .unwrap_or_else(|e| panic!("{text}: {e}"));
        stage3c_compare_box(&hull, "box-set", text);
        stage3c_compare_box(&set.lattice_tile().unwrap(), "tile-set", text);
    }
    for text in [
        "{ [N] -> [i, N - 4i] : -14 + N <= 16i <= 1 + N }",
        "{ [N] -> [i, j] : 4j = N - i and -1 + 3N <= 4i <= 14 + 3N }",
        "[p] -> { D[x] -> R[y] : p+x <= y }",
        "[p] -> { D[x] -> R[y,z] : (y-p-x) mod 4 = 0 and z = x }",
        "{ D[x] -> R[] : x >= 0 }",
    ] {
        let map = stage3c_map(&ctx, text);
        let hull = map
            .range_simple_fixed_box_hull()
            .unwrap_or_else(|e| panic!("{text}: {e}"));
        stage3c_compare_box(&hull, "box-map", text);
        stage3c_compare_box(&map.range_lattice_tile().unwrap(), "tile-map", text);
    }
}

fn stage3c_compare_box(actual: &isl::FixedBox, op: &str, text: &str) {
    let output = stage3c_oracle(op, text, None);
    let mut lines = output.lines();
    let valid = lines.next().unwrap() == "1";
    assert_eq!(actual.is_valid(), valid, "{op} {text}");
    let space = stage3c_space(actual.ctx(), lines.next().unwrap());
    let size_space = stage3c_space(actual.ctx(), lines.next().unwrap());
    assert_eq!(*actual.space(), space, "{op} {text}");
    assert_eq!(*actual.size().space(), size_space, "{op} {text}");
    let n = size_space.dim(SpaceDim::Set).unwrap();
    assert_eq!(actual.size().len(), n);
    let domain = space
        .clone()
        .try_into_map()
        .map_or_else(Space::params, |map| map.domain().into_space());
    let mut offsets = Vec::new();
    for position in 0..n {
        let size = lines.next().unwrap();
        if size == "+inf" {
            assert!(actual.size().at(position).is_infinity(), "{op} {text}");
        } else {
            assert_eq!(
                actual.size().at(position).to_i64(),
                Some(size.parse().unwrap()),
                "{op} {text}"
            );
        }
        offsets.push(stage3c_aff(domain.clone(), lines.next().unwrap()));
    }
    assert!(lines.next().is_none());
    let reference = MultiAff::new_in_space(space, offsets);
    if valid {
        let actual = PwMultiAff::from_multi_aff(actual.offset().clone());
        let reference = PwMultiAff::from_multi_aff(reference);
        assert!(
            actual.is_equal(&reference).unwrap(),
            "{op} {text}\n{actual:?}\n{reference:?}"
        );
    }
}

fn stage3c_point_key(point: &Point) -> String {
    let space = point.space();
    let mut key = format!(
        "{}|{}",
        if space.is_params() { "P" } else { "S" },
        space.tuple_name(SpaceTuple::Set).unwrap_or("-"),
    );
    for (dim, count) in [
        (SetDim::Param, space.n_param()),
        (SetDim::Set, space.dim(SpaceDim::Set).unwrap_or(0)),
    ] {
        for i in 0..count {
            use std::fmt::Write as _;
            write!(&mut key, "|{}", point.coordinate(dim, i).to_i64().unwrap()).unwrap();
        }
    }
    key
}

#[test]
fn stage3c_scans_match_c() {
    let ctx = Context::new();
    for text in [
        "{ [] }",
        "{ : }",
        "{ [] : 1 = 0 }",
        "{ : 1 = 0 }",
        "{ [x] : 1 = 0 }",
        "{ [x] : -3 <= x <= 8 }",
        "{ [x,y] : 0 <= x <= 30 and 0 <= y-20x <= 2 }",
        "{ [x,y,z] : 0 <= x <= 10 and 0 <= y-20x <= 2 and 1 <= z-15y <= 3 }",
        "{ [x] : -3 <= x <= 12 and x mod 3 = 1 }",
        "{ [x] : exists e0: 0 <= e0 <= 3 and 0 <= x <= 1 }",
        "{ [x] : 0 <= x <= 4; [x] : 2 <= x <= 8 }",
        "[p] -> { [x] : 0 <= p <= 2 and p <= x <= p + 2 }",
        "[p] -> { : 0 <= p <= 2 }",
    ] {
        let set = stage3c_set(&ctx, text);
        let output = stage3c_oracle("scan-set", text, None);
        let mut lines = output.lines();
        let count = lines.next().unwrap().parse::<i64>().unwrap();
        let mut points = Vec::new();
        for point in set.points().unwrap() {
            points.push(stage3c_point_key(&point.unwrap()));
        }

        points.sort_unstable();
        let mut expected: Vec<_> = lines.collect();
        expected.sort_unstable();
        assert_eq!(points, expected, "{text}");
        assert_eq!(set.count_val().unwrap().to_i64(), Some(count), "{text}");
        assert_eq!(
            set.count_upto(4).unwrap().to_i64(),
            Some(count.min(4)),
            "{text}"
        );
        if set.n_basic_set() == 1 {
            let basic = set.basic_sets().next().unwrap();
            let mut basic_points = Vec::new();
            for point in basic.points().unwrap() {
                basic_points.push(stage3c_point_key(&point.unwrap()));
            }
            basic_points.sort_unstable();
            assert_eq!(basic_points, expected, "{text}");
            assert_eq!(basic.count_val().unwrap().to_i64(), Some(count), "{text}");
            assert_eq!(
                basic.count_upto(4).unwrap().to_i64(),
                Some(count.min(4)),
                "{text}"
            );
        }
    }

    let text = "{ A[x] : 0 <= x <= 2; B[x,y] : 0 <= x,y <= 1; C[] }";
    let union = [
        "{ A[x] : 0 <= x <= 2 }",
        "{ B[x,y] : 0 <= x,y <= 1 }",
        "{ C[] }",
    ]
    .into_iter()
    .fold(UnionSet::empty(ctx.params_space(0)), |u, member| {
        u.add_set(stage3c_set(&ctx, member))
    });
    let mut actual = Vec::new();
    for set in union.entries() {
        for point in set.points().unwrap() {
            actual.push(stage3c_point_key(&point.unwrap()));
        }
    }
    actual.sort_unstable();
    let output = stage3c_oracle("scan-union", text, None);
    let mut expected: Vec<_> = output.lines().collect();
    expected.sort_unstable();
    assert_eq!(actual, expected);
    assert_eq!(
        union.count_val().unwrap().to_u64(),
        Some(expected.len() as u64)
    );
}

const STAGE3C_VERTICES: &[&str] = &[
    "{ A[t, i] : t = 12 and i >= 4 and i <= 12 }",
    "{ A[t, i] : t = 14 and i = 1 }",
    "[n, m] -> { [a, b, c] : b <= a and a <= n and b > 0 and c >= b and c <= m and m <= n and m > 0 }",
    "[N, M] -> { [a, b] : M >= 3 and 9 + 3M <= a <= 29 + 2N + 11M and 2b >= M + a and 5 - 2N - M + a <= 2b <= 3 + a and 3b >= 15 + a }",
];

const STAGE3C_CHAMBERS: &[&str] = &[
    // The chamber fixture in isl_test.c, followed by additional arrangements.
    "[A, B, C] -> { [x, y, z] : x >= 0 and y >= 0 and y <= A - x and z >= 0 and z <= C - y and z <= B - x - y }",
    "[p] -> { [x] : 0 <= x <= p and x <= 5-p }",
    "[p] -> { [x] : x >= p and x >= -p and x <= 5 }",
    "[p] -> { [x,y] : 0 <= x,y <= p }",
    "[p] -> { [x,y] : 0 <= x,y <= 4 and x+y <= p }",
    "[p,q] -> { [x,y] : 0 <= x <= p and 0 <= y <= q and x+y <= 4 }",
    "[p,q] -> { [x,y] : 0 <= x,y and x+y <= p and x+2y <= q }",
    "[p] -> { [x,y] : 0 <= x,y <= 5 and p <= x+y <= p+4 }",
    "[p,q] -> { [x] : x >= p and x >= q and x >= 0 and x <= 9 }",
    "[p] -> { [x,y,z] : 0 <= x,y,z <= p }",
    "{ [x,y] : 0 <= x,y <= 4 and 1 <= x+y <= 7 }",
];

struct Stage3cChamber {
    domain: Set,
    ids: Vec<usize>,
    simplices: Vec<Vec<usize>>,
}

fn stage3c_chamber_domain(ctx: &Context, params: &Space, rows: &str, rational: bool) -> Set {
    let (_, _, parts) = stage3_relation_rows(ctx, rows, true, Some(params.clone()));
    parts.into_iter().fold(
        Set::empty(SetSpace::try_from_space(params.clone()).unwrap()),
        |set, part| set.add_basic_set(part.set_rational(rational)),
    )
}

fn stage3c_vertex_match(
    vertices: &isl::Vertices,
    params: &Space,
    body: &str,
    n: usize,
    used: &[usize],
) -> usize {
    let mut lines = body.lines();
    let offsets = lines
        .by_ref()
        .take(n)
        .map(|line| stage3c_aff(params.clone(), line))
        .collect();
    let reference = MultiAff::new_in_space(vertices.source().space().clone(), offsets);
    let domain = stage3c_chamber_domain(
        vertices.ctx(),
        params,
        &lines.collect::<Vec<_>>().join("\n"),
        false,
    );
    let reference = PwMultiAff::from_piece(domain.clone(), reference);
    (0..vertices.n_vertex())
        .find(|id| {
            if used.contains(id) {
                return false;
            }
            let vertex = vertices.vertex(*id);
            let activity = Set::from_basic_set(vertex.domain().unwrap());
            activity.is_equal(&domain).unwrap()
                && PwMultiAff::from_piece(activity, vertex.expr().unwrap())
                    .unwrap()
                    .is_equal(reference.clone().unwrap())
                    .unwrap()
        })
        .unwrap_or_else(|| panic!("missing Rust vertex for {reference:?}"))
}

fn stage3c_read_chambers(
    vertices: &isl::Vertices,
    output: &str,
    params: &Space,
) -> (Vec<Stage3cChamber>, Vec<Set>) {
    let mut ids = Vec::new();
    let mut chambers: Vec<Stage3cChamber> = Vec::new();
    let mut disjoint = Vec::new();
    let translate = |fields: std::str::SplitWhitespace<'_>, ids: &[usize]| {
        let mut vertices: Vec<_> = fields.map(|id| ids[id.parse::<usize>().unwrap()]).collect();
        vertices.sort_unstable();
        vertices
    };
    for section in output.split('@').skip(1) {
        let (header, body) = section.split_once('\n').unwrap_or((section, ""));
        let mut fields = header.split_whitespace();
        match fields.next().unwrap() {
            "vertex" => {
                let id = fields.next().unwrap().parse::<usize>().unwrap();
                assert_eq!(id, ids.len());
                let n = fields.next().unwrap().parse::<usize>().unwrap();
                ids.push(stage3c_vertex_match(vertices, params, body, n, &ids));
            }
            "cell" => chambers.push(Stage3cChamber {
                domain: stage3c_chamber_domain(vertices.ctx(), params, body, true),
                ids: translate(fields, &ids),
                simplices: Vec::new(),
            }),
            "simplex" => chambers
                .last_mut()
                .unwrap()
                .simplices
                .push(translate(fields, &ids)),
            "disjoint" => {
                disjoint.push(stage3c_chamber_domain(vertices.ctx(), params, body, false));
            }
            kind => panic!("unknown vertex record {kind}"),
        }
    }
    assert_eq!(ids.len(), vertices.n_vertex());
    (chambers, disjoint)
}

#[test]
fn stage3c_vertices_and_chambers_match_c() {
    let ctx = Context::new();
    for &text in STAGE3C_VERTICES.iter().chain(STAGE3C_CHAMBERS) {
        let (_, _, mut sets) = stage3c_input(&ctx, text, true);
        let source = sets.pop().unwrap();
        let vertices = source
            .compute_vertices()
            .unwrap_or_else(|e| panic!("{text}: {e}"));
        assert_eq!(vertices.source().space(), source.space(), "{text}");
        assert!(vertices.source().is_rational(), "{text}");
        let params = source.space().clone().params();
        let output = stage3c_oracle("vertices", text, None);
        let mut header = output
            .lines()
            .next()
            .unwrap()
            .split_whitespace()
            .map(|v| v.parse::<usize>().unwrap());
        assert_eq!(vertices.n_vertex(), header.next().unwrap(), "{text}");
        assert_eq!(vertices.n_cell(), header.next().unwrap(), "{text}");
        let dimension = header.next().unwrap();

        let compressed = dimension < source.space().dim(SpaceDim::Set).unwrap_or(0);
        let (mut chambers, expected_disjoint) = stage3c_read_chambers(&vertices, &output, &params);
        let empty = Set::empty(SetSpace::try_from_space(params).unwrap());
        let mut covered = empty.clone();
        vertices
            .foreach_cell(|cell| {
                assert!(cell.domain().is_rational(), "{text}");
                let domain = Set::from_basic_set(cell.domain().clone());
                let mut ids = Vec::new();
                cell.foreach_vertex(|vertex| {
                    ids.push(vertex.id());
                    Ok(())
                })
                .unwrap();
                ids.sort_unstable();
                let index = chambers
                    .iter()
                    .position(|r| r.ids == ids && r.domain.is_equal(&domain).unwrap())
                    .unwrap_or_else(|| panic!("missing chamber {domain:?} {ids:?} for {text}"));
                let mut reference = chambers.swap_remove(index);
                let mut simplices = Vec::new();
                cell.foreach_simplex(|simplex| {
                    assert_eq!(simplex.vertex_ids().len(), dimension + 1, "{text}");
                    assert!(simplex.domain().plain_is_equal(cell.domain()));
                    let mut ids = simplex.vertex_ids().to_vec();
                    ids.sort_unstable();
                    simplices.push(ids);
                    Ok(())
                })
                .unwrap();
                simplices.sort_unstable();
                reference.simplices.sort_unstable();
                assert_eq!(simplices, reference.simplices, "{text}");
                covered = covered.clone().union(domain).unwrap();
                stage3c_check_slice(&source, &cell, text, compressed);
                Ok(())
            })
            .unwrap();
        assert!(chambers.is_empty(), "{text}");
        // C exposes integer-tightened constraints when its compression
        // makes implicit equalities explicit.
        let projected = if compressed {
            source.detect_equalities().unwrap()
        } else {
            source
        }
        .set_rational(true)
        .params()
        .unwrap();
        assert!(
            Set::from_basic_set(projected).is_equal(&covered).unwrap(),
            "{text}"
        );

        let mut disjoint: Vec<Set> = Vec::new();
        vertices
            .foreach_disjoint_cell(|cell| {
                assert!(!cell.domain().is_rational(), "{text}");
                let domain = Set::from_basic_set(cell.domain().clone());
                assert!(
                    disjoint.iter().all(|other| domain
                        .clone()
                        .intersect(other.clone())
                        .unwrap()
                        .is_empty()
                        .unwrap()),
                    "{text}"
                );
                disjoint.push(domain);
                Ok(())
            })
            .unwrap();
        assert_eq!(disjoint.len(), expected_disjoint.len(), "{text}");
        let actual = disjoint
            .into_iter()
            .fold(empty.clone(), |a, b| a.union(b).unwrap());
        let expected = expected_disjoint
            .into_iter()
            .fold(empty, |a, b| a.union(b).unwrap());
        assert!(actual.is_equal(&expected).unwrap(), "{text}");
    }
}

fn stage3c_check_slice(source: &BasicSet, cell: &isl::Cell, text: &str, compressed: bool) {
    let sample = cell
        .domain()
        .clone()
        .set_rational(false)
        .sample_point()
        .unwrap()
        .unwrap();
    assert!(!sample.is_void());
    assert!(cell.domain().contains_point(&sample).unwrap());
    let mut slice = source.clone().set_rational(true);
    for i in 0..source.space().n_param() {
        slice = slice
            .fix_val(SetDim::Param, i, sample.coordinate(SetDim::Param, i))
            .unwrap();
    }
    let mut vertices = Set::empty(source.set_space());
    cell.foreach_vertex(|vertex| {
        let local = LocalSpace::from(source.space().clone());
        let expr = vertex.expr().unwrap();
        let mut point = BasicSet::universe(source.set_space()).set_rational(true);
        for i in 0..source.space().n_param() {
            point = point
                .fix_val(SetDim::Param, i, sample.coordinate(SetDim::Param, i))
                .unwrap();
        }
        for (i, aff) in expr.iter().enumerate() {
            let value = aff.eval(&sample);
            let mut row = vec![0; 1 + source.space().total_dim()];
            row[0] = -value.numerator().unwrap().to_i64().unwrap();
            row[1 + source.space().n_param() + i] = value.denominator().unwrap().to_i64().unwrap();
            point = point.add_constraint(Constraint::new(
                local.clone(),
                ConstraintKind::Equality,
                source.ctx().int_vec(row),
            ));
        }
        vertices = vertices.clone().add_basic_set(point);
        Ok(())
    })
    .unwrap();
    let hull = vertices.convex_hull().unwrap().set_rational(true);
    assert!(
        Set::from_basic_set(slice.clone().set_rational(!compressed))
            .is_equal(Set::from_basic_set(hull.clone().set_rational(!compressed)))
            .unwrap(),
        "{text} at {:?}\nslice: {:?}\nhull: {:?}",
        (0..sample.space().n_param())
            .map(|i| sample.coordinate(SetDim::Param, i))
            .collect::<Vec<_>>(),
        slice.constraints(),
        hull.constraints(),
    );
}

#[test]
fn stage3c_errors_quota_and_cancellation() {
    let ctx = Context::new();
    let bounded = stage3c_set(&ctx, "{ [x,y] : 0 <= x <= 100 and 0 <= y-20x <= 2 }");
    let source = bounded.basic_sets().next().unwrap();
    let unbounded = stage3c_set(&ctx, "{ [x,y] : x >= 0 and y >= x }");
    let params = stage3c_set(&ctx, "[p] -> { : p >= 0 }");
    let divisions = stage3c_set(&ctx, "{ [x] : exists e0: 2e0 = x and 0 <= x <= 4 }");
    let map = stage3c_map(&ctx, "{ [x] -> [y] : y >= x }");

    assert!(matches!(
        unbounded.count_val(),
        Err(isl::ScanError::Unbounded)
    ));
    assert!(matches!(unbounded.points(), Err(isl::ScanError::Unbounded)));
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| divisions
            .basic_sets()
            .next()
            .unwrap()
            .compute_vertices()))
        .is_err()
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| bounded.stride_info(2))).is_err()
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| params.stride_info(0))).is_err()
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| map.range_stride_info(1)))
            .is_err()
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(
            || params.simple_fixed_box_hull()
        ))
        .is_err()
    );
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| params.lattice_tile())).is_err()
    );
    for invalid in [ctx.val(-1), ctx.val(1) / 2, ctx.val_infty(), ctx.val_nan()] {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| bounded.count_upto(invalid)))
                .is_err()
        );
    }

    let hull = bounded.simple_fixed_box_hull().unwrap();
    assert!(hull.plain_is_equal(&bounded.simple_fixed_box_hull().unwrap()));
    assert!(!hull.plain_is_equal(&divisions.simple_fixed_box_hull().unwrap()));
    assert!(
        !unbounded
            .simple_fixed_box_hull()
            .unwrap()
            .plain_is_equal(&unbounded.simple_fixed_box_hull().unwrap())
    );

    assert_eq!(bounded.points().unwrap().take(1).count(), 1);

    assert!(matches!(
        ctx.with_max_operations(3, |_| bounded.count_val()),
        Err(isl::ScanError::Limit(isl::LimitError::QuotaExceeded { .. }))
    ));
    for result in [
        ctx.with_max_operations(3, |_| bounded.simple_fixed_box_hull().map(drop)),
        ctx.with_max_operations(3, |_| source.compute_vertices().map(drop)),
    ] {
        assert!(matches!(result, Err(isl::LimitError::QuotaExceeded { .. })));
    }
    ctx.cancel_token().cancel();
    assert!(matches!(
        bounded.count_val(),
        Err(isl::ScanError::Limit(isl::LimitError::Aborted))
    ));
    assert_eq!(
        bounded.simple_fixed_box_hull().unwrap_err(),
        isl::LimitError::Aborted
    );
    assert_eq!(
        source.compute_vertices().unwrap_err(),
        isl::LimitError::Aborted
    );
    let other = Context::new();
    let other_max = other.val(1);
    let other_box = stage3c_set(&other, "{ [x,y] : 0 <= x,y <= 4 }").simple_fixed_box_hull();
    for compare in [
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            drop(source.count_upto(&other_max));
        })),
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            drop(bounded.count_upto(&other_max));
        })),
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = hull.plain_is_equal(&other_box.unwrap());
        })),
    ] {
        assert!(compare.is_err());
    }
}

#[test]
fn stage3c_vertex_zero_dimensional_and_integral_activity() {
    let ctx = Context::new();
    for text in [
        "{ [] }",
        "[p] -> { : p >= 0 }",
        "[p, q] -> { [] : 3p >= 1 and 3q >= 1 and p + q <= 1 }",
        "[p] -> { [x] : 2x = p }",
        "[p,q] -> { [x] : 2p=q and 0 <= x <= p and x <= 10-p }",
    ] {
        let (_, _, mut sets) = stage3c_input(&ctx, text, true);
        let source = sets.pop().unwrap();
        let vertices = source
            .compute_vertices()
            .unwrap_or_else(|e| panic!("{text}: {e}"));
        let params = source.space().clone().params();
        let output = stage3c_oracle("vertices", text, None);
        let (cells, disjoint) = stage3c_read_chambers(&vertices, &output, &params);
        assert_eq!(vertices.n_cell(), cells.len(), "{text}");
        let mut count = 0;
        vertices
            .foreach_vertex(|vertex| {
                assert_eq!(vertex.id(), count);
                assert!(vertex.set().is_rational());
                assert!(!vertex.domain().unwrap().is_rational());
                count += 1;
                Ok(())
            })
            .unwrap();
        assert_eq!(count, vertices.n_vertex());
        let mut actual = Vec::new();
        vertices
            .foreach_disjoint_cell(|cell| {
                actual.push(Set::from_basic_set(cell.domain().clone()));
                Ok(())
            })
            .unwrap();
        assert_eq!(actual.len(), disjoint.len());
        assert!(
            actual
                .iter()
                .all(|a| disjoint.iter().any(|c| a.is_equal(c).unwrap())),
            "{text}"
        );
    }

    let space = ctx.set_space(0, 1);
    let empty = BasicSet::empty(space).compute_vertices();
    assert_eq!(
        (
            empty.clone().unwrap().n_vertex(),
            empty.clone().unwrap().n_cell()
        ),
        (0, 0)
    );
    empty
        .clone()
        .unwrap()
        .foreach_vertex(|_| panic!("empty geometry has a vertex"))
        .unwrap();
    empty
        .clone()
        .unwrap()
        .foreach_cell(|_| panic!("empty geometry has a chamber"))
        .unwrap();
    empty
        .unwrap()
        .foreach_disjoint_cell(|_| panic!("empty geometry has a disjoint chamber"))
        .unwrap();
}

#[test]
fn stage3c_unknown_locals_large_counts_and_lower_dimensional_simplices() {
    let ctx = Context::new();
    let local = LocalSpace::from(ctx.set_space(0, 1)).add_unknown();
    let basic = BasicSet::from_constraints(
        local.clone(),
        [[0, 1, 0], [1, -1, 0], [0, 0, 1], [3, 0, -1]]
            .into_iter()
            .map(|row| Constraint::inequality(local.clone(), ctx.int_vec(row)))
            .collect(),
    );
    assert_eq!(basic.local_space().n_div(), 1);
    assert_eq!(basic.count_val().unwrap(), ctx.val(2));
    let mut points = Vec::new();
    for point in basic.points().unwrap() {
        points.push(point.unwrap().coordinate(SetDim::Set, 0).to_i64().unwrap());
    }
    points.sort_unstable();
    assert_eq!(points, [0, 1]);

    let space = ctx.set_space(0, 1);
    let large = ctx.val(1u128 << 100);
    let interval = BasicSet::universe(space.clone())
        .lower_bound_si(SetDim::Set, 0, 0)
        .unwrap()
        .upper_bound_val(SetDim::Set, 0, &large);
    assert_eq!(interval.clone().unwrap().count_val().unwrap(), &large + 1);
    assert_eq!(interval.unwrap().count_upto(&large).unwrap(), large);

    let local = LocalSpace::from(ctx.set_space(0, 2));
    let empty = BasicSet::from_constraints(
        local.clone(),
        vec![Constraint::equality(local, ctx.int_vec([-1, 2, 0]))],
    );
    assert_eq!(empty.count_val().unwrap(), ctx.val(0));

    let text = "[p] -> { [x,y,z] : z=x+y and 0 <= x,y <= p }";
    let (_, _, mut sets) = stage3c_input(&ctx, text, true);
    let vertices = sets.pop().unwrap().compute_vertices();
    let mut simplices = Vec::new();
    vertices
        .unwrap()
        .cell(0)
        .foreach_simplex(|cell| {
            assert_eq!(cell.vertex_ids().len(), 3);
            simplices.push(cell.vertex_ids().to_vec());
            Ok(())
        })
        .unwrap();
    assert_eq!(simplices.len(), 2);
    assert_eq!(
        simplices
            .into_iter()
            .flatten()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        4
    );
}

// The operations and inputs in upstream isl_test.c test_closure.
const STAGE3D_CLOSURES: &[(&str, &str, &str)] = &[
    (
        "COCOA example 1 power",
        "power",
        r"[n] -> { [i,j] -> [i2,j2] : i2 = i + 1 and j2 = j + 1 and 1 <= i and i < n and 1 <= j and j < n
        or i2 = i + 1 and j2 = j - 1 and 1 <= i and i < n and 2 <= j and j <= n }",
    ),
    (
        "COCOA example 1 closure",
        "closure",
        r"[n] -> { [i,j] -> [i2,j2] : i2 = i + 1 and j2 = j + 1 and 1 <= i and i < n and 1 <= j and j < n
        or i2 = i + 1 and j2 = j - 1 and 1 <= i and i < n and 2 <= j and j <= n }",
    ),
    (
        "One-dimensional chain",
        "closure",
        r"[n] -> { [x] -> [y] : y = x + 1 and 0 <= x and x <= n and  0 <= y and y <= n }",
    ),
    (
        "COCOA example 2",
        "closure",
        r"[n] -> { [i,j] -> [i2,j2] : i2 = i + 2 and j2 = j + 2 and 1 <= i and i < n - 1 and 1 <= j and j
        < n - 1 or i2 = i + 2 and j2 = j - 2 and 1 <= i and i < n - 1 and 3 <= j and j <= n }",
    ),
    (
        "COCOA Figure 2 left",
        "closure",
        r"[n] -> { [i,j] -> [i2,j2] : i2 = i + 2 and j2 = j and i <= 2 j - 3 and i <= n - 2 and j <= 2 i -
        1 and j <= n or i2 = i and j2 = j + 2 and i <= 2 j - 1 and i <= n and j <= 2 i - 3 and j <= n -
        2 or i2 = i + 1 and j2 = j + 1 and i <= 2 j - 1 and i <= n - 1 and j <= 2 i - 1 and j <= n - 1 }",
    ),
    (
        "COCOA Figure 2 right power",
        "power",
        r"[n] -> { [i,j] -> [i2,j2] : i2 = i + 3 and j2 = j and i <= 2 j - 4 and i <= n - 3 and j <= 2 i -
        1 and j <= n or i2 = i and j2 = j + 3 and i <= 2 j - 1 and i <= n and j <= 2 i - 4 and j <= n -
        3 or i2 = i + 1 and j2 = j + 1 and i <= 2 j - 1 and i <= n - 1 and j <= 2 i - 1 and j <= n - 1 }",
    ),
    (
        "COCOA Figure 2 right closure",
        "closure",
        r"[n] -> { [i,j] -> [i2,j2] : i2 = i + 3 and j2 = j and i <= 2 j - 4 and i <= n - 3 and j <= 2 i -
        1 and j <= n or i2 = i and j2 = j + 3 and i <= 2 j - 1 and i <= n and j <= 2 i - 4 and j <= n -
        3 or i2 = i + 1 and j2 = j + 1 and i <= 2 j - 1 and i <= n - 1 and j <= 2 i - 1 and j <= n - 1 }",
    ),
    (
        "COCOA Figure 1 right closure",
        "closure",
        r"{ [x,y] -> [x,y+1] : 0 <= x <= 3 and 0 <= -2x + 3y <= 3 and 0 <= -2x + 3y + 3 <= 3; [x,y] ->
        [x+1,y] : 0 <= x <= 2 and 0 <= -2x + 3y <= 3 and 0 <= -2x + 3y - 2 <= 3 }",
    ),
    (
        "COCOA Figure 1 right power",
        "power",
        r"{ [x,y] -> [x,y+1] : 0 <= x <= 3 and 0 <= -2x + 3y <= 3 and 0 <= -2x + 3y + 3 <= 3; [x,y] ->
        [x+1,y] : 0 <= x <= 2 and 0 <= -2x + 3y <= 3 and 0 <= -2x + 3y - 2 <= 3 }",
    ),
    (
        "COCOA Theorem 1 counterexample",
        "closure",
        r"{ [i,j] -> [i2,j2] : i = 0 and 0 <= j and j <= 1 and i2 = 1 and j2 = j or i = 0 and j = 0 and i2
        = 0 and j2 = 1 }",
    ),
    (
        "Parametric stride and interval steps",
        "closure",
        r"[m,n] -> { [i,j] -> [i2,j2] : i2 = i and j2 = j + 2 and 1 <= i,i2 <= n and 1 <= j,j2 <= m or i2
        = i + 1 and 3 <= j2 - j <= 4 and 1 <= i,i2 <= n and 1 <= j,j2 <= m }",
    ),
    (
        "Kelly et al. Figure 12 lexicographic increment",
        "closure",
        r"[n] -> { [i,j] -> [i2,j2] : i2 = i and j2 = j + 1 and 1 <= i,j,j+1 <= n or j = n and j2 = 1 and
        i2 = i + 1 and 1 <= i,i+1 <= n }",
    ),
    (
        "Omega closure4",
        "closure",
        r"[m,n] -> { [x,y] -> [x2,y2] : x2 = x and y2 = y + 1 and 1 <= x,y <= 10 or x2 = x + 1 and y2 = y
        and 1 <= x <= 20 && 5 <= y <= 15 }",
    ),
    (
        "Inexact parametric increment",
        "closure",
        r"[n] -> { [x] -> [y]: 1 <= n <= y - x <= 10 }",
    ),
    (
        "Four-dimensional step",
        "closure",
        r"[n, m] -> { [i0, i1, i2, i3] -> [o0, o1, o2, o3] : i3 = 1 and o0 = i0 and o1 = -1 + i1 and o2 =
        -1 + i2 and o3 = -2 + i2 and i1 <= -1 + i0 and i1 >= 1 - m + i0 and i1 >= 2 and i1 <= n and i2
        >= 3 and i2 <= 1 + n and i2 <= m }",
    ),
    (
        "Disjoint one-step edges",
        "closure",
        r"{[0] -> [1]; [2] -> [3]}",
    ),
    (
        "Wrapped seven-dimensional relation",
        "closure",
        r"[n] -> { [[i0, i1, 1, 0, i0] -> [i5, 1]] -> [[i0, -1 + i1, 2, 0, i0] -> [-1 + i5, 2]] : exists
        (e0 = [(3 - n)/3]: i5 >= 2 and i1 >= 2 and 3i0 <= -1 + n and i1 <= -1 + n and i5 <= -1 + n and
        3e0 >= 1 - n and 3e0 <= 2 - n and 3i0 >= -2 + n); [[i0, i1, 2, 0, i0] -> [i5, 1]] -> [[i0, i1,
        1, 0, i0] -> [-1 + i5, 2]] : exists (e0 = [(3 - n)/3]: i5 >= 2 and i1 >= 1 and 3i0 <= -1 + n and
        i1 <= -1 + n and i5 <= -1 + n and 3e0 >= 1 - n and 3e0 <= 2 - n and 3i0 >= -2 + n); [[i0, i1, 1,
        0, i0] -> [i5, 2]] -> [[i0, -1 + i1, 2, 0, i0] -> [i5, 1]] : exists (e0 = [(3 - n)/3]: i1 >= 2
        and i5 >= 1 and 3i0 <= -1 + n and i1 <= -1 + n and i5 <= -1 + n and 3e0 >= 1 - n and 3e0 <= 2 -
        n and 3i0 >= -2 + n); [[i0, i1, 2, 0, i0] -> [i5, 2]] -> [[i0, i1, 1, 0, i0] -> [i5, 1]] :
        exists (e0 = [(3 - n)/3]: i5 >= 1 and i1 >= 1 and 3i0 <= -1 + n and i1 <= -1 + n and i5 <= -1 +
        n and 3e0 >= 1 - n and 3e0 <= 2 - n and 3i0 >= -2 + n) }",
    ),
];

const STAGE3D_STEP: &str = "{ [i] -> [i + 1] }";
const STAGE3D_COUNTER: &str = "{ [a = 0:1, b = 0:15, c = 0:1, d = 0:1, 0] -> [a, b, c, d, 1];
    [a = 0:1, b = 0:15, c = 0:1, 0, 1] -> [a, b, c, 1, 0];
    [a = 0:1, b = 0:15, 0, 1, 1] -> [a, b, 1, 0, 0];
    [a = 0:1, b = 0:14, 1, 1, 1] -> [a, 1 + b, 0, 0, 0];
    [0, 15, 1, 1, 1] -> [1, 0, 0, 0, 0] }";
const STAGE3D_MUTUAL: &str = "{ A[i] -> B[i] : 0 <= i < 10;
    B[i] -> A[i + 1] : 0 <= i < 9; C[i] -> C[i + 2] : 0 <= i < 8 }";

fn stage3d_oracle(ctx: &Context, op: &str, input: &str, exponent: Option<&str>) -> String {
    let mut args = vec![
        "STAGE3D".to_owned(),
        op.to_owned(),
        (ctx.closure() as u8).to_string(),
        input.to_owned(),
    ];
    args.extend(exponent.map(str::to_owned));
    run_oracle(&args)
}

fn stage3d_space(ctx: &Context, lines: &mut std::str::Lines<'_>) -> Space {
    let mut space = stage3c_space(ctx, lines.next().unwrap());
    let nested = lines
        .next()
        .unwrap()
        .split_whitespace()
        .map(|flag| flag == "1");
    for (is_nested, tuple) in nested.zip([SpaceTuple::In, SpaceTuple::Out]) {
        if is_nested {
            space = space.set_nested(tuple, stage3d_space(ctx, lines));
        }
    }
    space
}

fn stage3d_read_map(ctx: &Context, lines: &mut std::str::Lines<'_>) -> Map {
    let space = stage3d_space(ctx, lines);
    let rows = lines
        .take_while(|line| *line != "end")
        .collect::<Vec<_>>()
        .join("\n");
    let (space, maps, _) = stage3_relation_rows(ctx, &rows, false, Some(space));
    maps.into_iter().fold(
        Map::empty(MapSpace::try_from_space(space).unwrap()),
        Map::add_basic_map,
    )
}

fn stage3d_map(ctx: &Context, op: &str, input: &str, exponent: Option<&str>) -> (Map, bool) {
    let text = stage3d_oracle(ctx, op, input, exponent);
    let mut lines = text.lines();
    let exact = lines.next().unwrap() == "1";
    let map = stage3d_read_map(ctx, &mut lines);
    assert!(lines.next().is_none());
    (map, exact)
}

fn stage3d_union(ctx: &Context, op: &str, input: &str, exponent: Option<&str>) -> (UnionMap, bool) {
    let text = stage3d_oracle(ctx, op, input, exponent);
    let mut lines = text.lines();
    let exact = lines.next().unwrap() == "1";
    let params = stage3d_space(ctx, &mut lines);
    let count: usize = lines.next().unwrap().parse().unwrap();
    let mut union = UnionMap::empty(params);
    for _ in 0..count {
        union = union.add_map(stage3d_read_map(ctx, &mut lines));
    }
    assert!(lines.next().is_none());
    (union, exact)
}

#[test]
fn stage3d_upstream_closures_and_powers_match_c() {
    use isl::ClosureAlgorithm::{Box, Isl};

    let ctx = Context::new();
    for algorithm in [Isl, Box] {
        ctx.set_closure(algorithm);
        for &(name, op, input) in STAGE3D_CLOSURES.iter().chain(
            [
                ("COCOA Figure 2 left power", "power", STAGE3D_CLOSURES[4].2),
                ("Named transformation", "closure", "{ S[i] -> S[i + 1] }"),
                (
                    "Named transformation power",
                    "power",
                    "{ S[i] -> S[i + 1] }",
                ),
                (
                    "Empty transformation power",
                    "power",
                    "{ S[i] -> S[j] : false }",
                ),
                ("Zero-dimensional cycle", "closure", "{ [] -> [] }"),
            ]
            .iter(),
        ) {
            let map = stage3d_map(&ctx, "input", input, None).0;
            let (expected, expected_exact) = stage3d_map(&ctx, op, input, None);
            let (actual, exact) = match op {
                "power" => map.power(),
                "closure" => map.transitive_closure(),
                _ => unreachable!(),
            }
            .unwrap_or_else(|error| panic!("{algorithm:?} {name}: {error}"));
            assert_eq!(exact, expected_exact, "{algorithm:?} {name}");
            assert_eq!(actual.space(), expected.space(), "{algorithm:?} {name}");
            assert!(actual.is_equal(&expected).unwrap(), "{algorithm:?} {name}");
            if op == "power" {
                assert_eq!(actual.space().dim_name(SpaceDim::In, 0), Some("k"));
            }
        }
    }
}

#[test]
fn stage3d_nonconstant_delta_and_partitioned_paths_match_c() {
    use isl::ClosureAlgorithm::{Box, Isl};

    let ctx = Context::new();
    for algorithm in [Isl, Box] {
        ctx.set_closure(algorithm);
        for input in [
            "[n] -> { [x] -> [y] : y = 2n - x and 1 <= y - x <= 10 }",
            "[n] -> { [x] -> [x + 2n] : 1 <= n <= 5 }",
            "[n] -> { [x] -> [y] : 1 <= y - x <= 10 and (y - x + n) mod 3 = 0 }",
            "[n] -> { [x] -> [y] : 1 <= y - x <= 10 and (y - x) mod 3 = 0 and n mod 2 = 1 }",
            "{ [x] -> [y] : exists z : 2z <= y - x <= 3z and 1 <= y - x <= 10 }",
            "{ S[0] -> S[1]; S[1] -> S[2]; S[2] -> S[3] }",
            "{ [[x] -> [y]] -> [[x + 1] -> [y]] : x = 0 or x = 1 }",
            "{ [0] -> [1]; [1] -> [0] }",
        ] {
            let map = stage3d_map(&ctx, "input", input, None).0;
            for (op, result) in [
                ("closure", map.clone().transitive_closure()),
                ("power", map.clone().power()),
                ("lengths", map.reaching_path_lengths()),
            ] {
                let (actual, exact) =
                    result.unwrap_or_else(|error| panic!("{algorithm:?} {op} {input}: {error}"));
                let (expected, expected_exact) = stage3d_map(&ctx, op, input, None);
                assert_eq!(exact, expected_exact, "{algorithm:?} {op} {input}");
                assert!(
                    actual.is_equal(&expected).unwrap(),
                    "{algorithm:?} {op} {input}\n{actual:?}\n{expected:?}"
                );
            }
        }
    }
}

#[test]
fn stage3d_fixed_powers_match_c() {
    let ctx = Context::new();
    for (input, exp) in [
        (STAGE3D_STEP, 23),
        (STAGE3D_COUNTER, 128),
        (STAGE3D_STEP, -1),
        (STAGE3D_STEP, -5),
    ] {
        let expected = stage3d_map(&ctx, "fixed", input, Some(&exp.to_string())).0;
        let map = stage3d_map(&ctx, "input", input, None).0;
        assert!(
            map.fixed_power(exp).unwrap().is_equal(&expected).unwrap(),
            "exponent {exp}"
        );
    }
    for exp in [3_i64, -5] {
        let map = stage3d_union(&ctx, "union-input", STAGE3D_MUTUAL, None).0;
        let expected = stage3d_union(&ctx, "union-fixed", STAGE3D_MUTUAL, Some(&exp.to_string())).0;
        assert!(
            map.fixed_power(exp).unwrap().is_equal(&expected).unwrap(),
            "union exponent {exp}"
        );
    }
}

#[test]
fn stage3d_path_lengths_predicates_and_union_operations_match_c() {
    use isl::ClosureAlgorithm::{Box, Isl};

    let ctx = Context::new();
    for algorithm in [Isl, Box] {
        ctx.set_closure(algorithm);
        for input in [
            STAGE3D_STEP,
            STAGE3D_CLOSURES[0].2,
            STAGE3D_CLOSURES[8].2,
            "{ S[i] -> S[i+1] : 0 <= i < 5 }",
            "{ [i] -> [j] : i < j }",
            "{ [i] -> [j] : false }",
        ] {
            let map = stage3d_map(&ctx, "input", input, None).0;
            assert_eq!(
                map.is_transitively_closed().unwrap(),
                stage3d_oracle(&ctx, "closed", input, None) == "1",
                "{input}"
            );
            let (expected, expected_exact) = stage3d_map(&ctx, "lengths", input, None);
            let (actual, exact) = map.reaching_path_lengths().unwrap();
            assert_eq!(exact, expected_exact, "{algorithm:?} {input}");
            assert_eq!(actual.space(), expected.space(), "{algorithm:?} {input}");
            assert!(actual.is_equal(&expected).unwrap(), "{algorithm:?} {input}");
        }

        for input in [
            "{ }",
            STAGE3D_STEP,
            STAGE3D_MUTUAL,
            "{ A[x] -> B[x]; B[x] -> A[x + 1] }",
        ] {
            let map = stage3d_union(&ctx, "union-input", input, None).0;
            assert_eq!(
                map.is_transitively_closed().unwrap(),
                stage3d_oracle(&ctx, "union-closed", input, None) == "1",
                "{input}"
            );
            let (expected, expected_exact) = stage3d_union(&ctx, "union-closure", input, None);
            let (actual, exact) = map.clone().transitive_closure().unwrap();
            assert_eq!(exact, expected_exact, "{algorithm:?} union closure {input}");
            assert!(
                actual.is_equal(&expected).unwrap(),
                "{algorithm:?} union closure {input}"
            );
            let (expected, expected_exact) = stage3d_union(&ctx, "union-power", input, None);
            let (actual, exact) = map.power().unwrap();
            assert_eq!(exact, expected_exact, "{algorithm:?} union power {input}");
            assert!(
                actual.is_equal(&expected).unwrap(),
                "{algorithm:?} union power {input}"
            );
            let name = (input == STAGE3D_STEP).then_some("k");
            for part in actual.entries() {
                assert_eq!(part.space().dim_name(SpaceDim::In, 0), name);
            }
        }
    }
}

#[test]
fn stage3d_closure_options_and_incompatible_spaces() {
    use isl::{ClosureAlgorithm, ContextOptions};

    let ctx = Context::with_options(ContextOptions::default().with_closure(ClosureAlgorithm::Box));
    let input = STAGE3D_CLOSURES[0].2;
    let map = stage3d_map(&ctx, "input", input, None).0;
    let (boxed, boxed_exact) = map.clone().transitive_closure().unwrap();
    ctx.set_closure(ClosureAlgorithm::Isl);
    let (isl, isl_exact) = map.transitive_closure().unwrap();
    assert!(isl_exact && !boxed_exact);
    assert!(isl.is_strict_subset(&boxed).unwrap());

    let map = stage3d_map(&ctx, "input", "{ A[x] -> B[x + 1] }", None).0;
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| map.clone().power())).is_err()
    );
    for algorithm in [ClosureAlgorithm::Isl, ClosureAlgorithm::Box] {
        ctx.set_closure(algorithm);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| map
                .clone()
                .transitive_closure()))
            .is_err()
        );
    }
}

#[test]
fn stage3d_closure_and_power_propagate_interruption() {
    let ctx = Context::new();
    let map = stage3d_map(&ctx, "input", STAGE3D_CLOSURES[0].2, None).0;
    let union = stage3d_union(&ctx, "union-input", STAGE3D_MUTUAL, None).0;
    let counter = stage3d_map(&ctx, "input", STAGE3D_COUNTER, None).0;
    for limit in [1, 32, 256, 1024] {
        let error = isl::LimitError::QuotaExceeded {
            max_operations: limit,
        };
        assert_eq!(
            ctx.with_max_operations(limit, |_| map.clone().transitive_closure())
                .unwrap_err(),
            error
        );
        assert_eq!(
            ctx.with_max_operations(limit, |_| counter.clone().fixed_power(128))
                .unwrap_err(),
            error
        );
        assert_eq!(
            ctx.with_max_operations(limit, |_| union.clone().transitive_closure())
                .unwrap_err(),
            error
        );
    }

    let unrelated = Context::new();
    let exp = unrelated.val(2);
    let check_context_first = || {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| counter
                .clone()
                .fixed_power(exp.clone())))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| union
                .clone()
                .fixed_power(exp.clone())))
            .is_err()
        );
    };
    ctx.with_max_operations(1, |ctx| {
        ctx.check()?;
        check_context_first();
        isl::LimitResult::Ok(())
    })
    .unwrap();

    ctx.cancel_token().cancel();
    check_context_first();
    assert_eq!(
        map.transitive_closure().unwrap_err(),
        isl::LimitError::Aborted
    );
    assert_eq!(
        counter.fixed_power(128).unwrap_err(),
        isl::LimitError::Aborted
    );
    assert_eq!(
        union.transitive_closure().unwrap_err(),
        isl::LimitError::Aborted
    );
}

#[cfg(feature = "polynomial")]
mod stage4a {
    use super::*;
    use isl::{
        BernsteinRecurse, BoundAlgorithm, FoldKind, LimitError, PwQPolynomial, PwQPolynomialFold,
        QPolynomialFold, Term, UnionPwQPolynomial, UnionPwQPolynomialFold, Val,
    };
    use num_bigint::{BigInt, Sign};
    use std::str::Lines;

    pub(super) fn oracle(op: &str, input: &str, other: &[&str]) -> String {
        let mut args = ["STAGE4A", op, input].map(str::to_owned).to_vec();
        args.extend(other.iter().map(ToString::to_string));
        run_oracle(&args)
    }

    fn space(ctx: &Context, lines: &mut Lines<'_>) -> SetSpace {
        if lines.next().unwrap() == "1" {
            MapSpace::try_from_space(stage3d_space(ctx, lines))
                .unwrap()
                .wrap()
        } else {
            SetSpace::try_from_space(stage3c_space(ctx, lines.next().unwrap())).unwrap()
        }
    }

    fn read_set(ctx: &Context, lines: &mut Lines<'_>) -> Set {
        let space = space(ctx, lines);
        let rows = lines
            .take_while(|line| *line != "end")
            .collect::<Vec<_>>()
            .join("\n");
        let (_, _, pieces) = stage3_relation_rows(ctx, &rows, true, Some(space.as_space().clone()));
        pieces
            .into_iter()
            .fold(Set::empty(space), Set::add_basic_set)
    }

    fn set(ctx: &Context, text: &str) -> Set {
        read_set(ctx, &mut oracle("set", text, &[]).lines())
    }

    fn integer(ctx: &Context, value: &str) -> Val {
        let value = value.parse::<BigInt>().unwrap();
        let (sign, bytes) = value.to_bytes_le();
        let value = ctx.val_from_chunks(1, &bytes);
        if sign == Sign::Minus { -value } else { value }
    }

    fn value(ctx: &Context, text: &str) -> Val {
        match text {
            "NaN" | "nan" => ctx.val_nan(),
            "infty" | "inf" => ctx.val_infty(),
            "-infty" | "-inf" => ctx.val_neg_infty(),
            _ => {
                if let Some((n, d)) = text.split_once('/') {
                    integer(ctx, n) / integer(ctx, d)
                } else {
                    integer(ctx, text)
                }
            }
        }
    }

    fn read_qp(domain: SetSpace, lines: &mut Lines<'_>) -> QPolynomial {
        let ctx = domain.ctx();
        let head = lines.next().unwrap();
        let Ok(count) = head.parse::<usize>() else {
            let constant = value(ctx, head);
            return QPolynomial::val_on_domain(domain, constant);
        };
        let mut local = LocalSpace::from(domain.as_space().clone());
        let width = 1 + local.space().total_dim();
        for i in 0..count {
            let mut row = lines
                .next()
                .unwrap()
                .split_whitespace()
                .map(|part| integer(ctx, part));
            let denominator = row.next().unwrap();
            if denominator.is_zero() {
                local = local.add_unknown();
            } else {
                let coefficients = row
                    .take(width + i)
                    .enumerate()
                    .fold(IntVec::zero(ctx, width + i), |row, (i, value)| {
                        row.set_element(i, value)
                    });
                local = local.add_division(denominator, coefficients);
            }
        }
        let mut result = QPolynomial::zero_on_domain(domain.clone());
        for line in lines.take_while(|line| *line != "end") {
            let mut fields = line.split_whitespace();
            let numerator = integer(ctx, fields.next().unwrap());
            let denominator = integer(ctx, fields.next().unwrap());
            let exponents = fields.map(|value| value.parse::<u32>().unwrap()).collect();
            let term = Term::new(local.clone(), numerator / denominator, exponents);
            result = result.add(QPolynomial::from_term(term)).unwrap();
        }
        result
    }

    pub(super) fn read_pwqp(ctx: &Context, lines: &mut Lines<'_>) -> PwQPolynomial {
        let domain = space(ctx, lines);
        let len = lines.next().unwrap().parse::<usize>().unwrap();
        let mut result = PwQPolynomial::empty(domain.clone());
        for _ in 0..len {
            let guard = read_set(ctx, lines);
            let qp = read_qp(domain.clone(), lines);
            result = result
                .add_disjoint(PwQPolynomial::from_piece(guard, qp))
                .unwrap();
        }
        result
    }

    fn fold_kind(code: &str) -> FoldKind {
        match code {
            "0" => FoldKind::Min,
            "1" => FoldKind::Max,
            "2" => FoldKind::List,
            _ => panic!("unknown C fold kind {code}"),
        }
    }

    fn fold_header(lines: &mut Lines<'_>) -> (FoldKind, usize) {
        let (kind, len) = lines.next().unwrap().split_once(' ').unwrap();
        (fold_kind(kind), len.parse().unwrap())
    }

    pub(super) fn read_fold(ctx: &Context, lines: &mut Lines<'_>) -> PwQPolynomialFold {
        let domain = space(ctx, lines);
        let (kind, len) = fold_header(lines);
        let mut result = PwQPolynomialFold::empty(kind, domain.clone());
        for _ in 0..len {
            let guard = read_set(ctx, lines);
            let len = lines.next().unwrap().parse::<usize>().unwrap();
            let mut fold = QPolynomialFold::empty(kind, domain.clone());
            for _ in 0..len {
                fold = fold.add_piece(read_qp(domain.clone(), lines));
            }
            result = result
                .add_disjoint(PwQPolynomialFold::from_piece(guard, fold))
                .unwrap();
        }
        result
    }

    pub(super) fn read_union(ctx: &Context, lines: &mut Lines<'_>) -> UnionPwQPolynomial {
        let space = stage3c_space(ctx, lines.next().unwrap());
        let mut result = UnionPwQPolynomial::empty(space);
        for _ in 0..lines.next().unwrap().parse::<usize>().unwrap() {
            result = result.add_pw_qpolynomial(read_pwqp(ctx, lines)).unwrap();
        }
        result
    }

    fn union(ctx: &Context, text: &str) -> UnionPwQPolynomial {
        read_union(ctx, &mut oracle("union-input", text, &[]).lines())
    }

    pub(super) fn read_union_fold(ctx: &Context, lines: &mut Lines<'_>) -> UnionPwQPolynomialFold {
        let space = stage3c_space(ctx, lines.next().unwrap());
        let (kind, len) = fold_header(lines);
        let mut result = UnionPwQPolynomialFold::empty(kind, space);
        for _ in 0..len {
            result = result
                .fold_pw_qpolynomial_fold(read_fold(ctx, lines))
                .unwrap();
        }
        result
    }

    fn pwqp(ctx: &Context, input: &str) -> PwQPolynomial {
        read_pwqp(ctx, &mut oracle("input", input, &[]).lines())
    }

    fn assert_pieces(actual: &PwQPolynomial, expected: &PwQPolynomial, case: &str) {
        assert!(
            actual.plain_is_equal(expected)
                || actual.clone().sub(expected.clone()).unwrap().is_zero(),
            "{case}\nactual: {actual:?}\nexpected: {expected:?}"
        );
    }

    fn assert_folds(actual: &PwQPolynomialFold, expected: &PwQPolynomialFold, case: &str) {
        assert_eq!(actual.domain_space(), expected.domain_space(), "{case}");
        assert_eq!(actual.kind(), expected.kind(), "{case}");
        let actual_domain = actual.domain();
        let expected_domain = expected.domain();
        assert!(
            actual_domain.is_equal(&expected_domain).unwrap(),
            "bound domains differ for {case}"
        );
        for guard in actual
            .pieces()
            .map(|(guard, _)| guard)
            .chain(expected.pieces().map(|(guard, _)| guard))
        {
            let sample = guard.clone().sample_point();
            if let Some(sample) = sample.unwrap() {
                assert_eq!(
                    actual.eval(&sample).unwrap(),
                    expected.eval(&sample).unwrap(),
                    "bound at {} for {case}",
                    stage3c_point_key(&sample)
                );
            }
            let n = guard.space().n_param();
            for offset in [-2, -1, 0, 1, 2, 5, 10, 20] {
                if n == 0 {
                    break;
                }
                let sample = (0..n)
                    .fold(guard.clone(), |guard, i| {
                        guard.fix_si(SetDim::Param, i, offset).unwrap()
                    })
                    .sample_point();
                if let Some(sample) = sample.unwrap() {
                    assert_eq!(
                        actual.eval(&sample).unwrap(),
                        expected.eval(&sample).unwrap(),
                        "bound at {} for {case}",
                        stage3c_point_key(&sample)
                    );
                }
            }
        }
        if !actual.plain_is_equal(expected) {
            for (guard, fold) in actual.pieces() {
                for (other_guard, other_fold) in expected.pieces() {
                    let common = guard.clone().intersect(other_guard);
                    if common.clone().unwrap().is_empty().unwrap() {
                        continue;
                    }
                    let left = fold.clone().gist(common.clone().unwrap()).unwrap();
                    let right = other_fold.gist(common.unwrap()).unwrap();
                    assert!(
                        left.plain_is_equal(&right),
                        "bound fold structure differs for {case}"
                    );
                }
            }
        }
    }

    fn check_bound(ctx: &Context, input: &str, kind: FoldKind) {
        check_bound_on(ctx, input, kind, None);
    }

    fn check_bound_on(ctx: &Context, input: &str, kind: FoldKind, context: Option<&str>) {
        let tag = if kind == FoldKind::Min { "0" } else { "1" };
        let algorithm = (ctx.bound_algorithm() as u8).to_string();
        let recurse = (ctx.bernstein_recurse() as u8).to_string();
        let triangulate = u8::from(ctx.bernstein_triangulate()).to_string();
        let mut args = vec![tag, &algorithm, &recurse, &triangulate];
        args.extend(context);
        let text = oracle("bound", input, &args);
        let mut lines = text.lines();
        let expected_tight = lines.next().unwrap() == "1";
        let expected = read_fold(ctx, &mut lines);
        let polynomial = pwqp(ctx, input);
        let polynomial = match context {
            Some(context) => polynomial.intersect_domain(set(ctx, context)).unwrap(),
            None => polynomial,
        };
        let (actual, tight) = polynomial.bound(kind).unwrap_or_else(|error| {
            panic!("bound computation failed ({algorithm}, {recurse}, {triangulate}) for {input}: {error:?}")
        });
        assert_eq!(
            tight, expected_tight,
            "tightness differs ({algorithm}, {recurse}, {triangulate}) for {input}"
        );
        assert_folds(
            &actual,
            &expected,
            &format!("({algorithm}, {recurse}, {triangulate}) {input}"),
        );
        assert_eq!(lines.next(), Some("samples"));
        let space = SetSpace::try_from_space(expected.domain_space().clone()).unwrap();
        for line in lines {
            let mut fields = line.split_whitespace();
            let coordinates = fields
                .by_ref()
                .take(space.as_space().total_dim())
                .enumerate()
                .fold(
                    IntVec::zero(ctx, space.as_space().total_dim()),
                    |row, (i, value)| row.set_element(i, integer(ctx, value)),
                );
            let point = Point::new(space.clone(), 1, coordinates);
            let oracle_value = value(ctx, fields.next().unwrap());
            assert_eq!(
                actual.eval(&point).unwrap(),
                oracle_value,
                "{input} at {line}"
            );
        }
    }

    #[test]
    fn upstream_polynomial_operations() {
        let ctx = Context::new();
        let gist_cases = [
            ("{ [i] -> i }", "{ [k] : exists a : k = 2a }"),
            ("{ [i] -> i + [ (i + [i/3])/2 ] }", "{ [10] }"),
            ("{ [i] -> ([(i)/2]) }", "{ [k] : exists a : k = 2a+1 }"),
            ("{ [i] -> i^2 : i != 0 }", "{ [i] : i != 0 }"),
            (
                "{ [i] -> i^2 : i > 0; [i] -> i^2 : i < 0 }",
                "{ [i] : i != 0 }",
            ),
        ];
        for (input, context) in gist_cases {
            let actual = pwqp(&ctx, input).gist(set(&ctx, context)).unwrap();
            let expected = read_pwqp(&ctx, &mut oracle("gist", input, &[context]).lines());
            assert_pieces(&actual, &expected, input);
        }
        let input = "{ [x=2:9, y] -> floor((x + 1)/4)^3 - floor((2x)/3)^2 }";
        assert_eq!(
            pwqp(&ctx, input).max().unwrap(),
            value(&ctx, &oracle("max", input, &[]))
        );
        let inputs = [
            (
                "move",
                "{ [i,j,k] -> 1 + 9 * [i/5] + 7 * [j/11] + 4 * [k/13] }",
                "",
            ),
            (
                "coalesce",
                "{ [i] -> ([i/2]) : i >= 0; [i] -> ([i/3]) : i < 0 }",
                "",
            ),
            (
                "intersect",
                "{ [a,b,c] -> (([(2*[a/3]+b)/5]) * ([(2*[c/3]+b)/5])) }",
                "{ [a,b,a] }",
            ),
            (
                "fix",
                "{ [a,b,c] -> (([(2*[a/3]+b)/5]) * ([(2*[c/3]+b)/5])) }",
                "",
            ),
            (
                "split",
                "{ [U,V] -> 1/3 * U + 2/3 * V - [(U + 2V)/3] + [U/2] : U + 2V + 3 >= 0 and -U - 2V >= 0 and U <= 10 and U >= 0; [U,V] -> U^2 : U >= 100 }",
                "2",
            ),
        ];
        for (op, input, arg) in inputs {
            let expected = read_pwqp(&ctx, &mut oracle(op, input, &[arg]).lines());
            let actual = pwqp(&ctx, input);
            let actual = match op {
                "move" => actual.move_domain_to_params(0, 1..2),
                "coalesce" => actual.coalesce().unwrap(),
                "intersect" => actual.intersect_domain(set(&ctx, arg)).unwrap(),
                "fix" => actual.fix_val(SetDim::Set, 1, 1).unwrap(),
                "split" => actual.split_periods(2).unwrap(),
                _ => unreachable!(),
            };
            assert_pieces(&actual, &expected, op);
        }
        assert!(
            pwqp(&ctx, "{ [i] -> ([([i/2] + [i/2])/5]) }")
                .sub(pwqp(&ctx, "{ [i] -> ([(2 * [i/2])/5]) }"))
                .unwrap()
                .is_zero()
        );
        let left = pwqp(&ctx, "{ [x] -> ([x/2]) }");
        let right = pwqp(&ctx, "{ [x] -> ([(x+1)/2]) }");
        assert_pieces(
            &left.add(right).unwrap(),
            &pwqp(&ctx, "{ [x] -> x }"),
            "division inversion",
        );
    }

    #[test]
    fn upstream_bound_cases_and_space() {
        let ctx = Context::new();
        for (input, kind) in [
            ("{ [m,n] -> -m*n }", FoldKind::Max),
            ("{ [[a,b,c,d] -> [e]] -> 0 }", FoldKind::Max),
            ("{ [[x] -> [x]] -> 1 : exists a : x = 2a }", FoldKind::Max),
            ("{ [x=5:10] -> (x+2)^2 }", FoldKind::Min),
            ("{ [0:10] -> 1 }", FoldKind::Max),
            ("{ [[m] -> [0:m]] -> m^2 }", FoldKind::Max),
            ("{ [[a=0:1] -> [b=0:1]] -> floor((a+b)/2) }", FoldKind::Max),
        ] {
            check_bound(&ctx, input, kind);
        }
        check_bound(&ctx, "[p] -> { p^2 : 0 <= p <= 5 }", FoldKind::Max);
        check_bound(&ctx, "{ [] -> 2 }", FoldKind::Max);
        check_bound(&ctx, "{ [x] -> x^2 : 0 <= x <= 10 }", FoldKind::Min);
        check_bound_on(
            &ctx,
            "{ [[a] -> [b]] -> 1 }",
            FoldKind::Max,
            Some("{ [[c] -> [c]] }"),
        );
    }

    fn benchmark(name: &str) -> String {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        std::fs::read_to_string(root.join("../test_inputs").join(format!("{name}.pwqp"))).unwrap()
    }

    #[test]
    fn upstream_bound_benchmarks() {
        let ctx = Context::new();
        for name in [
            "basicLinear",
            "basicLinear2",
            "basicTest",
            "basicTestParameterPosNeg",
            "devos",
            "equality1",
            "equality2",
            "equality3",
            "equality4",
            "equality5",
            "faddeev",
            "linearExample",
            "neg",
            "philippe",
            "philippe3vars",
            "philippe3vars3pars",
            "philippeNeg",
            "philippePolynomialCoeff",
            "philippePolynomialCoeff1P",
            "product",
            "split",
            "test3Deg3Var",
            "toplas",
            "unexpanded",
        ] {
            let input = benchmark(name);
            for algorithm in [BoundAlgorithm::Bernstein, BoundAlgorithm::Range] {
                ctx.set_bound_algorithm(algorithm);
                check_bound(&ctx, &input, FoldKind::Max);
            }
        }
    }

    #[test]
    fn bernstein_recursion_and_triangulation_options() {
        let ctx = Context::new();
        ctx.set_bound_algorithm(BoundAlgorithm::Bernstein);
        for name in ["product", "toplas", "unexpanded"] {
            let input = benchmark(name);
            for recurse in [
                BernsteinRecurse::None,
                BernsteinRecurse::Factors,
                BernsteinRecurse::Intervals,
                BernsteinRecurse::Full,
            ] {
                ctx.set_bernstein_recurse(recurse);
                for triangulate in [false, true] {
                    ctx.set_bernstein_triangulate(triangulate);
                    check_bound(&ctx, &input, FoldKind::Max);
                }
            }
        }
    }

    #[test]
    fn floor_approximations_match_c_and_bound_exact_values() {
        let ctx = Context::new();
        for name in ["devos", "split"] {
            let input = benchmark(name);
            let exact = pwqp(&ctx, &input);
            let produce = |sign: i32| {
                let actual = exact.clone().to_polynomial(sign).unwrap();
                let expected = read_pwqp(
                    &ctx,
                    &mut oracle("approx", &input, &[&sign.to_string()]).lines(),
                );
                assert_pieces(&actual, &expected, name);
                actual
            };
            let under = produce(-1);
            let _ = produce(0);
            let over = produce(1);
            for (guard, _) in exact.pieces() {
                let n_param = guard.space().n_param();
                for offset in [-3, -1, 0, 1, 2, 3, 10, 50, 100] {
                    let scan = (0..n_param).fold(guard.clone(), |domain, i| {
                        domain.fix_si(SetDim::Param, i, offset).unwrap()
                    });
                    for point in scan.points().unwrap() {
                        let point = point.unwrap();
                        let value = exact.eval(&point).unwrap();
                        assert!(
                            under.eval(&point).unwrap() <= value
                                && value <= over.eval(&point).unwrap(),
                            "{name}: {}",
                            stage3c_point_key(&point)
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn upstream_union_and_eval_cases() {
        let ctx = Context::new();
        let a = "{ A[x] -> x^2 : x >= 0; B[x] -> x }";
        let b = "{ A[x] -> x }";
        for (op, a, b) in [
            ("union-intersect", "{ [x] -> x^2 }", ""),
            ("union-add", a, b),
            ("union-sub", a, b),
            ("union-add", "{ A[x] -> 1 }", "{ A[x] -> -1 }"),
            ("union-sub", "{ A[x] -> 1 }", "{ A[x] -> 1 }"),
            (
                "union-reverse",
                "{ [A[x] -> B[y,z]] -> x^2 + y*floor(x/4)*floor(z/2); C[z] -> z^3 }",
                "",
            ),
        ] {
            let left = union(&ctx, a);
            let actual = match op {
                "union-intersect" => left
                    .clone()
                    .intersect_domain(left.domain().unwrap())
                    .unwrap(),
                "union-add" => left.add(union(&ctx, b)).unwrap(),
                "union-sub" => left.sub(union(&ctx, b)).unwrap(),
                "union-reverse" => left.domain_reverse().unwrap(),
                _ => unreachable!(),
            };
            let expected = read_union(&ctx, &mut oracle(op, a, &[b]).lines());
            assert!(actual.plain_is_equal(&expected), "{op} {a} {b}");
        }
        let input = "{ A[x] -> x^2; B[x] -> -x^2 }";
        let sample = "{ A[6] }";
        let actual = union(&ctx, input)
            .eval(&set(&ctx, sample).sample_point().unwrap().unwrap())
            .unwrap();
        assert_eq!(actual, value(&ctx, &oracle("union-eval", input, &[sample])));
        let input = "{ [x] -> x^2 }";
        let x_squared = pwqp(&ctx, input);
        let empty = "{ [x] : false }";
        let empty_set = set(&ctx, empty);
        assert!(empty_set.sample_point().unwrap().is_none());
        let void = x_squared.eval(&Point::void(empty_set.set_space())).unwrap();
        assert!(void.is_nan() && value(&ctx, &oracle("eval", input, &[empty])).is_nan());
        let half = Point::new(
            SetSpace::try_from_space(x_squared.domain_space().clone()).unwrap(),
            2,
            ctx.int_vec([1]),
        );
        assert_eq!(
            x_squared.eval(&half).unwrap(),
            value(&ctx, &oracle("eval-half", input, &[]))
        );
    }
    #[test]
    fn apply_polynomial_folds_and_union_bound() {
        let ctx = Context::new();
        let context = "{ B[x] : 0 <= x <= 4 }";
        let relation = "{ A[i] -> B[x] : 0 <= i <= 4 and 0 <= x <= i }";
        let text = "{ B[x] -> max(x^2) }";
        let fold = read_fold(&ctx, &mut oracle("fold", text, &[]).lines());
        let domain = set(&ctx, context);
        let map = stage3c_map(&ctx, relation);
        for (op, input, actual) in [
            (
                "apply-set",
                context,
                domain
                    .clone()
                    .apply_pw_qpolynomial_fold(fold.clone())
                    .unwrap(),
            ),
            (
                "apply-map",
                relation,
                map.clone().apply_pw_qpolynomial_fold(fold.clone()).unwrap(),
            ),
        ] {
            let output = oracle(op, input, &[text]);
            let mut output = output.lines();
            assert_eq!(actual.1, output.next().unwrap() == "1", "{op}");
            assert_folds(&actual.0, &read_fold(&ctx, &mut output), op);
        }
        let zero = "{ B[x] -> max(0) }";
        let zero_fold = read_fold(&ctx, &mut oracle("fold", zero, &[]).lines());
        let actual = domain.clone().apply_pw_qpolynomial_fold(zero_fold).unwrap();
        let output = oracle("apply-set", context, &[zero]);
        let mut output = output.lines();
        assert_eq!(actual.1, output.next().unwrap() == "1");
        assert_folds(
            &actual.0,
            &read_fold(&ctx, &mut output),
            "explicit zero fold",
        );
        let union_fold = read_union_fold(&ctx, &mut oracle("union-fold", text, &[]).lines());
        let union_set = UnionSet::empty(ctx.params_space(0)).add_set(domain);
        let union_map = UnionMap::empty(ctx.params_space(0)).add_map(map);
        let polynomial = "{ B[x] -> x^2 : 0 <= x <= 4; C[x] -> x : 0 <= x <= 3 }";
        for (op, input, arg, actual) in [
            (
                "union-apply-set",
                context,
                text,
                union_set
                    .apply_union_pw_qpolynomial_fold(union_fold.clone())
                    .unwrap(),
            ),
            (
                "union-apply-map",
                relation,
                text,
                union_map
                    .apply_union_pw_qpolynomial_fold(union_fold)
                    .unwrap(),
            ),
            (
                "union-bound",
                polynomial,
                "1",
                union(&ctx, polynomial).bound(FoldKind::Max).unwrap(),
            ),
        ] {
            let output = oracle(op, input, &[arg]);
            let mut output = output.lines();
            assert_eq!(actual.1, output.next().unwrap() == "1", "{op}");
            let expected = read_union_fold(&ctx, &mut output);
            assert_eq!(actual.0.len(), expected.len(), "{op}");
            for entry in actual.0.entries() {
                assert_folds(
                    &entry,
                    &expected
                        .extract_pw_qpolynomial_fold(entry.space().clone())
                        .unwrap(),
                    op,
                );
            }
        }
    }

    #[test]
    fn polynomial_operations_observe_quota_and_cancellation() {
        let ctx = Context::new();
        let poly = pwqp(&ctx, "{ [x] -> x^2 + floor((x+1)/3) : 0 <= x <= 8 }");
        let check = |operation: &dyn Fn() -> Result<(), LimitError>| {
            let cost = ctx
                .with_max_operations(0, |ctx| {
                    operation()?;
                    isl::IslResult::Ok(ctx.operations())
                })
                .unwrap();
            for quota in [2, cost / 4, cost / 2] {
                let budget = ctx.with_max_operations(quota, |_| operation());
                assert!(
                    matches!(budget, Err(isl::LimitError::QuotaExceeded { .. })),
                    "quota {quota} of {cost}: {budget:?}"
                );
            }
            ctx.cancel_token().cancel();
            assert_eq!(operation(), Err(isl::LimitError::Aborted));
            ctx.resume();
        };
        for algorithm in [BoundAlgorithm::Bernstein, BoundAlgorithm::Range] {
            ctx.set_bound_algorithm(algorithm);
            check(&|| poly.clone().bound(FoldKind::Max).map(drop));
        }
        check(&|| poly.clone().max().map(drop));
        check(&|| poly.clone().split_periods(2).map(drop));
    }

    #[test]
    fn polynomial_cross_context_checks_precede_interruption() {
        use std::panic::{AssertUnwindSafe, catch_unwind};
        let a = Context::new();
        let b = Context::new();
        let make = |ctx: &Context| QPolynomial::var_on_domain(ctx.set_space(0, 1), SetDim::Set, 0);
        let lhs = make(&a);
        let rhs = make(&b);
        let local = PwQPolynomial::from_qpolynomial(lhs.clone());
        let foreign = PwQPolynomial::from_qpolynomial(rhs.clone());
        let fold = PwQPolynomialFold::from_pw_qpolynomial(FoldKind::Max, local.clone());
        let other_fold = PwQPolynomialFold::from_pw_qpolynomial(FoldKind::Max, foreign.clone());
        let set = Set::universe(a.set_space(0, 1));
        let map = Map::universe(a.map_space(0, 1, 1));
        let union_set = UnionSet::empty(a.params_space(0)).add_set(set.clone());
        let union_map = UnionMap::empty(a.params_space(0)).add_map(map.clone());
        let other_union_fold = other_fold.clone().to_union_pw_qpolynomial_fold();
        let point = Point::new(b.set_space(0, 1), 1, b.int_vec([0]));
        let assert_first = |f: &dyn Fn()| {
            for cancelled in [false, true] {
                a.with_max_operations(1, |ctx| {
                    ctx.check()?;
                    if cancelled {
                        ctx.cancel_token().cancel();
                    }
                    let panic = catch_unwind(AssertUnwindSafe(f))
                        .expect_err("expected a cross-context panic");
                    ctx.resume();
                    let text = panic
                        .downcast_ref::<String>()
                        .map(String::as_str)
                        .or_else(|| panic.downcast_ref::<&str>().copied())
                        .unwrap();
                    assert_eq!(text, "cannot combine isl objects from different contexts");
                    isl::IslResult::Ok(())
                })
                .unwrap();
            }
        };
        assert_first(&|| {
            let _ = lhs.clone().add(rhs.clone()).unwrap();
        });
        assert_first(&|| {
            let _ = lhs.clone().mul(rhs.clone());
        });
        assert_first(&|| {
            let _ = local.clone().sub(foreign.clone()).unwrap();
        });
        assert_first(&|| {
            let _ = fold.clone().fold(other_fold.clone());
        });
        assert_first(&|| {
            let _ = lhs.clone().scale_val(b.val(2)).unwrap();
        });
        assert_first(&|| {
            let _ = fold.clone().scale_down_val(b.val(2)).unwrap();
        });
        assert_first(&|| {
            let _ = local.clone().fix_val(SetDim::Set, 0, b.val(1)).unwrap();
        });
        assert_first(&|| {
            let _ = lhs.eval(&point).unwrap();
        });
        assert_first(&|| {
            let _ = fold.eval(&point).unwrap();
        });
        assert_first(&|| {
            let _ = lhs
                .clone()
                .substitute(SetDim::Set, 0, std::slice::from_ref(&rhs))
                .unwrap();
        });
        assert_first(&|| {
            let _ = set.clone().apply_pw_qpolynomial_fold(other_fold.clone());
        });
        assert_first(&|| {
            let _ = map.clone().apply_pw_qpolynomial_fold(other_fold.clone());
        });
        assert_first(&|| {
            let _ = union_set
                .clone()
                .apply_union_pw_qpolynomial_fold(other_union_fold.clone());
        });
        assert_first(&|| {
            let _ = union_map
                .clone()
                .apply_union_pw_qpolynomial_fold(other_union_fold.clone());
        });
    }
}

#[path = "support/stage4b.rs"]
mod stage4b;

#[path = "support/stage4c.rs"]
mod stage4c;

#[path = "support/stage4d.rs"]
mod stage4d;

#[path = "support/stage5a.rs"]
mod stage5a;

#[path = "support/stage5b.rs"]
mod stage5b;
