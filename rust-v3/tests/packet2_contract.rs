use isl::{
    BasicMap, BasicSet, Constraint, Context, LocalSpace, MapSpace, Set, SetSpace, SpaceDim,
    SpaceTuple, WorkBudget,
};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn with_ctx(f: impl for<'id> FnOnce(Context<'id>)) {
    Context::with(|ctx| f(ctx.clone()));
}

fn unit_set<'id>(ctx: &Context<'id>) -> SetSpace<'id> {
    SetSpace::try_from_space(ctx.set_space(0, 1)).expect("unit set space")
}

fn unit_map<'id>(ctx: &Context<'id>) -> MapSpace<'id> {
    MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("unit map space")
}

fn ineq<'id>(local: &LocalSpace<'id>, ctx: &Context<'id>, coefficients: &[i64]) -> Constraint<'id> {
    Constraint::inequality(local.clone(), ctx.int_vec(coefficients.iter().copied()))
}

fn eq<'id>(local: &LocalSpace<'id>, ctx: &Context<'id>, coefficients: &[i64]) -> Constraint<'id> {
    Constraint::equality(local.clone(), ctx.int_vec(coefficients.iter().copied()))
}

fn capture_panic(f: impl FnOnce()) -> Box<dyn std::any::Any + Send> {
    match catch_unwind(AssertUnwindSafe(f)) {
        Err(payload) => payload,
        Ok(()) => panic!("operation did not panic"),
    }
}

fn panic_text(payload: &(dyn std::any::Any + Send)) -> &str {
    payload
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("<non-string panic>")
}

#[test]
fn plain_queries_remain_structural_while_semantic_queries_solve() {
    with_ctx(|ctx| {
        let local = LocalSpace::from(unit_set(&ctx).into_space());
        let contradictory = BasicSet::universe(unit_set(&ctx))
            .add_constraint(ineq(&local, &ctx, &[0, 1]))
            .add_constraint(ineq(&local, &ctx, &[-1, -1]));
        assert!(!contradictory.plain_is_empty());
        assert!(contradictory.is_empty());

        let tautology_local = LocalSpace::from(unit_set(&ctx).into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 1]));
        let tautology = BasicSet::from_local_space(tautology_local);
        assert!(!tautology.plain_is_universe());
        assert!(tautology.is_universe());

        let universe = BasicSet::universe(unit_set(&ctx));
        assert!(!tautology.plain_is_equal(&universe));
        assert!(tautology.is_equal(&universe).expect("same space"));
        assert!(tautology.is_subset(&universe).expect("same space"));
        let canonical =
            BasicSet::universe(unit_set(&ctx)).add_constraint(eq(&local, &ctx, &[0, 1]));
        assert!(
            canonical
                .is_disjoint(&BasicSet::universe(unit_set(&ctx)).add_constraint(ineq(
                    &local,
                    &ctx,
                    &[-1, 1]
                )))
                .expect("same space")
        );
    });
}

#[test]
fn exact_integer_and_rational_projection_diverge() {
    with_ctx(|ctx| {
        let local = LocalSpace::from(unit_set(&ctx).into_space());
        let integer = BasicSet::universe(unit_set(&ctx)).add_constraint(eq(&local, &ctx, &[-1, 2]));
        assert!(integer.clone().project_out_set(0..1).is_empty());
        let rational = BasicSet::universe(unit_set(&ctx))
            .set_rational(true)
            .add_constraint(eq(&local, &ctx, &[-1, 2]));
        assert!(!rational.clone().project_out_set(0..1).is_empty());
        assert!(!rational.is_subset(&integer).expect("same space"));
        assert!(integer.is_subset(&rational).expect("same space"));
        assert!(!rational.is_equal(&integer).expect("same space"));
        assert!(rational.is_disjoint(&integer).expect("same space"));

        let two_space =
            SetSpace::try_from_space(ctx.set_space(0, 2)).expect("two-dimensional set space");
        let local = LocalSpace::from(two_space.clone().into_space());
        let congruence =
            BasicSet::universe(two_space).add_constraint(eq(&local, &ctx, &[0, 1, -2]));
        let projected = congruence.project_out_set(1..2);
        let odd_local = LocalSpace::from(unit_set(&ctx).into_space());
        let odd = BasicSet::universe(unit_set(&ctx)).add_constraint(eq(&odd_local, &ctx, &[-1, 1]));
        assert!(projected.is_disjoint(&odd).expect("same space"));
    });
}

#[test]
fn equality_detection_redundancy_and_gist_are_semantic() {
    with_ctx(|ctx| {
        let local = LocalSpace::from(unit_set(&ctx).into_space());
        let paired = BasicSet::universe(unit_set(&ctx))
            .add_constraint(ineq(&local, &ctx, &[0, 1]))
            .add_constraint(ineq(&local, &ctx, &[0, -1]));
        let detected = paired.clone().detect_equalities();
        assert_eq!(detected.n_equality(), 1);
        assert_eq!(detected.n_inequality(), 0);
        assert!(detected.is_equal(&paired).expect("same space"));

        let redundant = BasicSet::universe(unit_set(&ctx))
            .add_constraint(ineq(&local, &ctx, &[0, 1]))
            .add_constraint(ineq(&local, &ctx, &[-1, 1]));
        let reduced = redundant.clone().remove_redundancies();
        assert_eq!(reduced.n_inequality(), 1);
        assert!(reduced.is_equal(&redundant).expect("same space"));

        let context =
            BasicSet::universe(unit_set(&ctx)).add_constraint(ineq(&local, &ctx, &[0, 1]));
        let value = context.clone().add_constraint(ineq(&local, &ctx, &[-2, 1]));
        let gist = value.clone().gist(context).expect("same space");
        assert_eq!(gist.n_inequality(), 1);
        assert!(
            gist.intersect(BasicSet::universe(unit_set(&ctx)).add_constraint(ineq(
                &local,
                &ctx,
                &[0, 1]
            )))
            .expect("same space")
            .is_equal(&value)
            .expect("same space")
        );
    });
}

#[test]
fn local_division_removal_and_compute_divs_preserve_integer_semantics() {
    with_ctx(|ctx| {
        let base = ctx.set_space(0, 1);
        let with_div = LocalSpace::from(base).add_division(2_i64, ctx.int_vec([0_i64, 1]));
        let constrained = BasicSet::from_local_space(with_div.clone()).add_constraint(eq(
            &with_div,
            &ctx,
            &[0, 0, 1],
        ));
        let projected = constrained.clone().remove_divs();
        assert_eq!(projected.local_space().n_div(), 0);
        let expected_local = LocalSpace::from(unit_set(&ctx).into_space());
        let expected = BasicSet::universe(unit_set(&ctx))
            .add_constraint(ineq(&expected_local, &ctx, &[0, 1]))
            .add_constraint(ineq(&expected_local, &ctx, &[1, -1]));
        assert!(projected.is_equal(&expected).expect("same space"));
        assert_eq!(
            constrained
                .clone()
                .remove_unknown_divs()
                .local_space()
                .n_div(),
            0
        );
        assert!(
            constrained
                .clone()
                .compute_divs()
                .is_equal(&Set::from_basic_set(expected.clone()))
                .expect("same space")
        );

        let map_local = LocalSpace::from(unit_map(&ctx).into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 1, 0]));
        let map = BasicMap::from_local_space(map_local.clone()).add_constraint(eq(
            &map_local,
            &ctx,
            &[0, 0, 0, 1],
        ));
        let projected = map.compute_divs();
        let expected_map_local = LocalSpace::from(unit_map(&ctx).into_space());
        let expected_map = BasicMap::universe(unit_map(&ctx))
            .add_constraint(ineq(&expected_map_local, &ctx, &[0, 1, 0]))
            .add_constraint(ineq(&expected_map_local, &ctx, &[1, -1, 0]));
        assert!(
            projected
                .is_equal(&isl::Map::from_basic_map(expected_map))
                .expect("same space")
        );
    });
}

#[test]
fn rational_finalization_and_division_no_ops_follow_c() {
    with_ctx(|ctx| {
        let local = LocalSpace::from(unit_set(&ctx).into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 1]));
        let rational = BasicSet::from_local_space(local).set_rational(true);
        assert!(rational.is_rational());
        assert_eq!(rational.local_space().n_div(), 0);

        let parameter = ctx.id("p");
        let named_space = SetSpace::try_from_space(ctx.set_space(1, 1).set_dim_id(
            SpaceDim::Param,
            0,
            parameter,
        ))
        .expect("named set space");
        let local = LocalSpace::from(named_space.into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 0, 1]));
        let known = BasicSet::from_local_space(local);
        assert_eq!(known.local_space().n_div(), 1);
        assert!(known.clone().remove_unknown_divs().plain_is_equal(&known));
        assert!(
            known
                .clone()
                .remove_local_divs_involving_params(0..1)
                .plain_is_equal(&known)
        );
        assert!(known.clone().remove_local_divs(0..0).plain_is_equal(&known));
    });
}

#[test]
fn division_dependencies_and_parameter_drops_use_exact_recursive_rules() {
    with_ctx(|ctx| {
        let p = ctx.id("p");
        let named = ctx.set_space(1, 1).set_dim_id(SpaceDim::Param, 0, p);
        let local = LocalSpace::from(named)
            .add_division(2_i64, ctx.int_vec([0_i64, 1, 0]))
            .add_division(2_i64, ctx.int_vec([0_i64, 0, 0, 1]));
        let set = BasicSet::from_local_space(local.clone()).add_constraint(ineq(
            &local,
            &ctx,
            &[0, 0, 0, 0, 1],
        ));
        let removed = set.remove_local_divs_involving_params(0..1);
        assert_eq!(removed.local_space().n_div(), 0);

        let unused = ctx.id("unused");
        let used = ctx.id("used");
        let local = LocalSpace::from(
            ctx.set_space(2, 0)
                .set_dim_id(SpaceDim::Param, 0, unused)
                .set_dim_id(SpaceDim::Param, 1, used.clone()),
        );
        let set =
            BasicSet::universe(SetSpace::try_from_space(local.space().clone()).expect("set space"))
                .add_constraint(ineq(&local, &ctx, &[0, 0, 1]));
        let dropped = set.drop_unused_params();
        assert_eq!(dropped.space().n_param(), 1);
        assert!(
            dropped
                .space()
                .find_dim_by_id(SpaceDim::Param, &used)
                .is_some()
        );
    });
}

#[test]
fn selective_div_removal_preserves_floor_implied_bounds() {
    with_ctx(|ctx| {
        let space =
            SetSpace::try_from_space(ctx.set_space(0, 3)).expect("three-dimensional set space");
        let local = LocalSpace::from(space.clone().into_space())
            .add_division(4_i64, ctx.int_vec([0_i64, 1, 2, 0]));
        let set = BasicSet::from_local_space(local.clone())
            .add_constraint(ineq(&local, &ctx, &[3, 1, 2, 0, 0]))
            .add_constraint(ineq(&local, &ctx, &[0, 0, 0, 1, -2]));
        let removed = set.remove_local_divs_involving_set(0..1);
        assert_eq!(removed.local_space().n_div(), 0);

        let point_local = LocalSpace::from(space.into_space());
        let excluded_point = BasicSet::from_constraints(
            point_local.clone(),
            vec![
                eq(&point_local, &ctx, &[3, 1, 0, 0]),
                eq(&point_local, &ctx, &[0, 0, 1, 0]),
                eq(&point_local, &ctx, &[3, 0, 0, 1]),
            ],
        );
        assert!(
            removed
                .intersect(excluded_point)
                .expect("same space")
                .is_empty()
        );
    });
}

#[test]
fn selective_div_removal_preserves_detected_modulo_cases() {
    with_ctx(|ctx| {
        let space =
            SetSpace::try_from_space(ctx.set_space(0, 2)).expect("two-dimensional set space");
        let local = LocalSpace::from(space.clone().into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 0, 1]));
        let set = BasicSet::from_local_space(local.clone())
            .add_constraint(ineq(&local, &ctx, &[0, -1, 2, -4]))
            .add_constraint(ineq(&local, &ctx, &[1, 1, -2, 4]))
            .add_constraint(ineq(&local, &ctx, &[0, 0, 1, 0]))
            .add_constraint(ineq(&local, &ctx, &[1, 0, -1, 0]));
        let removed = set.clone().remove_local_divs_involving_set(1..2);
        for x in -3..=4 {
            for y in -1..=2 {
                let point_local = LocalSpace::from(space.clone().into_space());
                let point = BasicSet::from_constraints(
                    point_local.clone(),
                    vec![
                        eq(&point_local, &ctx, &[-x, 1, 0]),
                        eq(&point_local, &ctx, &[-y, 0, 1]),
                    ],
                );
                let actual = !removed
                    .clone()
                    .intersect(point)
                    .expect("same space")
                    .is_empty();
                let expected =
                    (y == 0 && (-1..=0).contains(&x)) || (y == 1 && (1..=2).contains(&x));
                assert_eq!(actual, expected, "unexpected membership for ({x}, {y})");
            }
        }
        let expected_local = LocalSpace::from(space.clone().into_space());
        let expected = BasicSet::from_constraints(
            expected_local.clone(),
            vec![
                ineq(&expected_local, &ctx, &[0, 0, 1]),
                ineq(&expected_local, &ctx, &[1, 0, -1]),
                ineq(&expected_local, &ctx, &[0, -1, 2]),
                ineq(&expected_local, &ctx, &[1, 1, -2]),
            ],
        );
        let fallback = set.remove_local_divs_involving_set(0..2);
        let rows = |set: &BasicSet<'_>| {
            let mut rows = set
                .constraints()
                .into_iter()
                .map(|constraint| {
                    let coefficients = constraint.coefficients();
                    (0..coefficients.len())
                        .map(|position| {
                            coefficients
                                .element(position)
                                .to_i64()
                                .expect("small test coefficient")
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            rows.sort();
            rows
        };
        assert_eq!(fallback.local_space().n_div(), 0);
        assert_eq!(rows(&fallback), rows(&expected));
        assert!(fallback.plain_is_equal(&expected));
    });
}

#[test]
fn map_shaped_detected_modulo_uses_the_wrapped_affine_domain() {
    with_ctx(|ctx| {
        let space = unit_map(&ctx);
        let local = LocalSpace::from(space.clone().into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 0, 1]));
        let map = BasicMap::from_local_space(local.clone())
            .add_constraint(ineq(&local, &ctx, &[0, -1, 2, -4]))
            .add_constraint(ineq(&local, &ctx, &[1, 1, -2, 4]))
            .add_constraint(ineq(&local, &ctx, &[0, 0, 1, 0]))
            .add_constraint(ineq(&local, &ctx, &[1, 0, -1, 0]));
        let removed = map.remove_local_divs_involving_range(0..1);
        for input in -3..=4 {
            for output in -1..=2 {
                let point_local = LocalSpace::from(space.clone().into_space());
                let point = BasicMap::from_constraints(
                    point_local.clone(),
                    vec![
                        eq(&point_local, &ctx, &[-input, 1, 0]),
                        eq(&point_local, &ctx, &[-output, 0, 1]),
                    ],
                );
                let actual = !removed
                    .clone()
                    .intersect(point)
                    .expect("same space")
                    .is_empty();
                let expected = (output == 0 && (-1..=0).contains(&input))
                    || (output == 1 && (1..=2).contains(&input));
                assert_eq!(
                    actual, expected,
                    "unexpected membership for [{input} -> {output}]"
                );
            }
        }
    });
}

#[test]
fn detected_modulo_retains_replacement_divisions_when_required() {
    with_ctx(|ctx| {
        let space =
            SetSpace::try_from_space(ctx.set_space(0, 3)).expect("three-dimensional set space");
        let local = LocalSpace::from(space.clone().into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 0, 1, 1]));
        let set = BasicSet::from_local_space(local.clone())
            .add_constraint(ineq(&local, &ctx, &[0, -1, 2, 0, -4]))
            .add_constraint(ineq(&local, &ctx, &[1, 1, -2, 0, 4]))
            .add_constraint(ineq(&local, &ctx, &[0, 0, 1, 0, 0]))
            .add_constraint(ineq(&local, &ctx, &[1, 0, -1, 0, 0]));
        let removed = set.remove_local_divs_involving_set(1..2);
        assert_eq!(removed.local_space().n_div(), 3);

        for ([x, y, z], expected) in [([-3, 1, 1], true), ([1, 1, 1], false)] {
            let point_local = LocalSpace::from(space.clone().into_space());
            let point = BasicSet::from_constraints(
                point_local.clone(),
                vec![
                    eq(&point_local, &ctx, &[-x, 1, 0, 0]),
                    eq(&point_local, &ctx, &[-y, 0, 1, 0]),
                    eq(&point_local, &ctx, &[-z, 0, 0, 1]),
                ],
            );
            assert_eq!(
                !removed
                    .clone()
                    .intersect(point)
                    .expect("same space")
                    .is_empty(),
                expected,
                "unexpected membership for ({x}, {y}, {z})"
            );
        }
    });
}

#[test]
fn known_division_simplification_runs_each_c_phase() {
    with_ctx(|ctx| {
        let visible =
            SetSpace::try_from_space(ctx.set_space(0, 3)).expect("three-dimensional set space");
        let local = LocalSpace::from(visible.clone().into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 1, 0, 0]));
        let retained = BasicSet::from_local_space(local.clone())
            .add_constraint(ineq(&local, &ctx, &[0, 0, 0, 1, 2]))
            .add_constraint(ineq(&local, &ctx, &[0, 0, -1, 0, 1]))
            .add_constraint(ineq(&local, &ctx, &[0, 0, 0, 0, -1]))
            .set_rational(true);
        assert_eq!(retained.local_space().n_div(), 1);
        let point_local = LocalSpace::from(visible.clone().into_space());
        let point = BasicSet::universe(visible)
            .set_rational(true)
            .add_constraint(eq(&point_local, &ctx, &[-4, 5, 0, 0]))
            .add_constraint(eq(&point_local, &ctx, &[-2, 0, 5, 0]))
            .add_constraint(eq(&point_local, &ctx, &[-1, 0, 0, 1]));
        let intersection = retained.intersect(point).expect("same space");
        assert!(!intersection.is_empty(), "{intersection:?}");

        let pair_space =
            SetSpace::try_from_space(ctx.set_space(0, 2)).expect("two-dimensional set space");
        let half = LocalSpace::from(pair_space.clone().into_space())
            .add_division(2_i64, ctx.int_vec([0_i64, 1, 0]));
        let equality_eliminated = BasicSet::from_local_space(half.clone()).add_constraint(eq(
            &half,
            &ctx,
            &[0, 0, -1, 1],
        ));
        assert_eq!(equality_eliminated.local_space().n_div(), 0);

        let integral = LocalSpace::from(pair_space.clone().into_space())
            .add_division(1_i64, ctx.int_vec([0_i64, 1, 0]));
        let integral_eliminated = BasicSet::from_local_space(integral.clone())
            .add_constraint(ineq(&integral, &ctx, &[0, 0, 1, 2]));
        assert_eq!(integral_eliminated.local_space().n_div(), 0);
        let expected_local = LocalSpace::from(pair_space.clone().into_space());
        let expected =
            BasicSet::universe(pair_space).add_constraint(ineq(&expected_local, &ctx, &[0, 2, 1]));
        assert!(integral_eliminated.is_equal(&expected).expect("same space"));
        let unit =
            LocalSpace::from(ctx.set_space(0, 2)).add_division(1_i64, ctx.int_vec([0_i64, 1, 0]));
        let unit_bounded = BasicSet::from_local_space(unit.clone()).add_constraint(ineq(
            &unit,
            &ctx,
            &[-1, 0, 0, 1],
        ));
        let unit_expected_local = LocalSpace::from(ctx.set_space(0, 2));
        let unit_expected = BasicSet::from_local_space(unit_expected_local.clone())
            .add_constraint(ineq(&unit_expected_local, &ctx, &[-1, 1, 0]));
        assert_eq!(unit_bounded.local_space().n_div(), 0);
        assert!(unit_bounded.is_equal(&unit_expected).expect("same space"));

        let duplicate = LocalSpace::from(ctx.set_space(0, 2))
            .add_division(2_i64, ctx.int_vec([0_i64, 1, 0]))
            .add_division(2_i64, ctx.int_vec([0_i64, 1, 0, 0]));
        let deduplicated = BasicSet::from_local_space(duplicate.clone()).add_constraint(ineq(
            &duplicate,
            &ctx,
            &[0, 0, 1, 1, 1],
        ));
        assert_eq!(deduplicated.local_space().n_div(), 1);
        assert!(
            deduplicated
                .constraints()
                .iter()
                .any(|constraint| { constraint.coefficients().element(3).to_i64() == Some(2) })
        );
    });
}

#[test]
fn separately_supplied_unknown_divisions_remain_independent() {
    with_ctx(|ctx| {
        let local = LocalSpace::from(unit_set(&ctx).into_space()).add_unknown();
        let set = BasicSet::from_local_space(local.clone())
            .add_constraint(ineq(&local, &ctx, &[0, -1, 1]))
            .add_constraint(ineq(&local, &ctx, &[0, 0, -1]));
        assert_eq!(set.local_space().n_div(), 0);
        assert!(set.is_universe());
    });
}

#[test]
fn map_direction_sum_and_parameter_alignment_follow_tuple_contracts() {
    with_ctx(|ctx| {
        let map_space = unit_map(&ctx);
        let local = LocalSpace::from(map_space.clone().into_space());
        let identity =
            BasicMap::universe(map_space.clone()).add_constraint(eq(&local, &ctx, &[0, -1, 1]));
        let shifted =
            BasicMap::universe(map_space.clone()).add_constraint(eq(&local, &ctx, &[-1, -1, 1]));
        assert!(identity.clone().is_single_valued());
        let reversed = shifted.clone().reverse();
        assert!(reversed.clone().reverse().plain_is_equal(&shifted));
        let sum = identity.sum(shifted).expect("same space");
        assert!(sum.is_single_valued());

        let a = ctx.id("a");
        let b = ctx.id("b");
        let left_space = MapSpace::try_from_space(
            ctx.map_space(2, 1, 1)
                .set_dim_id(SpaceDim::Param, 0, a.clone())
                .set_dim_id(SpaceDim::Param, 1, b.clone()),
        )
        .expect("left map space");
        let right_space = MapSpace::try_from_space(
            ctx.map_space(2, 1, 1)
                .set_dim_id(SpaceDim::Param, 0, b)
                .set_dim_id(SpaceDim::Param, 1, a),
        )
        .expect("right map space");
        let aligned = BasicMap::universe(left_space)
            .intersect(BasicMap::universe(right_space))
            .expect("named parameters align");
        assert_eq!(aligned.space().n_param(), 2);
    });
}

#[test]
fn mixed_integer_and_rational_disjuncts_are_checked_together() {
    with_ctx(|ctx| {
        let space = unit_map(&ctx);
        let local = LocalSpace::from(space.clone().into_space());
        let integer =
            BasicMap::universe(space.clone()).add_constraint(eq(&local, &ctx, &[0, 0, 1]));
        let rational = BasicMap::universe(space)
            .set_rational(true)
            .add_constraint(eq(&local, &ctx, &[-1, 0, 2]));
        assert!(integer.is_single_valued());
        assert!(rational.is_single_valued());
        assert!(
            !integer
                .union(rational)
                .expect("same space")
                .is_single_valued()
        );
    });
}

#[test]
fn explicit_empty_relations_retain_full_runtime_space() {
    with_ctx(|ctx| {
        let p = ctx.id("p");
        let domain = ctx.id("domain");
        let range = ctx.id("range");
        let space = MapSpace::try_from_space(
            ctx.map_space(1, 2, 3)
                .set_dim_id(SpaceDim::Param, 0, p.clone())
                .set_tuple_id(SpaceTuple::In, domain.clone())
                .set_tuple_id(SpaceTuple::Out, range.clone()),
        )
        .expect("metadata-rich map space");
        let empty = BasicMap::empty(space);
        assert!(empty.plain_is_empty());
        assert!(empty.is_empty());
        assert_eq!(empty.space().n_param(), 1);
        assert_eq!(empty.space().dim(SpaceDim::In), Some(2));
        assert_eq!(empty.space().dim(SpaceDim::Out), Some(3));
        assert_eq!(empty.space().dim_id(SpaceDim::Param, 0), Some(&p));
        assert_eq!(empty.space().tuple_id(SpaceTuple::In), Some(&domain));
        assert_eq!(empty.space().tuple_id(SpaceTuple::Out), Some(&range));
        assert!(empty.clone().domain().plain_is_empty());
        assert!(empty.range().plain_is_empty());
    });
}

#[test]
fn constraint_insertion_requires_an_identical_local_space() {
    with_ctx(|ctx| {
        let set_local = LocalSpace::from(unit_set(&ctx).into_space());
        let mismatched_set_local = set_local.clone().add_unknown();
        let set = BasicSet::from_local_space(set_local);
        let set_witness = set.clone();
        let panic = capture_panic(|| {
            let _ = set.add_constraint(eq(
                &mismatched_set_local,
                &ctx,
                &[0, 0, 0],
            ));
        });
        assert_eq!(
            panic_text(&*panic),
            "constraint has a different local space"
        );
        assert!(set_witness.plain_is_universe());

        let map_local = LocalSpace::from(unit_map(&ctx).into_space());
        let mismatched_map_local = map_local.clone().add_unknown();
        let map = BasicMap::from_local_space(map_local);
        let map_witness = map.clone();
        let panic = capture_panic(|| {
            let _ = map.add_constraint(eq(
                &mismatched_map_local,
                &ctx,
                &[0, 0, 0, 0],
            ));
        });
        assert_eq!(
            panic_text(&*panic),
            "constraint has a different local space"
        );
        assert!(map_witness.plain_is_universe());
    });
}

#[test]
fn cancellation_and_budget_restore_after_success_error_and_panic() {
    with_ctx(|ctx| {
        let local = LocalSpace::from(unit_set(&ctx).into_space());
        let set = BasicSet::universe(unit_set(&ctx))
            .add_constraint(ineq(&local, &ctx, &[0, 1]))
            .add_constraint(ineq(&local, &ctx, &[10, -1]));

        let token = ctx.cancel_token();
        token.cancel();
        let cancelled = ctx
            .with_cancellation(&token, |_| set.is_empty())
            .expect_err("cancelled before work");
        assert_eq!(cancelled.kind, isl::CancelKind::TokenCancelled);

        let live = ctx.cancel_token();
        assert_eq!(
            ctx.try_with_cancellation(&live, |_| Err::<(), _>("user")),
            Err(isl::ScopeError::User("user"))
        );
        assert_eq!(ctx.with_cancellation(&live, |_| set.is_empty()), Ok(false));
        let panic = capture_panic(|| {
            let live = ctx.cancel_token();
            let _ = ctx.with_cancellation(&live, |_| -> () { panic!("cancel scope panic") });
        });
        assert_eq!(panic_text(&*panic), "cancel scope panic");
        let live = ctx.cancel_token();
        assert_eq!(ctx.with_cancellation(&live, |_| set.is_empty()), Ok(false));
        let exhausted = ctx
            .with_work_budget(WorkBudget::new(0), |_| set.is_empty())
            .expect_err("zero budget");
        assert_eq!(exhausted.limit(), 0);
        assert_eq!(exhausted.consumed(), 1);

        assert_eq!(ctx.with_work_budget(WorkBudget::new(4), |_| 7_u8), Ok(7));
        let nested = ctx
            .with_work_budget(WorkBudget::new(0), |_| {
                ctx.with_work_budget(WorkBudget::new(2), |_| set.is_empty())
            })
            .expect_err("outer budget wins");
        assert_eq!(nested.limit(), 0);
        assert_eq!(nested.consumed(), 1);

        let panic = capture_panic(|| {
            let _ = ctx.with_work_budget(WorkBudget::new(4), |_| -> () {
                panic!("budget scope panic")
            });
        });
        assert_eq!(panic_text(&*panic), "budget scope panic");
        assert_eq!(
            ctx.with_work_budget(WorkBudget::new(100), |_| set.is_empty()),
            Ok(false)
        );
    });
}

#[test]
fn compatibility_errors_reject_before_consuming_unique_owners() {
    with_ctx(|ctx| {
        let left_space =
            SetSpace::try_from_space(ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "left"))
                .expect("left set space");
        let right_space =
            SetSpace::try_from_space(ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "right"))
                .expect("right set space");
        let left = BasicSet::universe(left_space);
        let right = BasicSet::universe(right_space);
        let left_witness = left.clone();
        let right_witness = right.clone();
        let error = left.intersect(right).expect_err("tuple names conflict");
        assert_eq!(error.left_space().tuple_name(SpaceTuple::Set), Some("left"));
        assert_eq!(
            error.right_space().tuple_name(SpaceTuple::Set),
            Some("right")
        );
        assert!(left_witness.plain_is_universe());
        assert!(right_witness.plain_is_universe());
    });
}
