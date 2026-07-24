use isl::{
    Aff, Context, Dyn, Id, MultiAff, MultiId, MultiPwAff, MultiUnionPwAff, MultiVal, Parse, PwAff,
    PwMultiAff, Set, UnionPwAff, UnionPwMultiAff, Val,
};

#[test]
fn affine_constant_and_scalar_transforms_are_observable() {
    let ctx = Context::new();
    let constant = Aff::<Dyn>::parse(&ctx, "{ [i] -> [5] }").unwrap();
    assert!(constant.is_constant());
    assert_eq!(constant.constant().unwrap().to_string(), "5");
    assert_eq!(
        constant
            .clone()
            .add_constant(3)
            .constant()
            .unwrap()
            .to_string(),
        "8"
    );
    assert_eq!(constant.modulo(3).constant().unwrap().to_string(), "2");

    let variable = Aff::<Dyn>::parse(&ctx, "{ [i] -> [i] }").unwrap();
    assert!(!variable.is_constant());
    assert_eq!(variable.constant(), None);
}

#[test]
fn affine_evaluation_rejects_space_mismatches() {
    let ctx = Context::new();
    let affine: Aff = ctx.parse("[n] -> { A[i] -> [n + i] }").unwrap();
    let matching: Set = ctx.parse("[n] -> { A[i] : n = 1 and i = 2 }").unwrap();
    assert_eq!(
        affine
            .eval(&matching.sample_point().expect("matching point"))
            .to_i64(),
        Some(3)
    );

    let wrong_parameter: Set = ctx.parse("[m] -> { A[i] : m = 1 and i = 2 }").unwrap();
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            affine.eval(&wrong_parameter.sample_point().expect("parameter point"))
        }))
        .is_err()
    );

    let wrong_tuple: Set = ctx.parse("[n] -> { B[i] : n = 1 and i = 2 }").unwrap();
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            affine.eval(&wrong_tuple.sample_point().expect("tuple point"))
        }))
        .is_err()
    );
}

#[test]
fn multi_val_operations_are_elementwise_and_copy_on_write() {
    let ctx = Context::new();
    let original = MultiVal::<Dyn>::from_values(&ctx, [1, 4]);
    let changed = original.clone().add_val(2).scale(3);
    assert_eq!(original.at(0).to_string(), "1");
    assert_eq!(original.at(1).to_string(), "4");
    assert_eq!(changed.at(0).to_string(), "9");
    assert_eq!(changed.at(1).to_string(), "18");

    let other = MultiVal::<Dyn>::from_values(&ctx, [5, 2]);
    let minimum = original.clone().min(other.clone());
    let maximum = original.clone().max(other);
    assert_eq!(
        minimum.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["1", "2"]
    );
    assert_eq!(
        maximum.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["5", "4"]
    );
    assert!(original.clone().set(0, Val::nan(&ctx)).involves_nan());
}

#[test]
fn multi_value_and_id_products_preserve_order() {
    let ctx = Context::new();
    let values = MultiVal::<Dyn>::from_values(&ctx, [1, 2])
        .flat_range_product(MultiVal::<Dyn>::from_values(&ctx, [3]));
    assert_eq!(
        values.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["1", "2", "3"]
    );

    let left = MultiId::<Dyn>::new(&ctx, vec![Some(Id::new(&ctx, "a")), None]);
    let replaced = left.clone().set(1, Some(Id::new(&ctx, "b")));
    assert_eq!(left.at(1), None);
    assert_eq!(replaced.at(1).map(Id::name), Some("b"));
    let product =
        replaced.flat_range_product(MultiId::<Dyn>::new(&ctx, vec![Some(Id::new(&ctx, "c"))]));
    assert_eq!(
        product
            .iter()
            .map(|id| id.map(Id::name))
            .collect::<Vec<_>>(),
        [Some("a"), Some("b"), Some("c")]
    );
}

#[test]
fn piecewise_affine_conversions_and_domain_operations_are_semantic() {
    let ctx = Context::new();
    let affine = Aff::<Dyn>::parse(&ctx, "{ [i] -> [i + 2] }").unwrap();
    let piecewise = PwAff::from_aff(affine.clone());
    assert!(piecewise.as_aff().unwrap().plain_is_equal(&affine));
    assert_eq!(piecewise.space().dim(isl::SpaceDim::Set), 1);
    assert_eq!(piecewise.as_map().dim(isl::MapDim::Out), 1);

    let constant = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [5] : 0 <= i <= 2 }")
        .unwrap()
        .add_constant(2)
        .modulo(4);
    assert_eq!(constant.max_val().to_string(), "3");
    assert_eq!(constant.params().dim(isl::SetDim::Set), 0);
}

#[test]
fn multi_affine_arithmetic_and_conversions_preserve_components() {
    let ctx = Context::new();
    let multi = MultiAff::<Dyn, Dyn>::parse(&ctx, "{ [i] -> [i, 2] }").unwrap();
    let changed = multi
        .clone()
        .add_constant_multi(MultiVal::from_values(&ctx, [1, 3]))
        .scale_multi(MultiVal::from_values(&ctx, [2, 4]));
    let point = Set::<Dyn>::parse(&ctx, "{ [1] }")
        .unwrap()
        .sample_point()
        .unwrap();
    assert_eq!(changed.at(0).eval(&point).to_string(), "4");
    assert_eq!(changed.at(1).constant().unwrap().to_string(), "20");
    assert_eq!(multi.as_map().dim(isl::MapDim::Out), 2);
    assert_eq!(multi.as_set().dim(isl::SetDim::Set), 3);
    assert_eq!(multi.clone().to_pw_multi_aff().pieces().len(), 1);
    assert_eq!(multi.to_multi_pw_aff().len(), 2);
}

#[test]
fn piecewise_multi_and_union_affine_wrappers_delegate_semantically() {
    let ctx = Context::new();
    let piecewise = PwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ [i] -> [i, 2] : 0 <= i <= 2 }").unwrap();
    let changed = piecewise
        .clone()
        .add_constant_multi(MultiVal::from_values(&ctx, [1, 3]));
    assert_eq!(changed.at(1).max_val().to_string(), "5");
    assert_eq!(changed.space().dim(isl::SpaceDim::Out), 2);
    assert_eq!(changed.as_map().dim(isl::MapDim::Out), 2);

    let wrapped = MultiPwAff::from_pw_multi_aff(changed.clone());
    assert_eq!(wrapped.len(), 2);
    assert!(wrapped.to_pw_multi_aff().plain_is_equal(&changed));

    let union = UnionPwAff::<Dyn>::parse(&ctx, "{ A[i] -> [i]; B[j] -> [j + 1] }").unwrap();
    assert!(
        union
            .clone()
            .add_constant(2)
            .sub(union.clone())
            .pieces()
            .all(|(domain, affine)| {
                assert_eq!(domain.dim(isl::SetDim::Set), 1, "{domain}");
                let point = domain.sample_point().unwrap();
                affine.eval(&point).to_string() == "2"
            })
    );
    assert!(union.clone().union_add(union).pieces().len() >= 2);
}

#[test]
fn affine_extrema_use_exact_integer_optimization_on_unbounded_domains() {
    let ctx = Context::new();
    let increasing = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [i] : i >= 3 }").unwrap();
    assert_eq!(increasing.min_val(), ctx.parse::<Val>("3").unwrap());
    assert!(increasing.max_val().is_pos_infinity());

    let decreasing = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [-i] : i >= 3 }").unwrap();
    assert_eq!(decreasing.max_val(), ctx.parse::<Val>("-3").unwrap());
    assert!(decreasing.min_val().is_neg_infinity());
}

#[test]
fn piecewise_min_max_partition_crossing_domains_and_optimize_modulo() {
    let ctx = Context::new();
    let left = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [i] : -2 <= i <= 2 }").unwrap();
    let right = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [-i] : -2 <= i <= 2 }").unwrap();
    let minimum = left.clone().min(right.clone()).coalesce();
    let maximum = left.max(right).coalesce();
    assert_eq!(minimum.min_val(), ctx.parse::<Val>("-2").unwrap());
    assert_eq!(minimum.max_val(), ctx.parse::<Val>("0").unwrap());
    assert_eq!(maximum.min_val(), ctx.parse::<Val>("0").unwrap());
    assert_eq!(maximum.max_val(), ctx.parse::<Val>("2").unwrap());

    let variable = Aff::<Dyn>::parse(&ctx, "{ [i] -> [i] }")
        .unwrap()
        .to_pw_aff()
        .intersect_domain(Set::<Dyn>::parse(&ctx, "{ [i] : i >= 0 }").unwrap())
        .modulo(3);
    assert_eq!(variable.min_val(), Val::zero(&ctx));
    assert_eq!(variable.max_val(), ctx.parse::<Val>("2").unwrap());
}

#[test]
fn affine_floor_normalizes_combined_rational_expressions() {
    let ctx = Context::new();
    let variable = Aff::<Dyn>::parse(&ctx, "{ [i] -> [i] }").unwrap();
    let third = Aff::<Dyn>::parse(&ctx, "{ [i] -> [1] }")
        .unwrap()
        .scale_down(3);
    let floor = variable.scale_down(2).add(third).floor();
    for (coordinate, expected) in [(0, "0"), (1, "0"), (2, "1")] {
        let point = Set::<Dyn>::parse(&ctx, &format!("{{ [{coordinate}] }}"))
            .unwrap()
            .sample_point()
            .unwrap();
        assert_eq!(floor.eval(&point).to_string(), expected);
    }
}

#[test]
fn union_affine_union_add_preserves_symmetric_difference_domains() {
    let ctx = Context::new();
    let left = UnionPwAff::<Dyn>::parse(&ctx, "{ A[i] -> [1] : 0 <= i <= 2; B[i] -> [5] : i = 0 }")
        .unwrap();
    let right =
        UnionPwAff::<Dyn>::parse(&ctx, "{ A[i] -> [2] : 1 <= i <= 3; C[i] -> [7] : i = 0 }")
            .unwrap();
    assert!(left.as_pw_aff().is_none());
    let expected = UnionPwAff::<Dyn>::parse(
        &ctx,
        "{ A[i] -> [1] : i = 0; A[i] -> [3] : 1 <= i <= 2; A[i] -> [2] : i = 3; B[i] -> [5] : i = 0; C[i] -> [7] : i = 0 }",
    )
    .unwrap();
    assert!(left.union_add(right).is_equal(&expected));
}

#[test]
fn affine_parameter_gist_substitutes_fixed_context_values() {
    let ctx = Context::new();
    let affine = Aff::<Dyn>::parse(&ctx, "[n] -> { [i] -> [n + i] }").unwrap();
    let context = Set::<Dyn>::parse(&ctx, "[n] -> { [] : n = 3 }").unwrap();
    let simplified = affine.gist_params(&context);
    let expected = Aff::<Dyn>::parse(&ctx, "[n] -> { [i] -> [3 + i] }").unwrap();
    assert!(simplified.is_equal(&expected));
}

#[test]
fn affine_pullback_composes_expressions_and_domains() {
    let ctx = Context::new();
    let affine = Aff::<Dyn>::parse(&ctx, "{ [j] -> [j + 1] }").unwrap();
    let pullback = MultiAff::<Dyn, Dyn>::parse(&ctx, "{ [i] -> [2 * i] }").unwrap();
    let composed = affine.pullback_multi_aff(pullback);
    let point = Set::<Dyn>::parse(&ctx, "{ [3] }")
        .unwrap()
        .sample_point()
        .unwrap();
    assert_eq!(composed.eval(&point).to_string(), "7");
}

#[test]
fn truncated_piecewise_division_rounds_toward_zero() {
    let ctx = Context::new();
    let numerator = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [i] : -4 <= i <= 4 }").unwrap();
    let denominator = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [3] : -4 <= i <= 4 }").unwrap();
    let quotient = numerator.clone().trunc_div(denominator.clone());
    let remainder = numerator.trunc_rem(denominator);
    for (coordinate, expected_q, expected_r) in [
        (-4, "-1", "-1"),
        (-2, "0", "-2"),
        (0, "0", "0"),
        (4, "1", "1"),
    ] {
        let point = Set::<Dyn>::parse(&ctx, &format!("{{ [{coordinate}] }}"))
            .unwrap()
            .sample_point()
            .unwrap();
        assert_eq!(quotient.eval(&point).to_string(), expected_q);
        assert_eq!(remainder.eval(&point).to_string(), expected_r);
    }
}

#[test]
fn piecewise_condition_selects_zero_and_nonzero_branches() {
    let ctx = Context::new();
    let condition = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [i] : 0 <= i <= 1 }").unwrap();
    let when_true = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [10] : 0 <= i <= 1 }").unwrap();
    let when_false = PwAff::<Dyn>::parse(&ctx, "{ [i] -> [20] : 0 <= i <= 1 }").unwrap();
    let selected = condition.cond(when_true, when_false);
    for (coordinate, expected) in [(0, "20"), (1, "10")] {
        let point = Set::<Dyn>::parse(&ctx, &format!("{{ [{coordinate}] }}"))
            .unwrap()
            .sample_point()
            .unwrap();
        assert_eq!(selected.eval(&point).to_string(), expected);
    }
}

#[test]
fn piecewise_multi_affine_component_extrema_are_exact() {
    let ctx = Context::new();
    let multi = PwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ [i] -> [i, -i] : -2 <= i <= 3 }").unwrap();
    assert_eq!(
        multi
            .min_multi_val()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["-2", "-3"],
    );
    assert_eq!(
        multi
            .max_multi_val()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["3", "2"],
    );
}

#[test]
fn union_pw_multi_aff_add_matches_only_equal_tuple_spaces() {
    let ctx = Context::new();
    let left =
        UnionPwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ A[i] -> [(i), (2i)]; B[j] -> [(j + 1)] }")
            .unwrap();
    let right = UnionPwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ A[i] -> [(1), (-i)]; B[j] -> [(2j)] }")
        .unwrap();
    let expected =
        UnionPwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ A[i] -> [(i + 1), i]; B[j] -> [(3j + 1)] }")
            .unwrap();
    let sum = left.add(right);
    assert_eq!(sum.len(), 2);
    assert!(sum.as_union_map().is_equal(&expected.as_union_map()));
    assert!(PwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ A[i] -> [i]; B[j] -> [j] }",).is_err());
}

#[test]
fn union_affine_pullback_composes_matching_tuple_spaces() {
    let ctx = Context::new();
    let affine = UnionPwAff::<Dyn>::parse(&ctx, "{ A[j] -> [j + 1]; B[j] -> [2 * j] }").unwrap();
    let pullback =
        UnionPwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ X[i] -> A[2 * i]; Y[i] -> B[i + 3] }").unwrap();
    let expected =
        UnionPwAff::<Dyn>::parse(&ctx, "{ X[i] -> [2 * i + 1]; Y[i] -> [2 * i + 6] }").unwrap();
    assert!(
        affine
            .pullback_union_pw_multi_aff(pullback)
            .is_equal(&expected)
    );

    let outer =
        UnionPwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ A[j] -> C[j + 1, 2 * j]; B[j] -> D[j] }")
            .unwrap();
    let pullback =
        UnionPwMultiAff::<Dyn, Dyn>::parse(&ctx, "{ X[i] -> A[2 * i]; Y[i] -> B[i + 3] }").unwrap();
    let expected = UnionPwMultiAff::<Dyn, Dyn>::parse(
        &ctx,
        "{ X[i] -> C[2 * i + 1, 4 * i]; Y[i] -> D[i + 3] }",
    )
    .unwrap();
    let composed = outer.clone().pullback_union_pw_multi_aff(pullback.clone());
    assert!(composed.as_union_map().is_equal(&expected.as_union_map()));
    let applied = pullback.clone().apply_union_pw_multi_aff(outer);
    assert!(applied.as_union_map().is_equal(&expected.as_union_map()));

    let multi = MultiUnionPwAff::<Dyn, Dyn>::parse(
        &ctx,
        "[{ A[j] -> [j + 1]; B[j] -> [2 * j] }, { A[j] -> [3 * j]; B[j] -> [j - 1] }]",
    )
    .unwrap();
    let expected = MultiUnionPwAff::<Dyn, Dyn>::parse(
        &ctx,
        "[{ X[i] -> [2 * i + 1]; Y[i] -> [2 * i + 6] }, { X[i] -> [6 * i]; Y[i] -> [i + 2] }]",
    )
    .unwrap();
    let composed = multi.pullback_union_pw_multi_aff(pullback);
    assert!(composed.as_union_map().is_equal(&expected.as_union_map()));
}

#[test]
fn affine_binding_domain_reversal_and_parameter_pruning_are_semantic() {
    let ctx = Context::new();
    let affine = Aff::<Dyn>::parse(&ctx, "[n] -> { [i] -> [n + i] }").unwrap();
    let bound = affine.bind_id(Id::new(&ctx, "x"));
    let expected: Set = ctx.parse("[n, x] -> { [i] : x = n + i }").unwrap();
    assert!(bound.is_equal(&expected));

    let wrapped = Aff::<Dyn>::parse(&ctx, "{ [A[i] -> B[j]] -> [i + 2 * j] }").unwrap();
    let reversed = wrapped.domain_reverse();
    let expected = Aff::<Dyn>::parse(&ctx, "{ [B[j] -> A[i]] -> [i + 2 * j] }").unwrap();
    assert!(reversed.is_equal(&expected));

    let piecewise = PwAff::<Dyn>::parse(&ctx, "[n, unused] -> { [i] -> [n + i] : 0 <= i <= 2 }")
        .unwrap()
        .drop_unused_params();
    assert_eq!(piecewise.space().dim(isl::SpaceDim::Param), 1);

    let union = UnionPwAff::<Dyn>::parse(&ctx, "{ A[i] -> [i]; B[j] -> [j + 1] }").unwrap();
    let bound = union.bind_id(Id::new(&ctx, "value"));
    let expected = ctx
        .parse("[value] -> { A[i] : value = i; B[j] : value = j + 1 }")
        .unwrap();
    assert!(bound.is_equal(&expected));
}
