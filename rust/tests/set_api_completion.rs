use isl::{
    BasicMap, BasicSet, Context, Dyn, FixedBox, Id, Map, MultiAff, MultiId, MultiVal, Parse,
    PwMultiAff, Set, SetDim, SetSpace, SpaceDim, SpaceTuple, UnionMap, UnionPwMultiAff, UnionSet,
    Val,
};

#[test]
fn point_roundtrip_preserves_parameters_names_and_wrapped_tuple_shape() {
    let ctx = Context::new();
    let set: Set = ctx
        .parse("[n] -> { [A[i] -> B[j]] : n = 3 and i = 1 and j = 2 }")
        .unwrap();
    let point = set.sample_point().unwrap();
    assert_eq!(point.parameter(0), &ctx.parse::<Val>("3").unwrap());
    assert_eq!(
        point
            .multi_val()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["1", "2"]
    );
    assert_eq!(point.space().dim_name(SpaceDim::Param, 0), Some("n"));
    assert!(point.space().is_wrapping());
    assert!(point.to_set().is_equal(&set));
}

#[test]
fn bounds_fixed_values_stride_and_samples_cover_boundary_cases() {
    let ctx = Context::new();
    let base: Set = ctx
        .parse("{ S[i, j] : -4 <= i <= 4 and -4 <= j <= 4 }")
        .unwrap();
    let lower = MultiVal::<Dyn>::from_values(&ctx, [-2, -1]);
    let upper = MultiVal::<Dyn>::from_values(&ctx, [2, 3]);
    let bounded = base
        .lower_bound_multi_val(&lower)
        .upper_bound_multi_val(&upper);
    assert_eq!(bounded.dim_min_val(0), ctx.parse::<Val>("-2").unwrap());
    assert_eq!(bounded.dim_max_val(1), ctx.parse::<Val>("3").unwrap());

    let fixed: Set = ctx.parse("{ S[i, j] : i = -2 and j = 3 }").unwrap();
    assert_eq!(
        fixed
            .fixed_values()
            .unwrap()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["-2", "3"]
    );
    assert!(fixed.is_singleton());
    assert!(fixed.sample().to_set().is_equal(&fixed));

    let even: Set = ctx.parse("{ E[i] : 0 <= i <= 6 and i mod 2 = 0 }").unwrap();
    let stride = even.stride(0);
    assert_eq!(stride.offset, Val::zero(&ctx));
    assert_eq!(stride.stride, ctx.parse::<Val>("2").unwrap());
    assert!(even.fixed_values().is_none());
}

#[test]
fn apply_identity_translation_and_insert_domain_are_relational() {
    let ctx = Context::new();
    let domain: Set = ctx.parse("{ A[i] : i = 1 }").unwrap();
    let relation: Map = ctx.parse("{ A[i] -> B[j] : j = i + 1 }").unwrap();
    let expected: Set = ctx.parse("{ B[j] : j = 2 }").unwrap();
    assert!(domain.clone().apply(relation).is_equal(&expected));

    let identity: Map = ctx.parse("{ A[i] -> A[j] : i = 1 and j = 1 }").unwrap();
    assert!(domain.clone().identity().is_equal(&identity));

    let deltas: Set = ctx.parse("{ D[d] : d = 2 }").unwrap();
    let translation: Map = ctx.parse("{ D[i] -> D[j] : j = i + 2 }").unwrap();
    assert!(deltas.translation().is_equal(&translation));

    let range: Set = ctx.parse("{ B[j] : 1 <= j <= 3 }").unwrap();
    let inserted = range.insert_domain(SetSpace::<Dyn>::new(&ctx, 0, 1));
    let expected_inserted: Map = ctx.parse("{ [i] -> B[j] : 1 <= j <= 3 }").unwrap();
    assert!(inserted.is_equal(&expected_inserted));
}

#[test]
fn parameter_projection_gist_and_unused_parameter_removal_are_semantic() {
    let ctx = Context::new();
    let set: Set = ctx
        .parse("[n, m] -> { A[i] : i = n and 0 <= n <= 2 }")
        .unwrap();
    let dropped = set.clone().drop_unused_params();
    assert_eq!(dropped.dim(SetDim::Param), 1);
    assert_eq!(dropped.space().dim_name(SpaceDim::Param, 0), Some("n"));

    let projected = set.project_out_param_id(&Id::new(&ctx, "n"));
    let expected: Set = ctx.parse("[m] -> { A[i] : 0 <= i <= 2 }").unwrap();
    assert!(projected.is_equal(&expected));

    let values: Set = ctx
        .parse("[n] -> { A[i] : i = n and 0 <= n <= 4 }")
        .unwrap();
    let context: Set = ctx.parse("[n] -> { [] : 2 <= n <= 3 }").unwrap();
    let restricted = values.clone().intersect_params(context.clone());
    let expected_restricted: Set = ctx
        .parse("[n] -> { A[i] : i = n and 2 <= n <= 3 }")
        .unwrap();
    assert!(restricted.is_equal(&expected_restricted));
    assert!(
        values
            .gist_params(context.clone())
            .intersect_params(context)
            .is_equal(&expected_restricted)
    );
}

#[test]
fn basic_set_operations_preserve_basic_and_tuple_ownership() {
    let ctx = Context::new();
    let set: BasicSet = ctx.parse("{ A[i] : i = 1 }").unwrap();
    let map: BasicMap = ctx.parse("{ A[i] -> B[j] : j = i + 1 }").unwrap();
    let expected: BasicSet = ctx.parse("{ B[j] : j = 2 }").unwrap();
    assert!(set.clone().apply(map).is_equal(&expected));
    assert_eq!(set.dim_max_val(0), ctx.parse::<Val>("1").unwrap());
    assert!(!set.is_wrapping());
    assert!(set.sample_point().is_some());

    let wrapped: BasicSet = ctx.parse("{ [A[i] -> B[j]] : i = 1 and j = 2 }").unwrap();
    assert!(wrapped.is_wrapping());
    assert_eq!(
        wrapped
            .clone()
            .flatten()
            .space()
            .tuple_name(SpaceTuple::Set),
        None
    );
    assert!(BasicSet::from_point(wrapped.sample_point().unwrap()).is_equal(&wrapped));
}

#[test]
fn union_set_constructors_transforms_predicates_and_callbacks_are_native() {
    let ctx = Context::new();
    let union: UnionSet = ctx.parse("{ A[i] : i = 0; B[i] : i = 1 }").unwrap();
    assert!(!union.isa_set());
    assert_eq!(union.sets().len(), 2);
    assert!(union.clone().as_set().is_none());

    let map: UnionMap = ctx
        .parse("{ A[i] -> C[j] : j = i + 2; B[i] -> D[j] : j = i + 3 }")
        .unwrap();
    let expected: UnionSet = ctx.parse("{ C[j] : j = 2; D[j] : j = 4 }").unwrap();
    assert!(union.clone().apply(map).is_equal(&expected));
    assert!(union.is_disjoint(&expected));
    assert!(union.is_strict_subset(&union.clone().universe()));

    let mut points = Vec::new();
    ctx.with_max_operations(100, |scope| {
        union
            .try_for_each_point(scope, |point| {
                points.push(point.coordinate(0).to_string());
                Ok::<_, ()>(())
            })
            .unwrap();
    })
    .unwrap();
    points.sort();
    assert_eq!(points, ["0", "1"]);

    let singleton: Set = ctx.parse("{ A[i] : i = 0 }").unwrap();
    assert!(UnionSet::from_set(singleton).isa_set());
    assert!(UnionSet::<Dyn>::empty_in(&ctx).is_empty());
}
#[test]
fn affine_views_bounds_and_preimages_preserve_semantics() {
    let ctx = Context::new();
    let singleton: Set = ctx.parse("[n] -> { A[i] : n = 3 and i = n + 1 }").unwrap();
    let point = singleton.sample_point().unwrap();
    assert_eq!(
        singleton.clone().pw_aff_on_domain_val(7).eval(&point),
        ctx.parse::<Val>("7").unwrap()
    );
    assert_eq!(
        singleton
            .clone()
            .param_pw_aff_on_domain_id(&Id::new(&ctx, "n"))
            .eval(&point),
        ctx.parse::<Val>("3").unwrap()
    );

    let indicator = singleton.clone().indicator_function();
    let outside: Set = ctx.parse("[n] -> { A[i] : n = 3 and i = 9 }").unwrap();
    assert_eq!(indicator.eval(&point), Val::one(&ctx));
    assert_eq!(
        indicator.eval(&outside.sample_point().unwrap()),
        Val::zero(&ctx)
    );

    let graph = singleton.clone().as_pw_multi_aff().unwrap();
    let (domain, values) = graph.pieces().next().unwrap();
    let parameter_point = domain.sample_point().unwrap();
    assert_eq!(
        values.at(0).eval(&parameter_point),
        ctx.parse::<Val>("4").unwrap()
    );

    let ranged: Set = ctx
        .parse("[n] -> { A[i] : n = 3 and n <= i <= n + 2 }")
        .unwrap();
    let minimum = ranged.clone().min_multi_pw_aff().unwrap();
    let maximum = ranged.clone().max_multi_pw_aff().unwrap();
    assert_eq!(
        minimum.at(0).eval(&parameter_point),
        ctx.parse::<Val>("3").unwrap()
    );
    assert_eq!(
        maximum.at(0).eval(&parameter_point),
        ctx.parse::<Val>("5").unwrap()
    );
    assert!(ranged.clone().lexmin_pw_multi_aff().is_some());
    assert!(ranged.lexmax_pw_multi_aff().is_some());

    let target: Set = ctx.parse("{ B[j] : j = 4 }").unwrap();
    let affine: MultiAff = ctx.parse("{ A[i] -> B[(i + 1)] }").unwrap();
    let expected: Set = ctx.parse("{ A[i] : i = 3 }").unwrap();
    assert!(
        target
            .clone()
            .preimage_multi_aff(affine)
            .is_equal(&expected)
    );
    let piecewise: PwMultiAff = ctx.parse("{ A[i] -> B[(i + 1)] : i >= 0 }").unwrap();
    assert!(target.preimage_pw_multi_aff(piecewise).is_equal(&expected));

    let union_target: UnionSet = ctx.parse("{ B[j] : j = 4; D[j] : j = 7 }").unwrap();
    let union_transform: UnionPwMultiAff = ctx
        .parse("{ A[i] -> B[(i + 1)]; C[i] -> D[(i + 2)] }")
        .unwrap();
    let union_expected: UnionSet = ctx.parse("{ A[i] : i = 3; C[i] : i = 5 }").unwrap();
    assert!(
        union_target
            .preimage_union_pw_multi_aff(union_transform)
            .is_equal(&union_expected)
    );
}

#[test]
fn bind_and_unbind_reinterpret_dimensions_without_losing_equations() {
    let ctx = Context::new();
    let set: Set = ctx.parse("[n] -> { A[i] : n = 2 and i = 3 }").unwrap();
    let tuple = MultiId::<Dyn>::new(&ctx, vec![Some(Id::new(&ctx, "x"))]);
    let bound = set.clone().bind(tuple.clone());
    assert_eq!(bound.tuple_dim(), 0);
    assert_eq!(bound.dim(SetDim::Param), 2);
    let expected_bound: Set = ctx.parse("[n, x] -> { [] : n = 2 and x = 3 }").unwrap();
    assert!(bound.clone().is_equal(&expected_bound));

    let unbound = bound.unbind_params(tuple);
    let expected_unbound: Set = ctx.parse("[n] -> { [i] : n = 2 and i = 3 }").unwrap();
    assert!(unbound.is_equal(&expected_unbound));

    let domain = MultiId::<Dyn>::new(&ctx, vec![Some(Id::new(&ctx, "n"))]);
    let map = set.unbind_params_insert_domain(domain);
    let expected_map: Map = ctx.parse("{ [i] -> A[j] : i = 2 and j = 3 }").unwrap();
    assert!(map.is_equal(&expected_map));
}

#[test]
fn fixed_box_space_validity_equality_and_parse_roundtrip() {
    let ctx = Context::new();
    let set: Set = ctx
        .parse("[n] -> { Tile[i, j] : n = 3 and -2 <= i <= 1 and 4 <= j <= 8 }")
        .unwrap();
    let box_hull = set.simple_fixed_box_hull().unwrap();
    assert!(box_hull.is_valid());
    assert_eq!(box_hull.space().tuple_name(SpaceTuple::Set), Some("Tile"));
    assert_eq!(box_hull.space().dim_name(SpaceDim::Param, 0), Some("n"));
    assert_eq!(
        box_hull
            .offset
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["-2", "4"]
    );
    assert_eq!(
        box_hull
            .size
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["4", "5"]
    );

    let parsed = FixedBox::<Dyn>::parse(&ctx, "offset: [-2, 4]\nsize: [4, 5]").unwrap();
    let reparsed = FixedBox::<Dyn>::parse(&ctx, &parsed.to_string()).unwrap();
    assert!(parsed.plain_is_equal(&reparsed));
}

#[test]
fn point_zero_and_coordinate_updates_are_consuming_and_dimension_aware() {
    let ctx = Context::new();
    let point = isl::Point::<Dyn>::zero(SetSpace::new(&ctx, 1, 2))
        .set_coordinate(SetDim::Param, 0, 7)
        .set_coordinate(SetDim::Set, 0, -2)
        .add_ui(SetDim::Set, 0, 5)
        .sub_ui(SetDim::Set, 1, 4);

    assert_eq!(point.parameter(0), &ctx.parse::<Val>("7").unwrap());
    assert_eq!(point.coordinate(0), &ctx.parse::<Val>("3").unwrap());
    assert_eq!(point.coordinate(1), &ctx.parse::<Val>("-4").unwrap());
    let rendered: Set = ctx.parse(&point.to_string()).unwrap();
    assert!(rendered.is_equal(&point.to_set()));
}

#[test]
fn set_shape_predicates_dimension_surgery_and_minkowski_sum_are_exact() {
    let ctx = Context::new();
    let box_set: Set = ctx
        .parse("{ [i, j] : -1 <= i <= 1 and 2 <= j <= 4 }")
        .unwrap();
    assert!(box_set.is_bounded());
    assert!(box_set.dim_is_bounded(0));
    assert!(box_set.is_box());

    let diagonal: Set = ctx.parse("{ [i, j] : 0 <= i <= 2 and j = i }").unwrap();
    assert!(diagonal.is_bounded());
    assert!(!diagonal.is_box());

    let singleton: Set = ctx.parse("{ [i] : i = 3 }").unwrap();
    let inserted = singleton.insert_set_dims(0, 1);
    let expected_inserted: Set = ctx.parse("{ [x, i] : i = 3 }").unwrap();
    assert!(inserted.is_equal(&expected_inserted));

    let equated =
        Set::<Dyn>::universe(SetSpace::new(&ctx, 0, 2)).equate(SetDim::Set, 0, SetDim::Set, 1);
    let expected_equated: Set = ctx.parse("{ [i, j] : i = j }").unwrap();
    assert!(equated.is_equal(&expected_equated));

    let left: Set = ctx.parse("{ [i] : i = 2 }").unwrap();
    let right: Set = ctx.parse("{ [i] : i = 5 }").unwrap();
    let expected_sum: Set = ctx.parse("{ [i] : i = 7 }").unwrap();
    assert!(left.sum(right).is_equal(&expected_sum));

    let positive: Set = ctx.parse("{ [i] : 1 <= i <= 2 }").unwrap();
    let expected_negative: Set = ctx.parse("{ [i] : -2 <= i <= -1 }").unwrap();
    assert!(positive.neg().is_equal(&expected_negative));
}

#[test]
fn native_count_handles_overlapping_pieces_congruences_and_unbounded_sets() {
    let ctx = Context::new();
    let overlapping: Set = ctx
        .parse("{ [i] : 0 <= i <= 4; [i] : 2 <= i <= 6 }")
        .unwrap();
    assert_eq!(overlapping.count(), ctx.parse::<Val>("7").unwrap());

    let congruence: Set = ctx.parse("{ [i] : 0 <= i <= 8 and i mod 2 = 1 }").unwrap();
    assert_eq!(congruence.count_val(), ctx.parse::<Val>("4").unwrap());

    let unbounded: Set = ctx.parse("{ [i] : i >= 0 }").unwrap();
    assert!(unbounded.count().is_zero());

    let parametric: Set = ctx.parse("[n] -> { [i] : 0 <= i <= n }").unwrap();
    assert!(parametric.count_val().is_zero());
}

#[test]
fn subtraction_recovers_floor_from_existential_bounds() {
    let ctx = Context::new();
    let universe: Set = ctx.parse("{ [i] }").unwrap();
    let covered: Set = ctx
        .parse("{ [i] : exists (q : 2 * q <= i and i <= 2 * q + 1) }")
        .unwrap();
    assert!(universe.subtract(covered).is_empty());
}
