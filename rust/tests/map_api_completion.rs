use isl::{
    BasicMap, Context, Dyn, Id, Map, MapDim, MapSpace, MultiAff, MultiId, MultiPwAff, Pair, Set,
    SpaceDim, UnionMap, UnionPwMultiAff, UnionSet, Val,
};

#[test]
fn map_predicates_complement_and_tuple_metadata() {
    let ctx = Context::new();
    let map: Map = ctx
        .parse("{ A[i] -> B[j] : 0 <= i <= 2 and j = i + 1 }")
        .unwrap();
    assert!(map.is_single_valued());
    assert!(map.is_injective());
    assert!(map.is_bijective());
    assert_eq!(map.n_basic_maps(), 1);
    assert_eq!(map.domain_tuple_dim(), 1);
    assert_eq!(map.range_tuple_dim(), 1);
    assert_eq!(map.domain_tuple_id().unwrap().name(), "A");
    assert_eq!(map.range_tuple_id().unwrap().name(), "B");

    let renamed = map
        .clone()
        .set_domain_tuple_id(Id::new(&ctx, "X"))
        .set_range_tuple_id(Id::new(&ctx, "Y"));
    assert_eq!(renamed.domain_tuple_id().unwrap().name(), "X");
    assert_eq!(renamed.range_tuple_id().unwrap().name(), "Y");
    assert!(!renamed.reset_domain_tuple_id().has_domain_tuple_id());

    let universe: Map = ctx.parse("{ A[i] -> B[j] }").unwrap();
    assert!(
        map.clone()
            .union(map.clone().complement())
            .is_equal(&universe)
    );
    let larger: Map = ctx
        .parse("{ A[i] -> B[j] : 0 <= i <= 3 and j = i + 1 }")
        .unwrap();
    assert!(map.is_strict_subset(&larger));

    let multivalued: Map = ctx.parse("{ A[0] -> B[0]; A[0] -> B[1] }").unwrap();
    assert!(!multivalued.is_single_valued());
    let noninjective: Map = ctx.parse("{ A[0] -> B[0]; A[1] -> B[0] }").unwrap();
    assert!(!noninjective.is_injective());
}

#[test]
fn map_parameter_projection_flatten_and_binding() {
    let ctx = Context::new();
    let parameterized: Map = ctx
        .parse("[n, unused] -> { A[i] -> B[j] : 0 <= i < n and j = i + 1 }")
        .unwrap();
    let used_only = parameterized.clone().drop_unused_params();
    assert_eq!(used_only.dim(MapDim::Param), 1);
    assert_eq!(used_only.space().dim_name(SpaceDim::Param, 0), Some("n"));
    let projected = used_only.project_out_param_id(&Id::new(&ctx, "n"));
    let expected: Map = ctx
        .parse("{ A[i] -> B[j] : i >= 0 and j = i + 1 }")
        .unwrap();
    assert!(projected.is_equal(&expected));

    let parameter_domain: Set = parameterized.params();
    let expected_parameters: Set = ctx.parse("[n, unused] -> { [] : n >= 1 }").unwrap();
    assert!(parameter_domain.is_equal(&expected_parameters));
    assert_eq!(
        parameterized
            .clone()
            .project_out_all_params()
            .dim(MapDim::Param),
        0
    );

    let nested: Map = ctx
        .parse("{ [A[i] -> B[j]] -> [C[k] -> D[l]] : j = i + 1 and k = i and l = j }")
        .unwrap();
    let flattened = nested.flatten();
    assert_eq!(flattened.domain_tuple_dim(), 2);
    assert_eq!(flattened.range_tuple_dim(), 2);
    assert!(!flattened.has_domain_tuple_id());

    let relation: Map = ctx.parse("{ A[i] -> B[j] : j = i + 2 }").unwrap();
    let domain_ids: MultiId<Dyn> = MultiId::new(&ctx, vec![Some(Id::new(&ctx, "x"))]);
    let bound_domain = relation.clone().bind_domain(&domain_ids);
    let expected_bound_domain: Set = ctx.parse("[x] -> { B[j] : j = x + 2 }").unwrap();
    assert!(bound_domain.is_equal(&expected_bound_domain));
    let range_ids: MultiId<Dyn> = MultiId::new(&ctx, vec![Some(Id::new(&ctx, "y"))]);
    let bound_range = relation.bind_range(&range_ids);
    let expected_bound_range: Set = ctx.parse("[y] -> { A[i] : y = i + 2 }").unwrap();
    assert!(bound_range.is_equal(&expected_bound_range));
}

#[test]
fn map_hulls_samples_and_basic_map_wrappers() {
    let ctx = Context::new();
    let map: Map = ctx
        .parse("{ A[i] -> B[j] : 0 <= i <= 2 and 3 <= j <= 7 }")
        .unwrap();
    let sample = map.sample().expect("bounded nonempty map has a sample");
    assert!(!sample.is_empty());
    assert!(sample.to_map().is_subset(&map));
    let fixed_box = map.range_simple_fixed_box_hull().unwrap();
    assert!(fixed_box.is_valid());
    assert_eq!(fixed_box.offset[0].numerator().as_deref(), Some("3"));
    assert_eq!(fixed_box.size[0].numerator().as_deref(), Some("5"));

    let basic: BasicMap = ctx
        .parse("{ A[i] -> B[j] : j = i + 1 and j = i + 1 and 0 <= i <= 2 }")
        .unwrap();
    let detected = basic.clone().detect_equalities();
    assert!(detected.is_equal(&basic));
    let affine_point: Map = ctx.parse("{ A[10] -> B[11] }").unwrap();
    assert!(affine_point.is_subset(&basic.clone().affine_hull().to_map()));
    let delta = basic.clone().deltas().to_set();
    let expected_delta = ctx.parse("{ [1] }").unwrap();
    assert!(delta.is_equal(&expected_delta));
    assert!(basic.sample().unwrap().to_map().is_subset(&basic.to_map()));
}

#[test]
fn union_map_collection_and_projection_operations() {
    let ctx = Context::new();
    let maps: UnionMap = ctx
        .parse("[n, unused] -> { A[i] -> B[i] : 0 <= i < n; C[i] -> D[i + 1] : 0 <= i < n }")
        .unwrap();
    assert_eq!(maps.n_map(), 2);
    assert!(!maps.isa_map());
    assert!(maps.clone().as_map().is_none());
    assert!(maps.is_single_valued());
    assert!(maps.is_injective());
    assert!(maps.is_bijective());
    assert!(!maps.plain_is_empty());
    assert_eq!(maps.get_space().dim(SpaceDim::Param), 2);

    let left_domain: UnionSet = ctx.parse("[n] -> { A[i] : 0 <= i < n }").unwrap();
    let without_a = maps.clone().subtract_domain(left_domain);
    let expected_without_a: UnionMap = ctx
        .parse("[n, unused] -> { C[i] -> D[i + 1] : 0 <= i < n }")
        .unwrap();
    assert!(without_a.is_equal(&expected_without_a));

    let projected = maps
        .clone()
        .project_out_param_ids(&[Id::new(&ctx, "unused")])
        .project_out_param_id(&Id::new(&ctx, "n"));
    assert_eq!(projected.get_space().dim(SpaceDim::Param), 0);
    assert!(maps.is_subset(&maps.clone().universe()));
    assert!(maps.clone().detect_equalities().is_equal(&maps));
    assert!(maps.clone().compute_divs().coalesce().is_equal(&maps));
}

#[test]
fn union_map_extract_and_callbacks() {
    let ctx = Context::new();
    let first: Map = ctx.parse("{ [i] -> [j] : j = i + 1 }").unwrap();
    let second: Map = ctx.parse("{ A[i] -> B[j] : j = i + 2 }").unwrap();
    let union = first.clone().into_union().union(second.into_union());
    let requested = MapSpace::new(&ctx, 0, 1, 1);
    let extracted = union.extract_map(&requested);
    assert!(extracted.is_equal(&first));
    let mut visited = 0;
    union
        .try_for_each_map(|map| {
            assert!(!map.is_empty());
            visited += 1;
            Ok::<_, ()>(())
        })
        .unwrap();
    assert_eq!(visited, 2);
}

#[test]
fn nested_map_factor_curry_reverse_and_zip() {
    let ctx = Context::new();
    let domain_product: Map<Pair<Dyn, Dyn>, Dyn> = ctx
        .parse("{ [A[i] -> B[j]] -> C[k] : j = i + 1 and k = i + j }")
        .unwrap();
    let expected_left: Map<Dyn, Dyn> = ctx.parse("{ A[i] -> C[k] : k = 2 * i + 1 }").unwrap();
    assert!(
        domain_product
            .clone()
            .domain_factor_domain()
            .is_equal(&expected_left)
    );
    let expected_right: Map<Dyn, Dyn> = ctx.parse("{ B[j] -> C[k] : k = 2 * j - 1 }").unwrap();
    assert!(
        domain_product
            .clone()
            .domain_factor_range()
            .is_equal(&expected_right)
    );
    let reversed_expected: Map<Pair<Dyn, Dyn>, Dyn> = ctx
        .parse("{ [B[j] -> A[i]] -> C[k] : j = i + 1 and k = i + j }")
        .unwrap();
    assert!(
        domain_product
            .clone()
            .domain_reverse()
            .is_equal(&reversed_expected)
    );
    let curried_expected: Map<Dyn, Pair<Dyn, Dyn>> = ctx
        .parse("{ A[i] -> [B[j] -> C[k]] : j = i + 1 and k = i + j }")
        .unwrap();
    assert!(domain_product.clone().curry().is_equal(&curried_expected));
    assert!(
        domain_product
            .clone()
            .curry()
            .uncurry()
            .is_equal(&domain_product)
    );

    let product: Map<Pair<Dyn, Dyn>, Pair<Dyn, Dyn>> = ctx
        .parse("{ [A[a] -> B[b]] -> [C[c] -> D[d]] : b = a + 1 and c = 2 * a and d = b + c }")
        .unwrap();
    let factor_domain_expected: Map<Dyn, Dyn> = ctx.parse("{ A[a] -> C[c] : c = 2 * a }").unwrap();
    assert!(
        product
            .clone()
            .factor_domain()
            .is_equal(&factor_domain_expected)
    );
    let factor_range = product.clone().factor_range();
    let factor_range_point: Map<Dyn, Dyn> = ctx.parse("{ B[2] -> D[4] }").unwrap();
    let factor_range_nonpoint: Map<Dyn, Dyn> = ctx.parse("{ B[2] -> D[5] }").unwrap();
    assert!(
        !factor_range
            .clone()
            .intersect(factor_range_point)
            .is_empty()
    );
    assert!(factor_range.intersect(factor_range_nonpoint).is_empty());
    let zipped_expected: Map<Pair<Dyn, Dyn>, Pair<Dyn, Dyn>> = ctx
        .parse("{ [A[a] -> C[c]] -> [B[b] -> D[d]] : b = a + 1 and c = 2 * a and d = b + c }")
        .unwrap();
    assert!(product.clone().zip().is_equal(&zipped_expected));
    assert!(
        product
            .clone()
            .range_reverse()
            .range_reverse()
            .is_equal(&product)
    );
}

#[test]
fn map_multi_affine_comparisons_bounds_and_preimages() {
    let ctx = Context::new();
    let relation: Map = ctx
        .parse("{ A[i] -> B[j] : 0 <= i <= 3 and 0 <= j <= 10 }")
        .unwrap();
    let value: MultiPwAff = ctx.parse("{ A[i] -> B[2 * i + 1] }").unwrap();

    let equal = relation.clone().eq_at_multi_pw_aff(value.clone());
    let expected_equal: Map = ctx
        .parse("{ A[i] -> B[j] : 0 <= i <= 3 and j = 2 * i + 1 }")
        .unwrap();
    assert!(equal.is_equal(&expected_equal));

    let below = relation.clone().lex_lt_at_multi_pw_aff(value.clone());
    let expected_below: Set = ctx.parse("{ A[i] : 0 <= i <= 3 }").unwrap();
    assert!(below.is_equal(&expected_below));
    let bounded = relation
        .clone()
        .lower_bound_multi_pw_aff(value.clone())
        .upper_bound_multi_pw_aff(value.clone());
    assert!(bounded.is_equal(&expected_equal));

    let function: Map = ctx.parse("{ A[i] -> B[2 * i + 1] }").unwrap();
    assert!(function.clone().as_pw_multi_aff().is_some());
    assert!(function.clone().lexmin_pw_multi_aff().is_some());
    assert!(function.clone().max_multi_pw_aff().is_some());

    let transform: MultiAff = ctx.parse("{ X[x] -> A[x + 1] }").unwrap();
    let preimage = function.preimage_domain_multi_aff(transform);
    let expected_preimage: Map = ctx.parse("{ X[x] -> B[2 * x + 3] }").unwrap();
    assert!(preimage.is_equal(&expected_preimage));
}

#[test]
fn union_map_constructors_conversions_and_power() {
    let ctx = Context::new();
    let domain: UnionSet = ctx.parse("{ A[i] : 0 <= i <= 1; C[0] }").unwrap();
    let range: UnionSet = ctx.parse("{ B[j] : 2 <= j <= 3 }").unwrap();
    let product = UnionMap::from_domain_and_range(domain.clone(), range.clone());
    assert!(product.domain().is_equal(&domain));
    assert!(product.range().is_equal(&range));

    let from_domain = UnionMap::from_domain(domain.clone());
    assert!(from_domain.domain().is_equal(&domain));
    let from_range = UnionMap::from_range(range.clone());
    assert!(from_range.range().is_equal(&range));

    let map: Map = ctx.parse("{ A[i] -> B[2 * i] : 0 <= i <= 2 }").unwrap();
    let union = UnionMap::from_map(map.clone());
    assert_eq!(union.get_map_list().len(), 1);
    assert!(union.clone().as_union_pw_multi_aff().is_some());
    assert!(union.clone().as_multi_union_pw_aff().is_some());
    assert!(
        union
            .clone()
            .polyhedral_hull()
            .is_subset(&union.clone().affine_hull())
    );

    let union_pw = UnionPwMultiAff::from_pw_multi_aff(map.as_pw_multi_aff().unwrap());
    let roundtrip = UnionMap::from_union_pw_multi_aff(union_pw);
    assert!(roundtrip.is_equal(&union));

    let step: UnionMap = ctx.parse("{ A[i] -> A[i + 1] }").unwrap();
    let squared = step
        .clone()
        .fixed_power_val(&ctx.parse::<Val>("2").unwrap());
    let expected_squared: UnionMap = ctx.parse("{ A[i] -> A[i + 2] }").unwrap();
    assert!(squared.is_equal(&expected_squared));
}

#[test]
fn translation_union_closure_is_the_exact_integer_semigroup() {
    let ctx = Context::new();
    let relation: Map = ctx
        .parse("{ [i] -> [j] : j = i + 2; [i] -> [j] : j = i + 4 }")
        .unwrap();
    let (closure, exact) = relation.transitive_closure();
    let expected: Map = ctx
        .parse("{ [i] -> [j] : j >= i + 2 and (j - i) mod 2 = 0 }")
        .unwrap();
    assert!(exact);
    assert!(closure.is_equal(&expected));

    let relation: Map = ctx
        .parse("{ [i] -> [j] : j = i + 6; [i] -> [j] : j = i + 10 }")
        .unwrap();
    let (closure, exact) = relation.transitive_closure();
    let expected: Map = ctx
        .parse(
            "{ [i] -> [j] : j = i + 6 or j = i + 10 or j = i + 12 or \
             (j >= i + 16 and (j - i) mod 2 = 0) }",
        )
        .unwrap();
    assert!(exact);
    assert!(closure.is_equal(&expected));

    let relation: Map = ctx
        .parse(
            "{ [i, j] -> [x, y] : x = i + 1 and y = j; \
             [i, j] -> [x, y] : x = i and y = j + 1 }",
        )
        .unwrap();
    let (closure, exact) = relation.transitive_closure();
    assert!(exact);
    let expected: Map = ctx
        .parse("{ [i, j] -> [x, y] : x >= i and y >= j and x + y >= i + j + 1 }")
        .unwrap();
    assert!(closure.is_equal(&expected));
}
