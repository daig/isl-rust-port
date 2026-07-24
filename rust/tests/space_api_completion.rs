use isl::{AffCoeffDim, Context, Id, LocalSpace, Space, SpaceDim, SpaceTuple};
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn parameter_and_tuple_identity_surgery_is_cow() {
    let ctx = Context::new();
    let base = Space::params(&ctx, 1).set_dim_id(SpaceDim::Param, 0, "n");
    let clone = base.clone();
    let extended = base
        .add_param_id("m")
        .add_param_id("m")
        .add_named_tuple("A", 2)
        .set_dim_id(SpaceDim::Set, 0, "i")
        .set_dim_id(SpaceDim::Set, 1, "j");

    assert!(clone.is_params());
    assert_eq!(clone.dim(SpaceDim::Param), 1);
    assert_eq!(extended.dim(SpaceDim::Param), 2);
    assert_eq!(extended.find_dim_by_name(SpaceDim::Param, "m"), Some(1));
    assert_eq!(extended.tuple_name(SpaceTuple::Set), Some("A"));
    assert_eq!(extended.dim_name(SpaceDim::Set, 1), Some("j"));

    let m = Id::new(&ctx, "m");
    assert_eq!(extended.find_dim_by_id(SpaceDim::Param, &m), Some(1));
    let dropped = extended.clone().drop_all_params();
    assert_eq!(dropped.dim(SpaceDim::Param), 0);
    assert_eq!(extended.dim(SpaceDim::Param), 2);
}

#[test]
fn tuple_addition_map_from_set_and_named_tuple_wrappers() {
    let ctx = Context::new();
    let set = Space::unit(&ctx)
        .add_unnamed_tuple(2)
        .set_range_tuple_id("S");
    assert!(set.is_set());
    assert_eq!(set.tuple_name(SpaceTuple::Set), Some("S"));

    let map = set.clone().add_named_tuple("T", 1);
    assert_eq!(map.tuple_name(SpaceTuple::In), Some("S"));
    assert_eq!(map.tuple_name(SpaceTuple::Out), Some("T"));
    assert_eq!(map.tuple_dim(SpaceTuple::In), 2);
    assert_eq!(map.tuple_dim(SpaceTuple::Out), 1);

    let identity_space = set.map_from_set();
    assert!(identity_space.domain().tuple_is_equal(
        SpaceTuple::Set,
        &identity_space.range(),
        SpaceTuple::Set,
    ));
    assert!(catch_unwind(AssertUnwindSafe(|| map.add_unnamed_tuple(1))).is_err());
}

#[test]
fn wrapping_product_zip_and_factors_preserve_nested_equations() {
    let ctx = Context::new();
    let a = Space::set(&ctx, 0, 1).set_tuple_id(SpaceTuple::Set, "A");
    let b = Space::set(&ctx, 0, 2).set_tuple_id(SpaceTuple::Set, "B");
    let c = Space::set(&ctx, 0, 3).set_tuple_id(SpaceTuple::Set, "C");
    let d = Space::set(&ctx, 0, 4).set_tuple_id(SpaceTuple::Set, "D");

    let ab = Space::from_domain_and_range(a.clone(), b.clone());
    let cd = Space::from_domain_and_range(c.clone(), d.clone());
    let product = ab.product(cd);
    assert!(product.is_product());
    assert_eq!(product.tuple_dim(SpaceTuple::In), 4);
    assert_eq!(product.tuple_dim(SpaceTuple::Out), 6);
    assert_eq!(product.clone().factor_domain().domain(), a);
    assert_eq!(product.clone().factor_domain().range(), b);
    assert_eq!(product.clone().factor_range().domain(), c);
    assert_eq!(product.clone().factor_range().range(), d);

    let zipped = product.zip();
    let (zipped_domain_left, zipped_domain_right) = zipped
        .tuple_pair(SpaceTuple::In)
        .expect("zipped domain is nested");
    assert_eq!(zipped_domain_left, a);
    assert_eq!(zipped_domain_right, b);
    let (zipped_range_left, zipped_range_right) = zipped
        .tuple_pair(SpaceTuple::Out)
        .expect("zipped range is nested");
    assert_eq!(zipped_range_left, c);
    assert_eq!(zipped_range_right, d);
}

#[test]
fn wrap_reverse_flatten_curry_and_uncurry_are_structural_inverses() {
    let ctx = Context::new();
    let a = Space::set(&ctx, 0, 1).set_tuple_id(SpaceTuple::Set, "A");
    let b = Space::set(&ctx, 0, 2).set_tuple_id(SpaceTuple::Set, "B");
    let c = Space::set(&ctx, 0, 3).set_tuple_id(SpaceTuple::Set, "C");
    let relation = Space::from_domain_and_range(a.clone(), b.clone());
    let wrapped = relation.clone().wrap();
    assert!(wrapped.is_wrapping());
    assert_eq!(wrapped.clone().unwrap(), relation);
    assert_eq!(
        wrapped.clone().wrapped_reverse().unwrap(),
        relation.clone().reverse()
    );

    let curriable = Space::from_domain_and_range(wrapped, c);
    assert!(curriable.domain_is_wrapping());
    let curried = curriable.clone().curry();
    assert!(curried.range_is_wrapping());
    assert_eq!(curried.uncurry(), curriable);

    let flattened = curriable.flatten_domain();
    assert!(!flattened.domain_is_wrapping());
    assert_eq!(flattened.dim(SpaceDim::In), 3);
}

#[test]
fn parsing_spaces_preserves_names_nesting_and_dimension_ids() {
    let ctx = Context::new();
    let space: Space = ctx
        .parse("[n] -> { W[A[i] -> B[j, k]] -> C[x] }")
        .expect("valid nested space");
    assert_eq!(space.dim_name(SpaceDim::Param, 0), Some("n"));
    assert!(space.domain_is_wrapping());
    assert_eq!(space.tuple_name(SpaceTuple::In), Some("W"));
    assert_eq!(space.dim(SpaceDim::In), 3);
    assert_eq!(space.dim_name(SpaceDim::In, 0), Some("i"));
    assert_eq!(space.dim_name(SpaceDim::In, 2), Some("k"));
    assert_eq!(space.tuple_name(SpaceTuple::Out), Some("C"));
    let params: Space = ctx.parse("[m] -> { : }").expect("valid parameter space");
    assert!(params.is_params());
    assert_eq!(params.dim_name(SpaceDim::Param, 0), Some("m"));
    let zero_set: Space = ctx.parse("{ [] }").expect("valid zero-dimensional set");
    assert!(zero_set.is_set());
    assert_eq!(space.dim_name(SpaceDim::Out, 0), Some("x"));
    assert!(ctx.parse::<Space>("{ A[i] : i >= 0 }").is_err());
}

#[test]
fn local_space_delegates_checked_space_and_dimension_operations() {
    let ctx = Context::new();
    let map = Space::map(&ctx, 1, 2, 1)
        .set_dim_id(SpaceDim::Param, 0, "n")
        .set_dim_id(SpaceDim::In, 0, "i")
        .set_dim_id(SpaceDim::Out, 0, "o");
    let local = LocalSpace::new(map.clone());
    let clone = local.clone();
    let domain = local
        .set_tuple_id(SpaceTuple::In, "D")
        .insert_dims(AffCoeffDim::In, 1, 1)
        .drop_dims(AffCoeffDim::In, 0..1)
        .domain();

    assert_eq!(clone.space(), &map);
    assert!(domain.is_set());
    assert_eq!(domain.dim(AffCoeffDim::Param), 1);
    assert_eq!(domain.dim(AffCoeffDim::In), 2);
    assert_eq!(domain.dim_name(SpaceDim::Set, 0), None);
    assert_eq!(clone.find_dim_by_name(SpaceDim::Out, "o"), Some(0));

    let params = LocalSpace::new(Space::params(&ctx, 2)).set_from_params();
    assert!(params.is_set());
    assert_eq!(params.dim(AffCoeffDim::In), 0);
    let from_domain = params.from_domain();
    assert!(from_domain.is_map());
    assert_eq!(from_domain.space_dim(SpaceDim::Out), 0);

    let with_divs = LocalSpace::new(Space::set(&ctx, 0, 1))
        .add_dims(AffCoeffDim::Div, 2)
        .insert_dims(AffCoeffDim::Div, 1, 1)
        .drop_dims(AffCoeffDim::Div, 0..2);
    assert_eq!(with_divs.n_div(), 1);
}

#[test]
fn affine_and_universe_constructors_validate_and_use_space_semantics() {
    let ctx = Context::new();
    let domain = Space::set(&ctx, 1, 2)
        .set_dim_id(SpaceDim::Param, 0, "n")
        .set_tuple_id(SpaceTuple::Set, "A");
    let range = Space::set(&ctx, 1, 1)
        .set_dim_id(SpaceDim::Param, 0, "n")
        .set_tuple_id(SpaceTuple::Set, "B");
    let map = Space::from_domain_and_range(domain.clone(), range);

    let identity = domain.identity_multi_aff_on_domain();
    assert_eq!(identity.len(), 2);
    assert_eq!(identity.at(0).to_string(), "[n] -> { A[i0, i1] -> [i0] }");
    assert_eq!(domain.identity_multi_pw_aff_on_domain().len(), 2);
    assert_eq!(
        domain
            .identity_pw_multi_aff_on_domain()
            .pieces()
            .next()
            .expect("identity has one universe piece")
            .1
            .len(),
        2
    );

    assert_eq!(map.domain_map_multi_aff().len(), 2);
    assert_eq!(map.range_map_multi_aff().len(), 1);
    assert_eq!(map.domain_map_pw_multi_aff().pieces().count(), 1);
    assert_eq!(map.range_map_pw_multi_aff().pieces().count(), 1);
    assert_eq!(map.zero_multi_aff().len(), 1);
    assert_eq!(map.zero_multi_pw_aff().len(), 1);

    let parameter = domain
        .clone()
        .param_aff_on_domain_id(domain.dim_id(SpaceDim::Param, 0).unwrap());
    assert_eq!(parameter.to_string(), "[n] -> { A[i0, i1] -> [n] }");
    assert_eq!(
        domain.clone().zero_aff_on_domain().to_string(),
        "[n] -> { A[i0, i1] -> [0] }"
    );

    let values = Space::set(&ctx, 0, 2).multi_val([4, -3]);
    assert_eq!(values.len(), 2);
    let constants = Space::set(&ctx, 0, 1).multi_aff_on_domain_multi_val(values);
    assert_eq!(constants.len(), 2);
    assert_eq!(Space::set(&ctx, 0, 3).zero_multi_val().len(), 3);
    let ids = vec![Some(Id::new(&ctx, "x")), None];
    assert_eq!(Space::set(&ctx, 0, 2).multi_id(ids).len(), 2);
    assert_eq!(Space::set(&ctx, 0, 0).zero_multi_union_pw_aff().len(), 0);
    assert_eq!(
        Space::set(&ctx, 0, 0).multi_union_pw_aff(Vec::new()).len(),
        0
    );
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            Space::set(&ctx, 0, 1).zero_multi_union_pw_aff()
        }))
        .is_err()
    );

    assert_eq!(
        Space::set(&ctx, 0, 2).universe_set().dim(isl::SetDim::Set),
        2
    );
    assert_eq!(
        Space::map(&ctx, 0, 1, 2)
            .universe_map()
            .dim(isl::MapDim::Out),
        2
    );
}

#[test]
fn join_partial_products_individual_factors_and_range_curry() {
    let ctx = Context::new();
    let named = |name: &str, arity| Space::set(&ctx, 0, arity).set_tuple_id(SpaceTuple::Set, name);
    let a = named("A", 1);
    let b = named("B", 2);
    let c = named("C", 3);
    let d = named("D", 4);

    let ab = Space::from_domain_and_range(a.clone(), b.clone());
    let bc = Space::from_domain_and_range(b.clone(), c.clone());
    assert_eq!(
        ab.clone().join(bc),
        Space::from_domain_and_range(a.clone(), c.clone())
    );

    let ac = Space::from_domain_and_range(a.clone(), c.clone());
    let bc = Space::from_domain_and_range(b.clone(), c.clone());
    let domain_product = ac.domain_product(bc);
    assert_eq!(domain_product.clone().domain_factor_domain().domain(), a);
    assert_eq!(domain_product.clone().domain_factor_range().domain(), b);
    assert_eq!(domain_product.range(), c);

    let ab = Space::from_domain_and_range(a.clone(), b.clone());
    let ac = Space::from_domain_and_range(a.clone(), c.clone());
    let range_product = ab.range_product(ac);
    assert_eq!(range_product.clone().range_factor_domain().range(), b);
    assert_eq!(range_product.clone().range_factor_range().range(), c);

    let nested_bc = Space::from_domain_and_range(b.clone(), c.clone()).wrap();
    let nested_range = Space::from_domain_and_range(nested_bc, d.clone()).wrap();
    let nested_again = Space::from_domain_and_range(a, nested_range);
    assert!(nested_again.can_range_curry());
    let range_curried = nested_again.range_curry();
    let (_, outer_range) = range_curried
        .tuple_pair(SpaceTuple::Out)
        .expect("range remains nested");
    let (inner_domain, inner_range) = outer_range
        .tuple_pair(SpaceTuple::Set)
        .expect("inner range is nested");
    assert_eq!(inner_domain, c);
    assert_eq!(inner_range, d);
}

#[test]
fn dimension_boundaries_are_checked_and_empty_ranges_are_noops() {
    let ctx = Context::new();
    let space = Space::set(&ctx, 0, 2).set_tuple_id(SpaceTuple::Set, "S");
    assert_eq!(space.clone().drop_dims(SpaceDim::Set, 1..1), space);
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            space.clone().insert_dims(SpaceDim::Set, 3, 1)
        }))
        .is_err()
    );
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            space.clone().drop_dims(SpaceDim::Set, 1..3)
        }))
        .is_err()
    );
}
