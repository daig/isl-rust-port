use isl::{
    Aff, BasicMap, Context, Dyn, LocalSpace, Map, MapSpace, MultiAff, MultiId, MultiPwAff,
    MultiUnionPwAff, MultiVal, Point, PwAff, PwMultiAff, Set, SetDim, SetSpace, Space, SpaceDim,
    SpaceTuple, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet,
};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn set_space<'id>(ctx: &Context<'id>, parameters: usize, dimensions: usize) -> SetSpace<'id, Dyn> {
    SetSpace::try_from_space(ctx.set_space(parameters, dimensions)).expect("set space")
}

fn map_space<'id>(
    ctx: &Context<'id>,
    parameters: usize,
    input: usize,
    output: usize,
) -> MapSpace<'id, Dyn, Dyn> {
    MapSpace::try_from_space(ctx.map_space(parameters, input, output)).expect("map space")
}

#[test]
fn multi_families_enforce_arity_and_keep_zero_result_spaces() {
    Context::with(|ctx| {
        let ids = MultiId::new(set_space(&ctx, 0, 2), vec![ctx.id("i"), ctx.id("j")]);
        assert_eq!(ids.len(), 2);
        assert_eq!(ids.at(1).name(), Some("j"));
        assert_eq!(ids.iter().count(), 2);

        let values = MultiVal::new(
            set_space(&ctx, 0, 2),
            vec![ctx.val(3), ctx.val_fraction(5, 2)],
        );
        assert_eq!(values.at(0).to_i64(), Some(3));
        assert_eq!(values.iter().count(), 2);

        let zero_map = map_space(&ctx, 0, 1, 0);
        let zero_multi = MultiAff::<Dyn, Dyn>::new(zero_map.clone(), Vec::new());
        assert!(zero_multi.is_empty());
        assert_eq!(zero_multi.space(), zero_map.as_space());

        let domain = Set::universe(set_space(&ctx, 0, 1));
        let piecewise = PwMultiAff::from_multi_aff(zero_multi);
        assert_eq!(piecewise.len(), 1);
        assert!(piecewise.explicit_domain().is_some());

        let tuple_of_piecewise = MultiPwAff::new(zero_map, Vec::new(), Some(domain));
        assert!(tuple_of_piecewise.is_empty());
        assert!(tuple_of_piecewise.explicit_domain().is_some());

        let wrong_arity = catch_unwind(AssertUnwindSafe(|| {
            let _ = MultiVal::new(set_space(&ctx, 0, 2), vec![ctx.val(1)]);
        }));
        assert!(wrong_arity.is_err());
    });
}

#[test]
fn affine_piecewise_values_retain_order_domain_and_disjoint_fact() {
    Context::with(|ctx| {
        let local =
            LocalSpace::from_space(ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "S"));
        let affine = Aff::<Dyn>::from_coefficients(local.clone(), 2_i64, ctx.int_vec([1, 3]));
        let piecewise = PwAff::from_aff(affine.clone());
        assert_eq!(piecewise.len(), 1);
        assert!(piecewise.is_disjoint());
        let (domain, value) = piecewise.pieces().next().expect("affine piece");
        assert_eq!(domain.space(), local.space());
        assert!(value.plain_is_equal(&affine));
        assert_eq!(piecewise.pieces().count(), 1);

        let empty = PwAff::<Dyn>::empty(
            SetSpace::try_from_space(local.space().clone()).expect("set space"),
        );
        assert!(empty.is_empty());
        assert!(empty.is_disjoint());
        assert_eq!(empty.domain_space(), local.space());
    });
}

#[test]
fn semantic_unions_align_parameters_merge_tuple_keys_and_omit_empty_members() {
    Context::with(|ctx| {
        let p = ctx.id("p");
        let q = ctx.id("q");
        let tuple = ctx.id("S");

        let parameter_witness = ctx
            .params_space(1)
            .set_dim_id(SpaceDim::Param, 0, p.clone());
        let source_space = ctx
            .set_space(2, 1)
            .set_dim_id(SpaceDim::Param, 0, q.clone())
            .set_dim_id(SpaceDim::Param, 1, p.clone())
            .set_tuple_id(SpaceTuple::Set, tuple.clone())
            .set_dim_name(SpaceDim::Set, 0, "first-name");
        let aligned_space = ctx
            .set_space(2, 1)
            .set_dim_id(SpaceDim::Param, 0, p.clone())
            .set_dim_id(SpaceDim::Param, 1, q.clone())
            .set_tuple_id(SpaceTuple::Set, tuple)
            .set_dim_name(SpaceDim::Set, 0, "other-name");

        let first =
            Set::universe(SetSpace::<Dyn>::try_from_space(source_space).expect("set space"));
        let second = Set::universe(
            SetSpace::<Dyn>::try_from_space(aligned_space.clone()).expect("set space"),
        );
        let union = UnionSet::empty(parameter_witness)
            .add_set(first)
            .add_set(second);
        assert_eq!(union.len(), 1);
        assert_eq!(
            union
                .entries()
                .next()
                .expect("merged set entry")
                .n_basic_set(),
            2
        );
        assert_eq!(union.parameter_space().n_param(), 2);
        assert_eq!(union.parameter_space().dim_id(SpaceDim::Param, 0), Some(&p));
        assert_eq!(union.parameter_space().dim_id(SpaceDim::Param, 1), Some(&q));

        let unchanged = union.clone().add_set(Set::empty(
            SetSpace::<Dyn>::try_from_space(aligned_space).expect("set space"),
        ));
        assert!(union.plain_is_equal(&unchanged));

        let map = Map::from_basic_map(BasicMap::universe(map_space(&ctx, 0, 1, 1)));
        let union_map = UnionMap::empty(ctx.params_space(0)).add_map(map);
        assert_eq!(union_map.len(), 1);
        assert_eq!(
            union_map.entries().next().expect("map entry").n_basic_map(),
            1
        );
    });
}

#[test]
fn union_expression_families_keep_their_distinct_keying_and_witnesses() {
    Context::with(|ctx| {
        let parameters = ctx.params_space(0);
        let local =
            LocalSpace::from_space(ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "A"));
        let pw_aff = PwAff::from_aff(Aff::<Dyn>::zero_on_domain(local));
        let union = UnionPwAff::empty(parameters.clone()).add_pw_aff(pw_aff.clone());
        assert_eq!(union.len(), 1);
        assert_eq!(
            union
                .entries()
                .next()
                .expect("piecewise affine entry")
                .domain_space(),
            pw_aff.domain_space()
        );

        let duplicate = catch_unwind(AssertUnwindSafe(|| {
            let _ = union.clone().add_pw_aff(pw_aff);
        }));
        assert!(duplicate.is_err());

        let make_pw_multi = |domain: &str, range: &str| {
            let space = MapSpace::<Dyn, Dyn>::try_from_space(
                ctx.map_space(0, 1, 1)
                    .set_tuple_name(SpaceTuple::In, domain)
                    .set_tuple_name(SpaceTuple::Out, range),
            )
            .expect("map space");
            let affine = Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(
                ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, domain),
            ));
            PwMultiAff::from_multi_aff(MultiAff::new(space, vec![affine]))
        };
        let first = make_pw_multi("A", "X");
        let original = UnionPwMultiAff::empty(parameters.clone()).add_pw_multi_aff(first.clone());
        let same_domain = original.clone().add_pw_multi_aff(make_pw_multi("A", "Y"));
        assert_eq!(original.len(), 1);
        assert_eq!(same_domain.len(), 2);
        assert_eq!(same_domain.entries().len(), 2);
        let duplicate = catch_unwind(AssertUnwindSafe(|| {
            let _ = same_domain.clone().add_pw_multi_aff(first);
        }));
        assert!(duplicate.is_err());
        let different_domain = same_domain.add_pw_multi_aff(make_pw_multi("B", "Z"));
        assert_eq!(different_domain.len(), 3);

        let result_space = set_space(&ctx, 0, 0);
        let explicit_domain = UnionSet::<Dyn>::empty(parameters);
        let multi_union = MultiUnionPwAff::new(result_space, Vec::new(), Some(explicit_domain));
        assert!(multi_union.is_empty());
        assert!(multi_union.explicit_domain().is_some());
    });
}

#[test]
fn points_preserve_void_and_normalized_rational_coordinates() {
    Context::with(|ctx| {
        let point_space = set_space(&ctx, 1, 2);
        let point = Point::<Dyn>::new(point_space.clone(), 6_i64, ctx.int_vec([3, 6, 9]));
        assert_eq!(
            point.denominator().and_then(|value| value.to_i64()),
            Some(2)
        );
        assert_eq!(point.coordinate(SetDim::Param, 0), ctx.val_fraction(1, 2));
        assert_eq!(point.coordinate(SetDim::Set, 0).to_i64(), Some(1));
        assert_eq!(point.coordinate(SetDim::Set, 1), ctx.val_fraction(3, 2));
        let changed = point
            .clone()
            .set_coordinate(SetDim::Set, 1, ctx.val_fraction(7, 2));
        assert_eq!(point.coordinate(SetDim::Set, 1), ctx.val_fraction(3, 2));
        assert_eq!(changed.coordinate(SetDim::Set, 1), ctx.val_fraction(7, 2));
        let coordinates = point.coordinates();
        assert_eq!(coordinates.len(), 2);
        assert_eq!(coordinates.at(1), ctx.val_fraction(3, 2));

        let changed = point
            .clone()
            .set_coordinate(SetDim::Set, 1, ctx.val_fraction(5, 4));
        assert_eq!(changed.coordinate(SetDim::Set, 1), ctx.val_fraction(5, 4));
        assert_eq!(point.coordinate(SetDim::Set, 1), ctx.val_fraction(3, 2));

        let inserted = changed.insert_params(0, 1);
        assert_eq!(inserted.coordinate(SetDim::Param, 0).to_i64(), Some(0));
        assert_eq!(
            inserted.coordinate(SetDim::Param, 1),
            ctx.val_fraction(1, 2)
        );

        let void = Point::<Dyn>::void(point_space);
        assert!(void.is_void());
        assert!(void.denominator().is_none());
        assert!(void.clone().erase().is_void());
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = void.coordinate(SetDim::Set, 0);
            }))
            .is_err()
        );
    });
}

fn assert_aff_surgery<'id>(affine: &Aff<'id, Dyn>) {
    assert_eq!(
        affine.clone().add_params(1).local_space().space().n_param(),
        3
    );
    assert_eq!(
        affine
            .clone()
            .add_domain_dims(1)
            .local_space()
            .space()
            .dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(affine.clone().add_local_divs(1).local_space().n_div(), 1);
    let inserted = affine.clone().insert_params(1, 1);
    let coefficients = inserted.coefficients().expect("finite affine");
    assert_eq!(
        (0..coefficients.len())
            .map(|position| coefficients.get(position).to_i64())
            .collect::<Vec<_>>(),
        vec![Some(1), Some(2), Some(0), Some(3), Some(4), Some(5)]
    );
    assert_eq!(
        affine
            .clone()
            .insert_domain_dims(1, 1)
            .local_space()
            .space()
            .dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(
        affine
            .clone()
            .insert_local_divs(0, 1)
            .drop_local_divs(..)
            .local_space()
            .n_div(),
        0
    );
    assert_eq!(
        affine
            .clone()
            .drop_params(0..1)
            .local_space()
            .space()
            .n_param(),
        1
    );
    assert_eq!(
        affine
            .clone()
            .drop_domain_dims(1..)
            .local_space()
            .space()
            .dim(SpaceDim::Set),
        Some(1)
    );
    let moved = affine.clone().move_params_to_domain(1, 0..1);
    assert_eq!(moved.local_space().space().n_param(), 1);
    assert_eq!(moved.local_space().space().dim(SpaceDim::Set), Some(3));
    assert_eq!(
        (0..moved.coefficients().expect("finite affine").len())
            .map(|position| moved
                .coefficients()
                .expect("finite affine")
                .get(position)
                .to_i64())
            .collect::<Vec<_>>(),
        [Some(1), Some(3), Some(4), Some(2), Some(5)]
    );
    let moved = affine.clone().move_domain_to_params(1, 0..1);
    assert_eq!(moved.local_space().space().n_param(), 3);
    assert_eq!(moved.local_space().space().dim(SpaceDim::Set), Some(1));
    assert_eq!(
        (0..moved.coefficients().expect("finite affine").len())
            .map(|position| moved
                .coefficients()
                .expect("finite affine")
                .get(position)
                .to_i64())
            .collect::<Vec<_>>(),
        [Some(1), Some(2), Some(4), Some(3), Some(5)]
    );
}

fn assert_multi_aff_surgery<'id>(
    runtime_map: &Space<'id>,
    affine: &Aff<'id, Dyn>,
    other_affine: Aff<'id, Dyn>,
) -> MultiAff<'id, Dyn, Dyn> {
    let expected_second = other_affine.clone();
    let multi = MultiAff::<Dyn, Dyn>::new(
        MapSpace::try_from_space(runtime_map.clone()).expect("map space"),
        vec![affine.clone(), other_affine],
    );
    assert_eq!(multi.clone().add_params(1).space().n_param(), 3);
    assert_eq!(
        multi.clone().add_domain_dims(1).space().dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(multi.clone().insert_params(1, 1).space().n_param(), 3);
    assert_eq!(
        multi
            .clone()
            .insert_domain_dims(1, 1)
            .space()
            .dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(multi.clone().drop_params(0..1).space().n_param(), 1);
    assert_eq!(
        multi
            .clone()
            .drop_domain_dims(0..1)
            .space()
            .dim(SpaceDim::In),
        Some(1)
    );
    let range_dropped = multi.clone().drop_range_dims(0..1);
    assert_eq!(range_dropped.len(), 1);
    assert!(range_dropped.at(0).plain_is_equal(&expected_second));
    let moved = multi.clone().move_params_to_domain(0, 0..1);
    assert_eq!(moved.space().dim(SpaceDim::In), Some(3));
    let moved_affine = moved.at(0);
    let coefficients = moved_affine.coefficients().expect("finite affine");
    assert_eq!(
        (0..coefficients.len())
            .map(|position| coefficients.get(position).to_i64())
            .collect::<Vec<_>>(),
        [Some(1), Some(3), Some(2), Some(4), Some(5)]
    );
    let moved = multi.clone().move_domain_to_params(0, 0..1);
    assert_eq!(moved.space().n_param(), 3);
    let moved_affine = moved.at(0);
    let coefficients = moved_affine.coefficients().expect("finite affine");
    assert_eq!(
        (0..coefficients.len())
            .map(|position| coefficients.get(position).to_i64())
            .collect::<Vec<_>>(),
        [Some(1), Some(4), Some(2), Some(3), Some(5)]
    );
    multi
}

fn assert_pw_aff_surgery<'id>(affine: Aff<'id, Dyn>) -> PwAff<'id, Dyn> {
    let piecewise = PwAff::from_aff(affine);
    assert_eq!(piecewise.clone().add_params(1).domain_space().n_param(), 3);
    assert_eq!(
        piecewise
            .clone()
            .add_domain_dims(1)
            .domain_space()
            .dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(
        piecewise
            .clone()
            .insert_params(1, 1)
            .domain_space()
            .n_param(),
        3
    );
    assert_eq!(
        piecewise
            .clone()
            .insert_domain_dims(1, 1)
            .domain_space()
            .dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(
        piecewise.clone().drop_params(0..1).domain_space().n_param(),
        1
    );
    assert_eq!(
        piecewise
            .clone()
            .drop_domain_dims(0..1)
            .domain_space()
            .dim(SpaceDim::Set),
        Some(1)
    );
    assert_eq!(
        piecewise
            .clone()
            .move_params_to_domain(0, 0..1)
            .domain_space()
            .dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(
        piecewise
            .clone()
            .move_domain_to_params(0, 0..1)
            .domain_space()
            .n_param(),
        3
    );
    piecewise
}

fn assert_pw_multi_aff_surgery<'id>(multi: &MultiAff<'id, Dyn, Dyn>) -> PwMultiAff<'id, Dyn, Dyn> {
    let piecewise_multi = PwMultiAff::from_multi_aff(multi.clone());
    assert_eq!(
        piecewise_multi.clone().drop_params(0..1).space().n_param(),
        1
    );
    assert_eq!(
        piecewise_multi
            .clone()
            .drop_domain_dims(0..1)
            .space()
            .dim(SpaceDim::In),
        Some(1)
    );
    let zero_piecewise_multi = piecewise_multi.clone().drop_range_dims(..);
    assert_eq!(zero_piecewise_multi.space().dim(SpaceDim::Out), Some(0));
    assert!(zero_piecewise_multi.explicit_domain().is_some());
    piecewise_multi
}

fn assert_multi_pw_aff_surgery<'id>(runtime_map: Space<'id>, piecewise: &PwAff<'id, Dyn>) {
    let multi_piecewise = MultiPwAff::<Dyn, Dyn>::new(
        MapSpace::try_from_space(runtime_map).expect("map space"),
        vec![piecewise.clone(), piecewise.clone()],
        None,
    );
    assert_eq!(multi_piecewise.clone().add_params(1).space().n_param(), 3);
    assert_eq!(
        multi_piecewise
            .clone()
            .add_domain_dims(1)
            .space()
            .dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(
        multi_piecewise
            .clone()
            .insert_params(1, 1)
            .space()
            .n_param(),
        3
    );
    assert_eq!(
        multi_piecewise
            .clone()
            .insert_domain_dims(1, 1)
            .space()
            .dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(
        multi_piecewise.clone().drop_params(0..1).space().n_param(),
        1
    );
    assert_eq!(
        multi_piecewise
            .clone()
            .drop_domain_dims(0..1)
            .space()
            .dim(SpaceDim::In),
        Some(1)
    );
    let zero_multi_piecewise = multi_piecewise.clone().drop_range_dims(..);
    assert!(zero_multi_piecewise.is_empty());
    assert!(zero_multi_piecewise.explicit_domain().is_some());
    assert_eq!(
        multi_piecewise
            .clone()
            .move_params_to_domain(0, 0..1)
            .space()
            .dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(
        multi_piecewise
            .move_domain_to_params(0, 0..1)
            .space()
            .n_param(),
        3
    );
}

fn assert_union_aff_surgery<'id>(
    ctx: &Context<'id>,
    piecewise: PwAff<'id, Dyn>,
    piecewise_multi: PwMultiAff<'id, Dyn, Dyn>,
) {
    let parameters = ctx.params_space(2);
    let union_aff = UnionPwAff::empty(parameters.clone()).add_pw_aff(piecewise);
    assert_eq!(
        union_aff
            .clone()
            .drop_params(0..1)
            .parameter_space()
            .n_param(),
        1
    );
    let union_multi = UnionPwMultiAff::empty(parameters.clone()).add_pw_multi_aff(piecewise_multi);
    assert_eq!(
        union_multi
            .clone()
            .drop_params(0..1)
            .parameter_space()
            .n_param(),
        1
    );
    let multi_union = MultiUnionPwAff::new(
        set_space(ctx, 2, 2),
        vec![union_aff.clone(), union_aff],
        None,
    );
    assert_eq!(multi_union.clone().drop_params(0..1).space().n_param(), 1);
    let zero_multi_union = multi_union.drop_range_dims(..);
    assert!(zero_multi_union.is_empty());
    assert!(zero_multi_union.explicit_domain().is_some());
}
#[test]
fn affine_lattice_dimension_surgery_updates_every_containing_family() {
    Context::with(|ctx| {
        let runtime_map = ctx.map_space(2, 2, 2);
        let runtime_domain = ctx.set_space(2, 2);
        let affine = Aff::<Dyn>::from_coefficients(
            LocalSpace::from_space(runtime_domain.clone()),
            1_i64,
            ctx.int_vec([1, 2, 3, 4, 5]),
        );
        let other_affine = Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(runtime_domain));

        assert_aff_surgery(&affine);
        let multi = assert_multi_aff_surgery(&runtime_map, &affine, other_affine);
        let piecewise = assert_pw_aff_surgery(affine);
        let piecewise_multi = assert_pw_multi_aff_surgery(&multi);
        assert_multi_pw_aff_surgery(runtime_map, &piecewise);
        assert_union_aff_surgery(&ctx, piecewise, piecewise_multi);
    });
}
