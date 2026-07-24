use isl::{
    Aff, BasicMap, Constraint, Context, Dyn, Id, IntMat, IntVec, LocalSpace, MapDim, MapSpace,
    Point, SetDim, SetSpace, Space, SpaceDim, SpaceTuple, Val,
};
use proptest::prelude::*;
use proptest::test_runner::{RngAlgorithm, RngSeed};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn property_config(seed: u64) -> ProptestConfig {
    ProptestConfig {
        cases: std::env::var("PROPTEST_CASES")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(128),
        failure_persistence: None,
        rng_algorithm: RngAlgorithm::ChaCha,
        rng_seed: RngSeed::Fixed(seed),
        ..ProptestConfig::default()
    }
}

fn hash<T: Hash>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

fn set_space(ctx: &Context, parameters: usize, dimensions: usize) -> SetSpace<Dyn> {
    SetSpace::try_from_space(Space::set(ctx, parameters, dimensions)).expect("set-shaped space")
}

fn map_space(ctx: &Context, parameters: usize, input: usize, output: usize) -> MapSpace<Dyn, Dyn> {
    MapSpace::try_from_space(Space::map(ctx, parameters, input, output)).expect("map-shaped space")
}

fn dimension_ids(space: &Space, dimension: SpaceDim) -> Vec<Option<Id>> {
    let size = space.dim(dimension).expect("applicable dimension");
    (0..size)
        .map(|position| space.dim_id(dimension, position).cloned())
        .collect()
}

fn named_map(ctx: &Context, parameters: usize, input: usize, output: usize) -> Space {
    let mut space = Space::map(ctx, parameters, input, output);
    for (dimension, size, prefix) in [
        (SpaceDim::Param, parameters, "p"),
        (SpaceDim::In, input, "i"),
        (SpaceDim::Out, output, "o"),
    ] {
        for position in 0..size {
            space = space.set_dim_name(dimension, position, format!("{prefix}{position}"));
        }
    }
    space
}

fn inverse_move(
    moved: Space,
    destination: SpaceDim,
    destination_position: usize,
    source: SpaceDim,
    source_position: usize,
    count: usize,
) -> Space {
    let moved_position = if source == destination && destination_position >= source_position + count
    {
        destination_position - count
    } else {
        destination_position
    };
    let restore_position = if source == destination && destination_position <= source_position {
        source_position + count
    } else {
        source_position
    };
    moved.move_dims(source, restore_position, destination, moved_position, count)
}

fn inverse_basic_map_move(
    moved: BasicMap<Dyn, Dyn>,
    destination: MapDim,
    destination_position: usize,
    source: MapDim,
    source_position: usize,
    count: usize,
) -> BasicMap<Dyn, Dyn> {
    let moved_position = if source == destination && destination_position >= source_position + count
    {
        destination_position - count
    } else {
        destination_position
    };
    let restore_position = if source == destination && destination_position <= source_position {
        source_position + count
    } else {
        source_position
    };
    moved.move_dims(
        (source, restore_position),
        (destination, moved_position),
        count,
    )
}

fn map_dim(dimension: SpaceDim) -> MapDim {
    match dimension {
        SpaceDim::Param => MapDim::Param,
        SpaceDim::In => MapDim::In,
        SpaceDim::Out => MapDim::Out,
        SpaceDim::Set => panic!("set dimensions are not valid on maps"),
    }
}

fn val_i64(value: &Val) -> i64 {
    value.to_i64().expect("generated value fits i64")
}

proptest! {
    #![proptest_config(property_config(0x51a7_10c5_5eed_0001))]

    #[test]
    fn generated_space_surgery_round_trips_every_map_category(
        parameters in 0usize..5,
        input in 0usize..5,
        output in 0usize..5,
        insert_controls in any::<[u8; 6]>(),
        move_controls in any::<[u8; 18]>(),
    ) {
        let ctx = Context::new();
        let base = named_map(&ctx, parameters, input, output);
        let dimensions = [SpaceDim::Param, SpaceDim::In, SpaceDim::Out];

        for (index, dimension) in dimensions.into_iter().enumerate() {
            let size = base.dim(dimension).expect("map dimension");
            let position = usize::from(insert_controls[index * 2]) % (size + 1);
            let count = usize::from(insert_controls[index * 2 + 1]) % 3;
            let round_trip = base
                .clone()
                .insert_dims(dimension, position, count)
                .drop_dims(dimension, position, count);
            prop_assert_eq!(&round_trip, &base);
            prop_assert_eq!(dimension_ids(&round_trip, dimension), dimension_ids(&base, dimension));
        }

        for (source_index, source) in dimensions.into_iter().enumerate() {
            let source_size = base.dim(source).expect("map dimension");
            if source_size == 0 {
                continue;
            }
            for (destination_index, destination) in dimensions.into_iter().enumerate() {
                let control = move_controls[source_index * 6 + destination_index * 2];
                let side = move_controls[source_index * 6 + destination_index * 2 + 1];
                let count = 1 + usize::from(control) % source_size;
                let source_position = usize::from(side) % (source_size - count + 1);
                let destination_size = base.dim(destination).expect("map dimension");
                let destination_position = if source == destination {
                    let before = source_position;
                    let after = source_size - (source_position + count);
                    if side & 1 == 0 {
                        usize::from(control) % (before + 1)
                    } else {
                        source_position + count + usize::from(control) % (after + 1)
                    }
                } else {
                    usize::from(control) % (destination_size + 1)
                };
                let moved = base.clone().move_dims(
                    destination,
                    destination_position,
                    source,
                    source_position,
                    count,
                );
                let round_trip = inverse_move(
                    moved,
                    destination,
                    destination_position,
                    source,
                    source_position,
                    count,
                );
                prop_assert_eq!(&round_trip, &base);
                for dimension in dimensions {
                    prop_assert_eq!(
                        dimension_ids(&round_trip, dimension),
                        dimension_ids(&base, dimension),
                    );
                }
            }
        }

        let parameter_position = usize::from(insert_controls[0]) % (parameters + 1);
        let parameter_count = usize::from(insert_controls[1]) % 3;
        let mut nested = Space::map(&ctx, parameters, 1, 1);
        for position in 0..parameters {
            nested = nested.set_dim_id(
                SpaceDim::Param,
                position,
                base.dim_id(SpaceDim::Param, position).expect("named parameter"),
            );
        }
        let mut wrapped = Space::set(&ctx, parameters, 2);
        for position in 0..parameters {
            wrapped = wrapped.set_dim_id(
                SpaceDim::Param,
                position,
                base.dim_id(SpaceDim::Param, position).expect("named parameter"),
            );
        }
        wrapped = wrapped.set_nested(SpaceTuple::Set, nested);
        let wrapped_round_trip = wrapped
            .clone()
            .insert_dims(SpaceDim::Param, parameter_position, parameter_count)
            .drop_dims(SpaceDim::Param, parameter_position, parameter_count);
        prop_assert_eq!(wrapped_round_trip, wrapped);
    }

    #[test]
    fn generated_relation_rows_and_local_divisions_follow_dimension_surgery(
        parameters in 0usize..4,
        input in 0usize..4,
        output in 0usize..4,
        division_values in any::<[i16; 16]>(),
        row_values in any::<[i16; 17]>(),
        controls in any::<[u8; 18]>(),
    ) {
        let ctx = Context::new();
        let width_without_locals = 1 + parameters + input + output;
        let division = IntVec::from_i64(
            &ctx,
            division_values[..width_without_locals]
                .iter()
                .copied()
                .map(i64::from),
        );
        let local = LocalSpace::from_space(named_map(&ctx, parameters, input, output))
            .add_division(3_i64, division);
        let row_width = width_without_locals + 1;
        let constraint = Constraint::equality(
            local.clone(),
            IntVec::from_i64(
                &ctx,
                row_values[..row_width].iter().copied().map(i64::from),
            ),
        );
        let base = BasicMap::<Dyn, Dyn>::from_constraints(local, vec![constraint]);
        let sizes = [parameters, input, output];
        let dimensions = [SpaceDim::Param, SpaceDim::In, SpaceDim::Out];

        for (index, (dimension, size)) in dimensions.into_iter().zip(sizes).enumerate() {
            let position = usize::from(controls[index * 2]) % (size + 1);
            let count = usize::from(controls[index * 2 + 1]) % 3;
            let round_trip = match dimension {
                SpaceDim::Param => base
                    .clone()
                    .insert_params(position, count)
                    .remove_params(position..position + count),
                SpaceDim::In => base
                    .clone()
                    .insert_domain_dims(position, count)
                    .remove_domain_dims(position..position + count),
                SpaceDim::Out => base
                    .clone()
                    .insert_range_dims(position, count)
                    .remove_range_dims(position..position + count),
                SpaceDim::Set => unreachable!(),
            };
            prop_assert!(base.plain_is_equal(&round_trip));
        }

        for (source_index, source) in dimensions.into_iter().enumerate() {
            let source_size = sizes[source_index];
            if source_size == 0 {
                continue;
            }
            for (destination_index, destination) in dimensions.into_iter().enumerate() {
                let control = controls[source_index * 6 + destination_index * 2];
                let side = controls[source_index * 6 + destination_index * 2 + 1];
                let count = 1 + usize::from(control) % source_size;
                let source_position = usize::from(side) % (source_size - count + 1);
                let destination_size = sizes[destination_index];
                let destination_position = if source == destination {
                    let before = source_position;
                    let after = source_size - (source_position + count);
                    if side & 1 == 0 {
                        usize::from(control) % (before + 1)
                    } else {
                        source_position + count + usize::from(control) % (after + 1)
                    }
                } else {
                    usize::from(control) % (destination_size + 1)
                };
                let source = map_dim(source);
                let destination = map_dim(destination);
                let moved = base.clone().move_dims(
                    (destination, destination_position),
                    (source, source_position),
                    count,
                );
                let round_trip = inverse_basic_map_move(
                    moved,
                    destination,
                    destination_position,
                    source,
                    source_position,
                    count,
                );
                prop_assert!(base.plain_is_equal(&round_trip));
            }
        }
    }
}

proptest! {
    #![proptest_config(property_config(0x51a7_10c5_5eed_0002))]

    #[test]
    fn generated_parameter_permutations_round_trip_point_coordinates(
        parameter_count in 0usize..7,
        set_count in 0usize..5,
        order_keys in any::<[u16; 7]>(),
        numerators in any::<[i16; 11]>(),
        denominator in 1i64..10,
    ) {
        let ctx = Context::new();
        let mut source = Space::set(&ctx, parameter_count, set_count);
        for position in 0..parameter_count {
            source = source.set_dim_name(SpaceDim::Param, position, format!("p{position}"));
        }
        let source_ids = (0..parameter_count)
            .map(|position| {
                source
                    .dim_id(SpaceDim::Param, position)
                    .expect("named parameter")
                    .clone()
            })
            .collect::<Vec<_>>();
        let point = Point::<Dyn>::new(
            SetSpace::try_from_space(source.clone()).expect("set-shaped source"),
            denominator,
            IntVec::from_i64(
                &ctx,
                numerators[..parameter_count + set_count]
                    .iter()
                    .copied()
                    .map(i64::from),
            ),
        );

        let mut permutation = (0..parameter_count).collect::<Vec<_>>();
        permutation.sort_by_key(|&position| (order_keys[position], position));
        let mut model = Space::params(&ctx, parameter_count);
        for (position, &source_position) in permutation.iter().enumerate() {
            model = model.set_dim_id(SpaceDim::Param, position, &source_ids[source_position]);
        }

        let aligned = point.clone().align_params(&model);
        for (position, &source_position) in permutation.iter().enumerate() {
            prop_assert_eq!(
                aligned.coordinate(SetDim::Param, position),
                point.coordinate(SetDim::Param, source_position),
            );
        }
        for position in 0..set_count {
            prop_assert_eq!(
                aligned.coordinate(SetDim::Set, position),
                point.coordinate(SetDim::Set, position),
            );
        }
        let round_trip = aligned.align_params(&source);
        prop_assert!(point.plain_is_equal(&round_trip));
    }

    #[test]
    fn generated_id_space_and_typed_space_equality_obey_hash_laws(
        name_key in any::<u32>(),
        parameters in 0usize..5,
        dimensions in 0usize..5,
    ) {
        let ctx = Context::new();
        let other_ctx = Context::new();
        let name = format!("id_{name_key}");
        let a = Id::new(&ctx, &name);
        let b = Id::new(&ctx, name.clone());
        let c = a.clone();
        prop_assert_eq!(&a, &a);
        prop_assert_eq!(a == b, b == a);
        prop_assert!(a == b && b == c && a == c);
        prop_assert_eq!(hash(&a), hash(&b));
        prop_assert_ne!(a, Id::new(&other_ctx, &name));
        prop_assert_ne!(Id::with_user(&ctx, &name, 1_u8), Id::with_user(&ctx, &name, 1_u8));

        let mut first = Space::set(&ctx, parameters, dimensions);
        for position in 0..parameters {
            first = first.set_dim_name(SpaceDim::Param, position, format!("p{position}"));
        }
        let mut second = Space::set(&ctx, parameters, dimensions);
        let mut third = Space::set(&ctx, parameters, dimensions);
        for position in 0..parameters {
            let id = first
                .dim_id(SpaceDim::Param, position)
                .expect("named parameter")
                .clone();
            second = second.set_dim_id(SpaceDim::Param, position, &id);
            third = third.set_dim_id(SpaceDim::Param, position, id);
        }
        if dimensions != 0 {
            second = second.set_dim_name(SpaceDim::Set, 0, "ordinary-dimension-name");
        }
        prop_assert_eq!(&first, &first);
        prop_assert_eq!(first == second, second == first);
        prop_assert!(first == second && second == third && first == third);
        prop_assert_eq!(hash(&first), hash(&second));

        let typed_first = SetSpace::<Dyn>::try_from_space(first).expect("set space");
        let typed_second = SetSpace::<Dyn>::try_from_space(second).expect("set space");
        prop_assert_eq!(&typed_first, &typed_second);
        prop_assert_eq!(hash(&typed_first), hash(&typed_second));

        let anonymous = Space::map(&ctx, parameters, dimensions, dimensions);
        let anonymous_clone = anonymous.clone();
        let typed_map = MapSpace::<Dyn, Dyn>::try_from_space(anonymous).expect("map space");
        let typed_map_clone = MapSpace::<Dyn, Dyn>::try_from_space(anonymous_clone)
            .expect("map space");
        prop_assert_eq!(&typed_map, &typed_map_clone);
        prop_assert_eq!(hash(&typed_map), hash(&typed_map_clone));
    }
}

proptest! {
    #![proptest_config(property_config(0x51a7_10c5_5eed_0003))]

    #[test]
    fn generated_cow_and_strong_failure_laws_preserve_retained_siblings(
        parameters in 0usize..4,
        dimensions in 0usize..5,
        values in any::<[i16; 9]>(),
        raw_position in any::<u8>(),
    ) {
        let ctx = Context::new();
        let other_ctx = Context::new();
        let width = 1 + parameters + dimensions;
        let local = LocalSpace::from_space(Space::set(&ctx, parameters, dimensions));
        let aff = Aff::<Dyn>::from_coefficients(
            local.clone(),
            1_i64,
            IntVec::from_i64(&ctx, values[..width].iter().copied().map(i64::from)),
        );
        let aff_sibling = aff.clone();
        let position = usize::from(raw_position) % (dimensions + 1);
        let changed = aff.clone().insert_domain_dims(position, 1);
        prop_assert!(aff.plain_is_equal(&aff_sibling));
        prop_assert_eq!(aff.local_space().space().dim(SpaceDim::Set), Some(dimensions));
        prop_assert_eq!(changed.local_space().space().dim(SpaceDim::Set), Some(dimensions + 1));
        let restored = changed.drop_domain_dims(position..=position);
        prop_assert!(aff.plain_is_equal(&restored));

        let vector = IntVec::from_i64(&ctx, values.iter().copied().map(i64::from));
        let vector_sibling = vector.clone();
        let changed_vector = vector.clone().set(0, i64::from(values[0]) + 1);
        prop_assert_eq!(val_i64(&vector.get(0)), i64::from(values[0]));
        prop_assert_eq!(val_i64(&vector_sibling.get(0)), i64::from(values[0]));
        prop_assert_eq!(val_i64(&changed_vector.get(0)), i64::from(values[0]) + 1);

        let matrix = IntMat::from_i64_rows(
            &ctx,
            vec![
                values[..3].iter().copied().map(i64::from).collect(),
                values[3..6].iter().copied().map(i64::from).collect(),
            ],
        );
        let matrix_sibling = matrix.clone();
        let changed_matrix = matrix.clone().set(1, 2, i64::from(values[5]) + 1);
        prop_assert!(matrix.plain_is_equal(&matrix_sibling));
        prop_assert_eq!(val_i64(&matrix.get(1, 2)), i64::from(values[5]));
        prop_assert_eq!(val_i64(&changed_matrix.get(1, 2)), i64::from(values[5]) + 1);

        let space = Space::set(&ctx, parameters, dimensions);
        let retained_space = space.clone();
        let invalid_space = catch_unwind(AssertUnwindSafe(|| {
            let _ = space.clone().insert_dims(SpaceDim::Set, dimensions + 1, 1);
        }));
        prop_assert!(invalid_space.is_err());
        prop_assert_eq!(space, retained_space);

        let retained_vector = vector.clone();
        let invalid_vector = catch_unwind(AssertUnwindSafe(|| {
            let _ = vector.clone().set(vector.len(), 0);
        }));
        prop_assert!(invalid_vector.is_err());
        for position in 0..vector.len() {
            prop_assert_eq!(
                val_i64(&vector.get(position)),
                val_i64(&retained_vector.get(position))
            );
        }

        let mixed_context = catch_unwind(AssertUnwindSafe(|| {
            let _ = Constraint::equality(
                local.clone(),
                IntVec::zero(&other_ctx, width),
            );
        }));
        prop_assert!(mixed_context.is_err());
        prop_assert!(aff.plain_is_equal(&aff_sibling));
    }
}

#[test]
fn empty_and_zero_arity_storage_matrix_is_semantically_stable() {
    let ctx = Context::new();
    let empty_vector = IntVec::zero(&ctx, 0);
    assert!(empty_vector.is_empty());
    assert_eq!(empty_vector.clone().insert(0, 0).len(), 0);

    for (rows, columns) in [(0, 0), (0, 3), (3, 0)] {
        let matrix = IntMat::zero(&ctx, rows, columns);
        assert_eq!(matrix.rows(), rows);
        assert_eq!(matrix.columns(), columns);
        assert!(matrix.plain_is_equal(&matrix.clone()));
    }

    let point = Point::new(set_space(&ctx, 0, 0), 1_i64, IntVec::zero(&ctx, 0));
    assert!(!point.is_void());
    assert_eq!(point.coordinates().len(), 0);
    assert!(Point::<Dyn>::void(set_space(&ctx, 0, 0)).is_void());

    assert_eq!(map_space(&ctx, 0, 0, 0).as_space().total_dim(), 0);
}
