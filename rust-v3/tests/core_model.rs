use isl::{
    Aff, BasicMap, BasicSet, Constraint, Context, ContextOptions, Id, IdToken, IntVec, IntoVal,
    IslError, LocalSpace, LocalSpaceDim, Map, MapDim, MapSpace, MatrixError, Schedule, Set, SetDim,
    SetSpace, Space, SpaceDim, SpaceTuple, UnionSet, Val, try_sccs_by,
};
use static_assertions::{assert_impl_all, assert_not_impl_any};
use std::collections::{HashMap, hash_map::DefaultHasher};
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn set_space(ctx: &Context, parameters: usize, dimensions: usize) -> SetSpace {
    ctx.set_space(parameters, dimensions)
}

fn map_space(ctx: &Context, parameters: usize, input: usize, output: usize) -> MapSpace {
    ctx.map_space(parameters, input, output)
}

fn hash<T: Hash>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

#[test]
fn ownership_threading_and_context_lifecycle_contracts() {
    assert_not_impl_any!(Context: Send, Sync);
    assert_not_impl_any!(Id: Send, Sync, Ord);
    assert_not_impl_any!(Val: Send, Sync, Eq, Ord);
    assert_not_impl_any!(Set: Send, Sync);
    assert_not_impl_any!(Space: Send, Sync);
    assert_not_impl_any!(IntVec: Send, Sync);
    assert_not_impl_any!(LocalSpace: Send, Sync);
    assert_not_impl_any!(Aff: Send, Sync);
    assert_not_impl_any!(isl::UnionSet: Send, Sync);
    assert_not_impl_any!(isl::PwAff: Send, Sync);
    assert_not_impl_any!(isl::FixedBox: Send, Sync);
    assert_not_impl_any!(isl::UnionAccessInfo: Send, Sync);
    assert_not_impl_any!(isl::Schedule: Send, Sync);
    assert_not_impl_any!(isl::ScheduleNode: Send, Sync);
    assert_not_impl_any!(isl::AstExpr: Send, Sync);
    assert_not_impl_any!(isl::AstNode: Send, Sync);
    assert_not_impl_any!(isl::AstBuild: Send, Sync);
    assert_not_impl_any!(isl::AstPrintOptions: Send, Sync);
    assert_not_impl_any!(isl::Printer: Send, Sync);
    #[cfg(feature = "stream")]
    assert_not_impl_any!(isl::Stream<'static>: Send, Sync);
    #[cfg(feature = "polynomial")]
    assert_not_impl_any!(isl::QPolynomial: Send, Sync);
    assert_impl_all!(isl::CancelToken: Send, Sync, Clone, std::fmt::Debug);
    assert_impl_all!(IdToken: Send, Sync, Clone, Copy, Eq, Hash);

    Context::with(|ctx| {
        let value = ctx.val(7);
        let clone = value.clone();
        assert_eq!(clone.to_i64(), Some(7));
        assert_eq!(value, clone);
    });
}

#[test]
fn compiler_pass_can_own_its_context_domain_and_schedule() {
    struct CompilerPass {
        ctx: Context,
        domain: Set,
        schedule: Schedule,
    }

    fn assert_static<T: 'static>(_: &T) {}

    let pass = Context::with(|ctx| {
        let domain = Set::universe(set_space(&ctx, 0, 1));
        let schedule =
            Schedule::from_domain(UnionSet::empty(ctx.params_space(0)).add_set(domain.clone()));
        CompilerPass {
            ctx,
            domain,
            schedule,
        }
    });
    assert_static(&pass);
    assert!(pass.ctx.same_context(pass.domain.ctx()));
    assert!(pass.ctx.same_context(pass.schedule.ctx()));
    assert!(pass.ctx.clone().same_context(&pass.ctx));
    assert!(!Context::default().same_context(&pass.ctx));

    let CompilerPass {
        ctx,
        domain,
        schedule,
    } = pass;
    drop(ctx);
    assert!(
        schedule
            .domain()
            .entries()
            .next()
            .unwrap()
            .plain_is_equal(&domain)
    );
}

#[test]
fn identifiers_intern_by_identity_and_tokens() {
    Context::with(|ctx| {
        let first = ctx.id("S");
        let second = ctx.id(String::from("S"));
        assert_eq!(first, second);
        assert_eq!(hash(&first), hash(&second));
        assert_eq!(first.name(), Some("S"));

        let token = IdToken::fresh();
        let other_token = IdToken::fresh();
        let mut payloads = HashMap::new();
        payloads.insert(token, String::from("payload"));
        payloads.insert(other_token, String::from("payload"));
        let payload = ctx.id_with_token("S", token);
        let same_payload = ctx.id_with_token("S", token);
        let other_payload = ctx.id_with_token("S", other_token);
        assert_eq!(payload, same_payload);
        assert_ne!(payload, first);
        assert_ne!(payload, other_payload);
        assert_eq!(
            payload.token().and_then(|token| payloads.get(&token)),
            Some(&String::from("payload"))
        );

        let anonymous = ctx.anonymous_id_with_token(token);
        assert_eq!(anonymous.name(), None);
        assert_eq!(anonymous.token(), Some(token));
        assert_eq!(
            anonymous.token().and_then(|key| payloads.get(&key)),
            payloads.get(&token)
        );

        Context::with(|other_ctx| {
            assert_ne!(first, other_ctx.id("S"));
        });
    });
}

#[test]
fn scalar_states_normalize_and_follow_extended_number_rules() {
    Context::with(|ctx| {
        assert_eq!(ctx.val_fraction(6, -8), ctx.val_fraction(-3, 4));
        assert_eq!(ctx.val_fraction(0, -9), ctx.val(0));
        assert_eq!(ctx.val_fraction(3, 2).to_i64(), None);
        assert_eq!(ctx.val(u64::MAX).to_i64(), None);
        assert_eq!((-8_i8).into_val(&ctx).to_i64(), Some(-8));
        assert_eq!((-16_i16).into_val(&ctx).to_i64(), Some(-16));
        assert_eq!((-32_i32).into_val(&ctx).to_i64(), Some(-32));
        assert_eq!((-64_i64).into_val(&ctx).to_i64(), Some(-64));
        assert_eq!((-1_isize).into_val(&ctx).to_i64(), Some(-1));
        assert_eq!(8_u8.into_val(&ctx).to_u64(), Some(8));
        assert_eq!(16_u16.into_val(&ctx).to_u64(), Some(16));
        assert_eq!(32_u32.into_val(&ctx).to_u64(), Some(32));
        assert_eq!(64_u64.into_val(&ctx).to_u64(), Some(64));
        assert_eq!(1_usize.into_val(&ctx).to_u64(), Some(1));
        assert!(i128::MIN.into_val(&ctx) < i64::MIN.into_val(&ctx));
        assert!(u128::MAX.into_val(&ctx) > u64::MAX.into_val(&ctx));

        let nan = ctx.val_nan();
        let pos = ctx.val_infty();
        let neg = ctx.val_neg_infty();
        assert_ne!(nan, nan);
        assert_eq!(nan.partial_cmp(&ctx.val(0)), None);
        assert!((&pos + &neg).is_nan());
        assert!((&pos * ctx.val(0)).is_nan());
        assert!((ctx.val(1) / ctx.val(0)).is_nan());

        let left = ctx.val_fraction(3, 2);
        let right = ctx.val_fraction(5, 3);
        assert_eq!(left.clone() + right.clone(), ctx.val_fraction(19, 6));
        assert_eq!(left.clone() * right.clone(), ctx.val_fraction(5, 2));
        assert_eq!(left.clone() / right, ctx.val_fraction(9, 10));
        assert_eq!(-left, ctx.val_fraction(-3, 2));
        assert_eq!(neg.clone() * ctx.val(-2), pos);
        assert_eq!(pos.clone() / ctx.val(-2), neg);

        let mut large = ctx.val(u64::MAX);
        for _ in 0..3 {
            large = &large * &large;
        }
        assert_eq!(large.clone(), large);

        Context::with(|other_ctx| {
            assert!(neg < other_ctx.val(-1));
            assert!(pos > other_ctx.val(1));
            assert_eq!(ctx.val_fraction(1, 2), other_ctx.val_fraction(1, 2));
        });
    });
}

#[test]
fn val_inequality_is_the_complement_of_equality() {
    Context::with(|ctx| {
        let values = [
            ctx.val_nan(),
            ctx.val_neg_infty(),
            ctx.val(1),
            ctx.val_fraction(3, 2),
            ctx.val_infty(),
        ];
        for left in &values {
            for right in &values {
                let equal = *left == *right;
                assert_eq!(*left != *right, !equal, "{left:?} versus {right:?}");
            }
        }
    });
}

#[test]
fn dense_storage_is_copy_on_write_and_validates_shapes() {
    Context::with(|ctx| {
        let original = ctx.int_vec([1, 2, 3, 4]);
        let edited = original.clone().move_elements(0, 2..4).set_element(1, 9);
        assert_eq!(original.element(0).to_i64(), Some(1));
        assert_eq!(original.element(2).to_i64(), Some(3));
        assert_eq!(edited.element(0).to_i64(), Some(3));
        assert_eq!(edited.element(1).to_i64(), Some(9));

        let inserted = original.clone().insert_zeros(2, 2);
        assert_eq!(inserted.len(), 6);
        assert_eq!(inserted.element(1).to_i64(), Some(2));
        assert_eq!(inserted.element(2).to_i64(), Some(0));
        assert_eq!(inserted.element(3).to_i64(), Some(0));
        assert_eq!(inserted.element(4).to_i64(), Some(3));
        let moved_to_end = original.clone().move_elements(3, 0..1);
        for (position, expected) in [2, 3, 4, 1].into_iter().enumerate() {
            assert_eq!(moved_to_end.element(position).to_i64(), Some(expected));
        }

        let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
        let matrix_edit = matrix.clone().set_element(1, 0, 8);
        assert_eq!(matrix.element(1, 0).to_i64(), Some(3));
        assert_eq!(matrix_edit.element(1, 0).to_i64(), Some(8));
        assert!(!matrix.is_equal(&matrix_edit));

        let ragged = catch_unwind(AssertUnwindSafe(|| {
            let _ = ctx.int_mat(vec![vec![1], vec![2, 3]]);
        }));
        assert!(ragged.is_err());
    });
}

#[test]
fn spaces_preserve_c_equality_nesting_and_typed_views() {
    Context::with(|ctx| {
        let anonymous = ctx.set_space(0, 2).into_space();

        let ordinary_ids = anonymous
            .clone()
            .set_dim_name(SpaceDim::Set, 0, "i")
            .set_dim_name(SpaceDim::Set, 1, "j");
        assert_eq!(anonymous, ordinary_ids);
        assert_eq!(hash(&anonymous), hash(&ordinary_ids));

        let named = anonymous.clone().set_tuple_name(SpaceTuple::Set, "S");
        Context::with(|other_ctx| {
            let foreign_anonymous = other_ctx.set_space(0, 2).into_space();
            assert_eq!(anonymous, foreign_anonymous);
            assert_eq!(hash(&anonymous), hash(&foreign_anonymous));
            let foreign_named = foreign_anonymous.set_tuple_name(SpaceTuple::Set, "S");
            assert_ne!(named, foreign_named);
        });

        let map = ctx
            .map_space(0, 1, 1)
            .into_space()
            .set_tuple_name(SpaceTuple::In, "D")
            .set_tuple_name(SpaceTuple::Out, "R");
        assert_ne!(
            map,
            map.clone().set_tuple_name(SpaceTuple::In, "other-domain")
        );
        assert_ne!(
            map,
            map.clone().set_tuple_name(SpaceTuple::Out, "other-range")
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = ctx.set_space(0, 4).into_space().move_dims(
                    SpaceDim::Set,
                    1,
                    SpaceDim::Set,
                    0,
                    2,
                );
            }))
            .is_err()
        );

        let parameter = ctx
            .set_space(1, 0)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "n");
        Context::with(|other_ctx| {
            let foreign_parameter =
                other_ctx
                    .set_space(1, 0)
                    .into_space()
                    .set_dim_name(SpaceDim::Param, 0, "n");
            assert_ne!(parameter, foreign_parameter);
        });

        let nested = ctx
            .map_space(1, 1, 1)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "n");
        let wrapped = ctx
            .set_space(1, 2)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "n")
            .set_nested(SpaceTuple::Set, nested);
        let wrapped =
            wrapped
                .insert_dims(SpaceDim::Param, 0, 1)
                .set_dim_name(SpaceDim::Param, 0, "m");
        let nested = wrapped.nested(SpaceTuple::Set).expect("wrapped tuple");
        assert_eq!(nested.n_param(), 2);
        assert_eq!(
            nested.dim_id(SpaceDim::Param, 0),
            wrapped.dim_id(SpaceDim::Param, 0)
        );
        assert_eq!(
            nested.dim_id(SpaceDim::Param, 1),
            wrapped.dim_id(SpaceDim::Param, 1)
        );
        assert_eq!(
            SetSpace::try_from_space(wrapped.clone())
                .expect("wrapping set")
                .unwrap()
                .wrap()
                .into_space(),
            wrapped
        );

        assert!(SetSpace::try_from_space(anonymous).is_ok());
        assert!(MapSpace::try_from_space(ctx.set_space(0, 0).into_space()).is_err());
    });
}
#[test]
fn local_divisions_preserve_unknowns_normalize_and_track_surgery() {
    Context::with(|ctx| {
        let base = LocalSpace::from(ctx.set_space(0, 1));
        let unknown = base.clone().add_unknown();
        assert_eq!(unknown.n_div(), 1);
        assert!(!unknown.div_is_known(0));
        assert!(unknown.division(0).is_none());

        let known = base.add_division(6_i64, ctx.int_vec([-5, 12]));
        let (denominator, coefficients) = known.division(0).expect("known division");
        assert_eq!(denominator.to_i64(), Some(1));
        assert_eq!(coefficients.element(0).to_i64(), Some(-1));
        assert_eq!(coefficients.element(1).to_i64(), Some(2));

        let positive_fraction =
            LocalSpace::from(ctx.set_space(0, 1)).add_division(6_i64, ctx.int_vec([5, 12]));
        let (denominator, coefficients) = positive_fraction.division(0).expect("known division");
        assert_eq!(denominator.to_i64(), Some(1));
        assert_eq!(coefficients.element(0).to_i64(), Some(0));
        assert_eq!(coefficients.element(1).to_i64(), Some(2));

        let exact_negative =
            LocalSpace::from(ctx.set_space(0, 1)).add_division(6_i64, ctx.int_vec([-12, 12]));
        let (_, coefficients) = exact_negative.division(0).expect("known division");
        assert_eq!(coefficients.element(0).to_i64(), Some(-2));

        let negative_denominator =
            LocalSpace::from(ctx.set_space(0, 1)).add_division(-6_i64, ctx.int_vec([5, -12]));
        assert!(negative_denominator.is_equal(&known));

        let partial_reduction =
            LocalSpace::from(ctx.set_space(0, 1)).add_division(6_i64, ctx.int_vec([5, 4]));
        let (denominator, coefficients) = partial_reduction.division(0).expect("known division");
        assert_eq!(denominator.to_i64(), Some(3));
        assert_eq!(coefficients.element(0).to_i64(), Some(2));
        assert_eq!(coefficients.element(1).to_i64(), Some(2));

        let chained = known.clone().add_division(1_i64, ctx.int_vec([0, 0, 1]));
        assert_eq!(chained.division(0).expect("first division").1.len(), 3);
        assert_eq!(
            chained
                .division(0)
                .expect("first division")
                .1
                .element(2)
                .to_i64(),
            Some(0)
        );
        let inserted = known.clone().insert_dims(LocalSpaceDim::Set, 0, 1);
        let (_, coefficients) = inserted.division(0).expect("known division");
        assert_eq!(coefficients.len(), 3);
        assert_eq!(coefficients.element(1).to_i64(), Some(0));
        assert_eq!(coefficients.element(2).to_i64(), Some(2));
        assert!(known.is_equal(inserted.drop_unused_dims(LocalSpaceDim::Set, 0, 1)));

        let used_drop = catch_unwind(AssertUnwindSafe(|| {
            let _ = known.clone().drop_unused_dims(LocalSpaceDim::Set, 0, 1);
        }));
        assert!(used_drop.is_err());
    });
}

#[test]
fn public_local_division_queries_are_exact_and_arbitrary_precision() {
    Context::with(|ctx| {
        let local = LocalSpace::from(ctx.set_space(1, 1))
            .add_division(7_i64, ctx.int_vec([5, 2, 3]))
            .add_unknown();

        assert_eq!(local.n_div(), 2);
        assert!(local.div_is_known(0));
        assert!(!local.div_is_known(1));
        assert!(!local.divs_known());
        assert!(local.division(1).is_none());

        let (denominator, coefficients) = local.division(0).expect("known division");
        assert_eq!(denominator, ctx.val(7));
        assert_eq!(coefficients.len(), 4);
        assert_eq!(
            (0..coefficients.len())
                .map(|position| coefficients.element(position))
                .collect::<Vec<_>>(),
            [ctx.val(5), ctx.val(2), ctx.val(3), ctx.val(0)]
        );

        let huge = ctx.val(200).pow2();
        let arbitrary = LocalSpace::from(ctx.set_space(0, 1)).add_division(
            huge.clone() + 1,
            IntVec::zero(&ctx, 2)
                .set_element(0, 5)
                .set_element(1, huge.clone()),
        );
        let (large_denominator, large_coefficients) =
            arbitrary.division(0).expect("known arbitrary division");
        assert_eq!(large_denominator, huge.clone() + 1);
        assert_eq!(large_coefficients.element(0), ctx.val(5));
        assert_eq!(large_coefficients.element(1), huge);

        let extended = local.clone().add_unknown();
        assert_eq!(extended.n_div(), 3);
        assert_eq!(local.n_div(), 2);
        assert_eq!(
            local.division(0).expect("retained known division").0,
            ctx.val(7)
        );
    });
}

#[test]
fn affine_constraints_and_relations_keep_exact_rows_and_cow_state() {
    Context::with(|ctx| {
        let local = LocalSpace::from(ctx.set_space(0, 1));
        let aff = Aff::from_coefficients(local.clone(), -4_i64, ctx.int_vec([6, 10]));
        assert_eq!(aff.denominator().and_then(|value| value.to_i64()), Some(2));
        let coefficients = aff.coefficients().expect("finite affine");
        assert_eq!(coefficients.element(0).to_i64(), Some(-3));
        assert_eq!(coefficients.element(1).to_i64(), Some(-5));
        assert!(Aff::nan_on_domain(local.clone()).is_nan());

        let equality = Constraint::equality(local.clone(), ctx.int_vec([-1, 1]));
        let universe = BasicSet::from_local_space(local.clone());
        let constrained = universe.clone().add_constraint(equality.clone());
        assert!(universe.is_universe().unwrap());
        assert_eq!(constrained.n_equality(), 1);
        assert!(constrained.constraints()[0].plain_is_equal(&equality));
        assert!(!universe.plain_is_equal(&constrained));

        let rational = constrained.clone().set_rational(true);
        assert!(rational.is_rational());
        assert!(!constrained.is_rational());

        let explicit_empty = BasicSet::empty(set_space(&ctx, 0, 1));
        assert!(explicit_empty.is_explicit_empty());
        assert!(!explicit_empty.is_universe().unwrap());
        assert!(Set::from_basic_set(explicit_empty.clone()).plain_is_empty());
        assert!(
            Set::empty(set_space(&ctx, 0, 1))
                .add_basic_set(explicit_empty)
                .plain_is_empty()
        );

        let explicit_empty_map = BasicMap::empty(map_space(&ctx, 0, 1, 1));
        assert!(Map::from_basic_map(explicit_empty_map.clone()).plain_is_empty());
        assert!(
            Map::empty(map_space(&ctx, 0, 1, 1))
                .add_basic_map(explicit_empty_map)
                .plain_is_empty()
        );

        let finite_empty = Set::empty(set_space(&ctx, 0, 1));
        let with_piece = finite_empty
            .clone()
            .add_basic_set(BasicSet::from_local_space(local));
        assert!(finite_empty.plain_is_empty());
        assert_eq!(with_piece.n_basic_set(), 1);
        assert_eq!(with_piece.basic_sets().len(), 1);

        let _ = map_space(&ctx, 0, 0, 0);
    });
}

fn assert_basic_map_row_surgery(ctx: &Context) {
    let local = LocalSpace::from(ctx.map_space(1, 2, 2));
    let equality = Constraint::equality(local.clone(), ctx.int_vec([1, 2, 3, 4, 5, 6]));
    let original = BasicMap::from_constraints(local, vec![equality]);
    let moved = original
        .clone()
        .move_dims((MapDim::Out, 1), (MapDim::In, 0), 1);
    assert_eq!(original.space().dim(SpaceDim::In), Some(2));
    assert_eq!(original.space().dim(SpaceDim::Out), Some(2));
    assert_eq!(moved.space().dim(SpaceDim::In), Some(1));
    assert_eq!(moved.space().dim(SpaceDim::Out), Some(3));
    let coefficients = moved.constraints()[0].coefficients();
    assert_eq!(
        (0..coefficients.len())
            .map(|position| coefficients.element(position).to_i64())
            .collect::<Vec<_>>(),
        vec![Some(1), Some(2), Some(4), Some(5), Some(3), Some(6)]
    );
}

fn assert_basic_set_surgery(ctx: &Context) {
    let basic_set = BasicSet::from_local_space(LocalSpace::from(ctx.set_space(1, 2)).add_unknown());
    assert_eq!(basic_set.clone().add_params(1).space().n_param(), 2);
    assert_eq!(
        basic_set.clone().add_set_dims(1).space().dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(basic_set.clone().insert_params(0, 1).space().n_param(), 2);
    assert_eq!(
        basic_set
            .clone()
            .insert_set_dims(1, 1)
            .space()
            .dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(basic_set.clone().remove_params(..).space().n_param(), 0);
    assert_eq!(
        basic_set
            .clone()
            .remove_set_dims(0..1)
            .space()
            .dim(SpaceDim::Set),
        Some(1)
    );
    assert_eq!(
        basic_set
            .clone()
            .remove_local_divs(..)
            .local_space()
            .n_div(),
        0
    );
    assert_eq!(
        basic_set
            .move_dims((SetDim::Set, 0), (SetDim::Param, 0), 1)
            .space()
            .n_param(),
        0
    );
}

fn assert_basic_map_surgery(ctx: &Context) {
    let basic_map =
        BasicMap::from_local_space(LocalSpace::from(ctx.map_space(1, 2, 2)).add_unknown());
    assert_eq!(basic_map.clone().add_params(1).space().n_param(), 2);
    assert_eq!(
        basic_map
            .clone()
            .add_domain_dims(1)
            .space()
            .dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(
        basic_map
            .clone()
            .add_range_dims(1)
            .space()
            .dim(SpaceDim::Out),
        Some(3)
    );
    assert_eq!(basic_map.clone().insert_params(0, 1).space().n_param(), 2);
    assert_eq!(
        basic_map
            .clone()
            .insert_domain_dims(1, 1)
            .space()
            .dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(
        basic_map
            .clone()
            .insert_range_dims(1, 1)
            .space()
            .dim(SpaceDim::Out),
        Some(3)
    );
    assert_eq!(basic_map.clone().remove_params(..).space().n_param(), 0);
    assert_eq!(
        basic_map
            .clone()
            .remove_domain_dims(0..1)
            .space()
            .dim(SpaceDim::In),
        Some(1)
    );
    assert_eq!(
        basic_map
            .clone()
            .remove_range_dims(0..1)
            .space()
            .dim(SpaceDim::Out),
        Some(1)
    );
    assert_eq!(basic_map.remove_local_divs(..).local_space().n_div(), 0);
}

fn assert_set_surgery(ctx: &Context) {
    let set = Set::universe(set_space(ctx, 1, 2));
    assert_eq!(set.clone().add_params(1).space().n_param(), 2);
    assert_eq!(
        set.clone().add_set_dims(1).space().dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(set.clone().insert_params(0, 1).space().n_param(), 2);
    assert_eq!(
        set.clone().insert_set_dims(0, 1).space().dim(SpaceDim::Set),
        Some(3)
    );
    assert_eq!(set.clone().remove_params(..).space().n_param(), 0);
    assert_eq!(
        set.clone().remove_set_dims(0..1).space().dim(SpaceDim::Set),
        Some(1)
    );
    assert_eq!(
        set.move_dims((SetDim::Set, 0), (SetDim::Param, 0), 1)
            .space()
            .n_param(),
        0
    );
}

fn assert_map_surgery(ctx: &Context) {
    let map = Map::universe(map_space(ctx, 1, 2, 2));
    assert_eq!(map.clone().add_params(1).space().n_param(), 2);
    assert_eq!(
        map.clone().add_domain_dims(1).space().dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(
        map.clone().add_range_dims(1).space().dim(SpaceDim::Out),
        Some(3)
    );
    assert_eq!(map.clone().insert_params(0, 1).space().n_param(), 2);
    assert_eq!(
        map.clone()
            .insert_domain_dims(0, 1)
            .space()
            .dim(SpaceDim::In),
        Some(3)
    );
    assert_eq!(
        map.clone()
            .insert_range_dims(0, 1)
            .space()
            .dim(SpaceDim::Out),
        Some(3)
    );
    assert_eq!(map.clone().remove_params(..).space().n_param(), 0);
    assert_eq!(
        map.clone()
            .remove_domain_dims(0..1)
            .space()
            .dim(SpaceDim::In),
        Some(1)
    );
    assert_eq!(
        map.clone()
            .remove_range_dims(0..1)
            .space()
            .dim(SpaceDim::Out),
        Some(1)
    );
    assert_eq!(
        map.move_dims((MapDim::Out, 0), (MapDim::In, 0), 1)
            .space()
            .dim(SpaceDim::In),
        Some(1)
    );
}

#[test]
fn relation_dimension_surgery_updates_rows_spaces_and_cow_views() {
    Context::with(|ctx| {
        assert_basic_map_row_surgery(&ctx);
        assert_basic_set_surgery(&ctx);
        assert_basic_map_surgery(&ctx);
        assert_set_surgery(&ctx);
        assert_map_surgery(&ctx);
    });
}

#[test]
fn operation_control_cross_thread_cancellation_stops_graph_traversal() {
    Context::with(|ctx| {
        let token = ctx.cancel_token();
        let peer = ctx.cancel_token();
        let worker = token.clone();
        let (start_cancel, ready) = std::sync::mpsc::channel();
        let (cancelled, wait_for_cancel) = std::sync::mpsc::channel();
        let thread = std::thread::spawn(move || {
            ready.recv().expect("graph traversal reached an edge");
            worker.cancel();
            cancelled.send(()).expect("traversal is waiting");
        });

        let result = ctx.with_max_operations(10, |ctx| {
            try_sccs_by(vec![0, 1, 2], |_, _| {
                ctx.check()?;
                if ctx.operations() == 1 {
                    start_cancel.send(()).expect("worker is waiting");
                    wait_for_cancel
                        .recv()
                        .expect("worker cancelled the context");
                }
                Ok(false)
            })
        });

        drop(start_cancel);
        thread.join().expect("cancellation thread");
        assert_eq!(result, Err(IslError::Limit(isl::LimitError::Aborted)));
        assert!(ctx.is_aborted());
        assert!(token.is_cancelled());
        assert!(peer.is_cancelled());
        assert_eq!(ctx.operations(), 1);
    });
}

#[test]
fn operation_control_resume_invalidates_tokens_and_preserves_count() {
    Context::with(|ctx| {
        let one = ctx.val(1);
        let two = ctx.val(2);
        let stale = ctx.cancel_token();
        ctx.abort();
        assert!(ctx.is_aborted());
        assert!(stale.is_cancelled());
        assert_eq!(ctx.check(), Err(isl::LimitError::Aborted));
        assert_eq!((one + two).to_i64(), Some(3));
        assert_eq!(ctx.val(4).to_i64(), Some(4));
        let operations = ctx.operations();

        ctx.resume();
        assert!(!ctx.is_aborted());
        assert!(!stale.is_cancelled());
        assert_eq!(ctx.operations(), operations);

        let fresh = ctx.cancel_token();
        std::thread::spawn(move || {
            stale.cancel();
            assert!(!stale.is_cancelled());
        })
        .join()
        .expect("stale token thread");
        assert_eq!(ctx.check(), Ok(()));
        fresh.cancel();
        assert_eq!(ctx.check(), Err(isl::LimitError::Aborted));
        ctx.resume();
        assert_eq!(ctx.check(), Ok(()));
    });
}

#[test]
fn operation_control_quota_allows_exact_limit_and_recovers_on_reset() {
    let options = ContextOptions::default().with_max_operations(2);
    Context::with_configured(options, |ctx| {
        assert_eq!(ctx.operations(), 0);
        assert_eq!(ctx.max_operations(), 2);
        assert_eq!(ctx.check(), Ok(()));
        assert_eq!(ctx.check(), Ok(()));
        assert_eq!(
            ctx.check(),
            Err(isl::LimitError::QuotaExceeded { max_operations: 2 })
        );
        assert_eq!(ctx.operations(), 2);
        assert_eq!(ctx.val(3).to_i64(), Some(3));
        assert_eq!(ctx.operations(), 3);

        ctx.abort();
        assert_eq!(ctx.check(), Err(isl::LimitError::Aborted));
        ctx.resume();
        assert_eq!(
            ctx.check(),
            Err(isl::LimitError::QuotaExceeded { max_operations: 2 })
        );
        ctx.reset_operations();
        assert_eq!(ctx.check(), Ok(()));

        ctx.set_max_operations(0);
        for _ in 0..10 {
            assert_eq!(ctx.check(), Ok(()));
        }
        assert_eq!(ctx.operations(), 11);
    });
}

#[test]
fn operation_control_nested_budgets_restore_limits_and_accumulate_counts() {
    Context::with(|ctx| {
        ctx.set_max_operations(8);
        ctx.check().expect("outer operation");
        let result = ctx.with_max_operations(3, |ctx| {
            assert_eq!(ctx.operations(), 0);
            ctx.check()?;
            ctx.with_max_operations(0, |ctx| {
                assert_eq!(ctx.operations(), 0);
                assert_eq!(ctx.max_operations(), 0);
                ctx.check()?;
                ctx.check()
            })?;
            assert_eq!(ctx.max_operations(), 3);
            assert_eq!(ctx.operations(), 3);
            ctx.check()
        });
        assert_eq!(
            result,
            Err(isl::LimitError::QuotaExceeded { max_operations: 3 })
        );
        assert_eq!(ctx.max_operations(), 8);
        assert_eq!(ctx.operations(), 4);
        assert_eq!(ctx.check(), Ok(()));
    });
}

#[cfg(panic = "unwind")]
#[test]
fn operation_budget_restores_limits_when_the_callback_panics() {
    Context::with(|ctx| {
        ctx.set_max_operations(5);
        let panic = catch_unwind(AssertUnwindSafe(|| {
            let _ = ctx.with_max_operations::<(), isl::LimitError>(1, |ctx| {
                ctx.check().expect("one operation fits");
                panic!("callback failed");
            });
        }));
        assert!(panic.is_err());
        assert_eq!(ctx.max_operations(), 5);
        assert_eq!(ctx.operations(), 1);
    });
}

#[test]
fn operation_control_right_inverse_checks_quota_inside_reduction() {
    Context::with(|ctx| {
        let entries = vec![vec![6, 4, 0], vec![0, 6, 2]];
        let matrix = ctx.int_mat(entries.clone());
        let expected = matrix.clone().right_inverse().expect("full row rank");
        let previous_operations = ctx.operations();

        // The entry and first pivot checks fit. The first elimination check exceeds the quota.
        let limited = ctx.with_max_operations(2, |_| matrix.right_inverse());
        assert_eq!(
            limited.expect_err("elimination needs more operations"),
            isl::MatrixError::Limit(isl::LimitError::QuotaExceeded { max_operations: 2 })
        );
        assert_eq!(ctx.operations(), previous_operations + 2);
        assert!(matrix.is_equal(&ctx.int_mat(entries)));

        ctx.abort();
        assert_eq!(
            matrix.right_inverse().expect_err("aborted context"),
            isl::MatrixError::Limit(isl::LimitError::Aborted)
        );
        ctx.resume();
        let before = ctx.operations();
        let actual = matrix.right_inverse().expect("resumed context");
        assert!(actual.is_equal(&expected));
        let cost = ctx.operations() - before;
        assert!(
            ctx.with_max_operations(cost, |_| matrix.right_inverse())
                .expect("exact operation budget")
                .is_equal(&expected)
        );

        let rank_deficient = ctx.int_mat(vec![vec![1, 2], vec![2, 4]]);
        assert_eq!(
            rank_deficient
                .right_inverse()
                .expect_err("rank-deficient matrix"),
            MatrixError::RankDeficient
        );
    });
}
