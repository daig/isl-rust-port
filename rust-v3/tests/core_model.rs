use isl::{
    Aff, Anonymous, BasicMap, BasicSet, CancelKind, Constraint, Context, Dyn, Exact, Fixed, Id,
    IdUser, IntVec, IntoVal, LocalSpace, Map, MapDim, MapSpace, Pair, Role, Set, SetDim, SetSpace,
    Space, SpaceDim, SpaceTuple, TupleSchema, Val,
};
use static_assertions::{assert_impl_all, assert_not_impl_any};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

struct StatementRole;
struct ArrayRole;

struct StatementSchema;
impl TupleSchema for StatementSchema {
    type Role = StatementRole;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("S") && space.tuple_dim(tuple) == Some(2)
    }
}

struct ArraySchema;
impl TupleSchema for ArraySchema {
    type Role = ArrayRole;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("A") && space.tuple_dim(tuple) == Some(1)
    }
}

fn set_space<'id>(ctx: &Context<'id>, parameters: usize, dimensions: usize) -> SetSpace<'id, Dyn> {
    SetSpace::try_from_space(ctx.set_space(parameters, dimensions)).expect("set-shaped space")
}

fn map_space<'id>(
    ctx: &Context<'id>,
    parameters: usize,
    input: usize,
    output: usize,
) -> MapSpace<'id, Dyn, Dyn> {
    MapSpace::try_from_space(ctx.map_space(parameters, input, output)).expect("map-shaped space")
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
    assert_not_impl_any!(isl::CancelScope<'static, 'static>: Send, Sync);
    #[cfg(feature = "polynomial")]
    assert_not_impl_any!(isl::QPolynomial: Send, Sync);
    assert_impl_all!(isl::CancelToken: Send, Sync, Clone);

    Context::with(|ctx| {
        let value = ctx.val(7);
        let clone = value.clone();
        assert_eq!(clone.to_i64(), Some(7));
        assert_eq!(value, clone);
    });
}

#[test]
fn identifiers_intern_by_identity_and_user_tokens() {
    Context::with(|ctx| {
        let first = ctx.id("S");
        let second = ctx.id(String::from("S"));
        assert_eq!(first, second);
        assert_eq!(hash(&first), hash(&second));
        assert_eq!(first.name(), Some("S"));

        let token = IdUser::new(String::from("payload"));
        let payload = ctx.id_with_user("S", &token);
        let same_payload = ctx.id_with_user("S", &token);
        let other_payload = ctx.id_with_user("S", &IdUser::new(String::from("payload")));
        assert_eq!(payload, same_payload);
        assert_ne!(payload, first);
        assert_ne!(payload, other_payload);
        assert_eq!(
            payload.user::<String>().map(String::as_str),
            Some("payload")
        );
        assert!(payload.user::<u64>().is_none());

        let number = IdUser::new(42_u64);
        let anonymous = ctx.anonymous_id_with_user(&number);
        assert_eq!(anonymous.name(), None);
        assert_eq!(anonymous.user::<u64>(), Some(&42));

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
fn dense_storage_is_copy_on_write_and_validates_shapes() {
    Context::with(|ctx| {
        let original = ctx.int_vec([1, 2, 3, 4]);
        let edited = original.clone().move_range(0, 2, 2).set(1, 9);
        assert_eq!(original.get(0).to_i64(), Some(1));
        assert_eq!(original.get(2).to_i64(), Some(3));
        assert_eq!(edited.get(0).to_i64(), Some(3));
        assert_eq!(edited.get(1).to_i64(), Some(9));

        let inserted = original.clone().insert(2, 2);
        assert_eq!(inserted.len(), 6);
        assert_eq!(inserted.get(1).to_i64(), Some(2));
        assert_eq!(inserted.get(2).to_i64(), Some(0));
        assert_eq!(inserted.get(3).to_i64(), Some(0));
        assert_eq!(inserted.get(4).to_i64(), Some(3));
        let moved_to_end = original.clone().move_range(4, 0, 1);
        for (position, expected) in [2, 3, 4, 1].into_iter().enumerate() {
            assert_eq!(moved_to_end.get(position).to_i64(), Some(expected));
        }

        let matrix = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
        let matrix_edit = matrix.clone().set(1, 0, 8);
        assert_eq!(matrix.get(1, 0).to_i64(), Some(3));
        assert_eq!(matrix_edit.get(1, 0).to_i64(), Some(8));
        assert!(!matrix.plain_is_equal(&matrix_edit));

        let ragged = catch_unwind(AssertUnwindSafe(|| {
            let _ = ctx.int_mat(vec![vec![1], vec![2, 3]]);
        }));
        assert!(ragged.is_err());
    });
}

#[test]
fn spaces_preserve_c_equality_nesting_and_typed_views() {
    Context::with(|ctx| {
        let anonymous = ctx.set_space(0, 2);

        let ordinary_ids = anonymous
            .clone()
            .set_dim_name(SpaceDim::Set, 0, "i")
            .set_dim_name(SpaceDim::Set, 1, "j");
        assert_eq!(anonymous, ordinary_ids);
        assert_eq!(hash(&anonymous), hash(&ordinary_ids));

        let named = anonymous.clone().set_tuple_name(SpaceTuple::Set, "S");
        Context::with(|other_ctx| {
            let foreign_anonymous = other_ctx.set_space(0, 2);
            assert_eq!(anonymous, foreign_anonymous);
            assert_eq!(hash(&anonymous), hash(&foreign_anonymous));
            let foreign_named = foreign_anonymous.set_tuple_name(SpaceTuple::Set, "S");
            assert_ne!(named, foreign_named);
        });

        let map = ctx
            .map_space(0, 1, 1)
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
                let _ = ctx
                    .set_space(0, 4)
                    .move_dims(SpaceDim::Set, 1, SpaceDim::Set, 0, 2);
            }))
            .is_err()
        );

        let parameter = ctx.set_space(1, 0).set_dim_name(SpaceDim::Param, 0, "n");
        Context::with(|other_ctx| {
            let foreign_parameter = other_ctx
                .set_space(1, 0)
                .set_dim_name(SpaceDim::Param, 0, "n");
            assert_ne!(parameter, foreign_parameter);
        });

        let nested = ctx.map_space(1, 1, 1).set_dim_name(SpaceDim::Param, 0, "n");
        let wrapped = ctx
            .set_space(1, 2)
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
        assert_eq!(wrapped.clone().unwrap().wrap(), wrapped);

        let fixed = SetSpace::<Fixed<(), 2>>::try_from_space(anonymous.clone());
        assert!(fixed.is_ok());
        assert!(SetSpace::<Fixed<(), 1>>::try_from_space(anonymous.clone()).is_err());
        assert!(SetSpace::<Anonymous>::try_from_space(anonymous).is_ok());
        assert!(MapSpace::<Dyn, Dyn>::try_from_space(ctx.set_space(0, 0)).is_err());
    });
}
#[test]
fn tuple_refinement_checks_arity_identity_context_and_nesting() {
    Context::with(|ctx| {
        let statement = ctx.set_space(0, 2).set_tuple_name(SpaceTuple::Set, "S");
        let exact: SetSpace<Exact<StatementSchema>> = statement
            .clone()
            .try_into_set()
            .expect("set-shaped space")
            .try_exact()
            .expect("statement schema");
        let role: SetSpace<Role<StatementRole>> = exact.widen_roles();
        let _: SetSpace<Fixed<StatementRole, 2>> = role.try_fix_arity().expect("statement arity");

        let mismatch = ctx
            .set_space(0, 1)
            .try_into_set()
            .expect("set-shaped space")
            .assume_role::<StatementRole>()
            .try_fix_arity::<2>()
            .expect_err("wrong arity must be rejected");
        let diagnostic = mismatch.to_string();
        assert!(diagnostic.contains("expected"));
        assert!(diagnostic.contains("arity Some(1)"));

        let access = ctx
            .map_space(0, 2, 1)
            .set_tuple_name(SpaceTuple::In, "S")
            .set_tuple_name(SpaceTuple::Out, "A");
        let exact_access: MapSpace<Exact<StatementSchema>, Exact<ArraySchema>> = access
            .clone()
            .try_into_map()
            .expect("map-shaped space")
            .try_exact()
            .expect("access schema");
        let roles: MapSpace<Role<StatementRole>, Role<ArrayRole>> = exact_access.widen_roles();
        let _: MapSpace<Fixed<StatementRole, 2>, Fixed<ArrayRole, 1>> =
            roles.try_fix_arities().expect("access arities");
        assert!(
            SetSpace::<Pair<Exact<StatementSchema>, Exact<ArraySchema>>>::try_from_space(
                access.wrap()
            )
            .is_ok()
        );
    });
}

#[test]
fn local_divisions_preserve_unknowns_normalize_and_track_surgery() {
    Context::with(|ctx| {
        let base = LocalSpace::from_space(ctx.set_space(0, 1));
        let unknown = base.clone().add_unknown();
        assert_eq!(unknown.n_div(), 1);
        assert!(!unknown.div_is_known(0));
        assert!(unknown.division(0).is_none());

        let known = base.add_division(6_i64, ctx.int_vec([-5, 12]));
        let (denominator, coefficients) = known.division(0).expect("known division");
        assert_eq!(denominator.to_i64(), Some(1));
        assert_eq!(coefficients.get(0).to_i64(), Some(-1));
        assert_eq!(coefficients.get(1).to_i64(), Some(2));

        let positive_fraction =
            LocalSpace::from_space(ctx.set_space(0, 1)).add_division(6_i64, ctx.int_vec([5, 12]));
        let (denominator, coefficients) = positive_fraction.division(0).expect("known division");
        assert_eq!(denominator.to_i64(), Some(1));
        assert_eq!(coefficients.get(0).to_i64(), Some(0));
        assert_eq!(coefficients.get(1).to_i64(), Some(2));

        let exact_negative =
            LocalSpace::from_space(ctx.set_space(0, 1)).add_division(6_i64, ctx.int_vec([-12, 12]));
        let (_, coefficients) = exact_negative.division(0).expect("known division");
        assert_eq!(coefficients.get(0).to_i64(), Some(-2));

        let negative_denominator =
            LocalSpace::from_space(ctx.set_space(0, 1)).add_division(-6_i64, ctx.int_vec([5, -12]));
        assert!(negative_denominator.plain_is_equal(&known));

        let partial_reduction =
            LocalSpace::from_space(ctx.set_space(0, 1)).add_division(6_i64, ctx.int_vec([5, 4]));
        let (denominator, coefficients) = partial_reduction.division(0).expect("known division");
        assert_eq!(denominator.to_i64(), Some(3));
        assert_eq!(coefficients.get(0).to_i64(), Some(2));
        assert_eq!(coefficients.get(1).to_i64(), Some(2));

        let chained = known.clone().add_division(1_i64, ctx.int_vec([0, 0, 1]));
        assert_eq!(chained.division(0).expect("first division").1.len(), 3);
        assert_eq!(
            chained
                .division(0)
                .expect("first division")
                .1
                .get(2)
                .to_i64(),
            Some(0)
        );
        let inserted = known.clone().insert_dims(SpaceDim::Set, 0, 1);
        let (_, coefficients) = inserted.division(0).expect("known division");
        assert_eq!(coefficients.len(), 3);
        assert_eq!(coefficients.get(1).to_i64(), Some(0));
        assert_eq!(coefficients.get(2).to_i64(), Some(2));
        assert!(known.plain_is_equal(&inserted.drop_unused_dims(SpaceDim::Set, 0, 1)));

        let used_drop = catch_unwind(AssertUnwindSafe(|| {
            let _ = known.clone().drop_unused_dims(SpaceDim::Set, 0, 1);
        }));
        assert!(used_drop.is_err());
    });
}

#[test]
fn affine_constraints_and_relations_keep_exact_rows_and_cow_state() {
    Context::with(|ctx| {
        let local = LocalSpace::from_space(ctx.set_space(0, 1));
        let aff = Aff::<Dyn>::from_coefficients(local.clone(), -4_i64, ctx.int_vec([6, 10]));
        assert_eq!(aff.denominator().and_then(|value| value.to_i64()), Some(2));
        let coefficients = aff.coefficients().expect("finite affine");
        assert_eq!(coefficients.get(0).to_i64(), Some(-3));
        assert_eq!(coefficients.get(1).to_i64(), Some(-5));
        assert!(Aff::<Dyn>::nan_on_domain(local.clone()).is_nan());

        let equality = Constraint::equality(local.clone(), ctx.int_vec([-1, 1]));
        let universe = BasicSet::<Dyn>::from_local_space(local.clone());
        let constrained = universe.clone().add_constraint(equality.clone());
        assert!(universe.is_universe());
        assert_eq!(constrained.n_equality(), 1);
        assert!(constrained.constraints()[0].plain_is_equal(&equality));
        assert!(!universe.plain_is_equal(&constrained));

        let rational = constrained.clone().set_rational(true);
        assert!(rational.is_rational());
        assert!(!constrained.is_rational());

        let explicit_empty = BasicSet::<Dyn>::empty(set_space(&ctx, 0, 1));
        assert!(explicit_empty.is_explicit_empty());
        assert!(!explicit_empty.is_universe());
        assert!(Set::from_basic_set(explicit_empty.clone()).is_empty());
        assert!(
            Set::<Dyn>::empty(set_space(&ctx, 0, 1))
                .add_basic_set(explicit_empty)
                .is_empty()
        );

        let explicit_empty_map = BasicMap::<Dyn, Dyn>::empty(map_space(&ctx, 0, 1, 1));
        assert!(Map::from_basic_map(explicit_empty_map.clone()).is_empty());
        assert!(
            Map::<Dyn, Dyn>::empty(map_space(&ctx, 0, 1, 1))
                .add_basic_map(explicit_empty_map)
                .is_empty()
        );

        let finite_empty = Set::<Dyn>::empty(set_space(&ctx, 0, 1));
        let with_piece = finite_empty
            .clone()
            .add_basic_set(BasicSet::from_local_space(local));
        assert!(finite_empty.is_empty());
        assert_eq!(with_piece.n_basic_set(), 1);
        assert_eq!(with_piece.basic_sets().len(), 1);

        let _ = map_space(&ctx, 0, 0, 0);
    });
}

fn assert_basic_map_row_surgery(ctx: &Context) {
    let local = LocalSpace::from_space(ctx.map_space(1, 2, 2));
    let equality = Constraint::equality(local.clone(), ctx.int_vec([1, 2, 3, 4, 5, 6]));
    let original = BasicMap::<Dyn, Dyn>::from_constraints(local, vec![equality]);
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
            .map(|position| coefficients.get(position).to_i64())
            .collect::<Vec<_>>(),
        vec![Some(1), Some(2), Some(4), Some(5), Some(3), Some(6)]
    );
}

fn assert_basic_set_surgery(ctx: &Context) {
    let basic_set = BasicSet::<Dyn>::from_local_space(
        LocalSpace::from_space(ctx.set_space(1, 2)).add_unknown(),
    );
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
    let basic_map = BasicMap::<Dyn, Dyn>::from_local_space(
        LocalSpace::from_space(ctx.map_space(1, 2, 2)).add_unknown(),
    );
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
    let set = Set::<Dyn>::universe(set_space(ctx, 1, 2));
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
    let map = Map::<Dyn, Dyn>::universe(map_space(ctx, 1, 2, 2));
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

#[cfg(panic = "unwind")]
fn checkpoint(scope: &isl::CancelScope<'_, '_>) {
    scope.checkpoint();
}

#[cfg(panic = "unwind")]
#[test]
fn cancellation_tokens_abort_and_unrelated_panics_are_distinct() {
    Context::with(|ctx| {
        let live = ctx.cancel_token();
        let user_error = ctx.try_with_cancellation(&live, |_| Err::<(), _>("user"));
        assert_eq!(user_error, Err(isl::ScopeError::User("user")));

        let panic = catch_unwind(AssertUnwindSafe(|| {
            let _ = ctx.with_cancellation(&live, |_| panic!("unrelated"));
        }));
        assert!(panic.is_err());
        assert!(ctx.with_cancellation(&live, |_| ctx.val(1)).is_ok());

        let outer = ctx.cancel_token();
        let inner = ctx.cancel_token();
        inner.cancel();
        let nested = ctx.with_cancellation(&outer, |_| {
            let inner_result = ctx.with_cancellation(&inner, checkpoint);
            assert_eq!(
                inner_result,
                Err(isl::Cancelled {
                    kind: CancelKind::TokenCancelled,
                })
            );
            ctx.val(2).to_i64()
        });
        assert_eq!(nested, Ok(Some(2)));
        assert!(ctx.with_cancellation(&outer, |_| ctx.val(3)).is_ok());

        let token = ctx.cancel_token();
        let worker = token.clone();
        std::thread::spawn(move || worker.cancel())
            .join()
            .expect("token thread");
        assert!(token.is_cancelled());
        let cancelled = ctx
            .with_cancellation(&token, checkpoint)
            .expect_err("sticky token is observed");
        assert_eq!(cancelled.kind, CancelKind::TokenCancelled);
    });

    let foreign = Context::with(|ctx| ctx.cancel_token());
    Context::with(|ctx| {
        let panic = catch_unwind(AssertUnwindSafe(|| {
            let _ = ctx.with_cancellation(&foreign, |_| ());
        }));
        assert!(panic.is_err());
    });

    Context::with(|aborted| {
        aborted.abort();
        assert!(aborted.is_aborted());
        let panic = catch_unwind(AssertUnwindSafe(|| aborted.val(0)));
        assert!(panic.is_err());
    });
}
