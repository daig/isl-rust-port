use super::{
    Aff, BasicMap, BasicSet, Constraint, Context, IdMap, LocalSpace, LocalSpaceDim as D, Map,
    MapDim, MapSpace, MultiId, MultiVal, Set, SetDim, SetSpace, Space, UnionMap, UnionSet, Val,
};

#[test]
fn scalar_left_preserves_operand_order_and_exceptions() {
    let ctx = Context::new();
    let v = ctx.val_fraction(3, 2);
    assert_eq!(1 + &v, ctx.val_fraction(5, 2));
    assert_eq!(10 - &v, ctx.val_fraction(17, 2));
    assert_eq!(3 * &v, ctx.val_fraction(9, 2));
    assert_eq!(6 / &v, ctx.val(4));
    assert_eq!(6_u128 / v, ctx.val(4));
    let nan: Val = 1_i32 + ctx.val_nan();
    assert!(nan.is_nan());
    assert!((10_i32 - &ctx.val_infty()).is_neg_infinity());
    assert!((3_i32 * &ctx.val_neg_infty()).is_neg_infinity());
    assert_eq!(6 / &ctx.val_neg_infty(), ctx.val(0));
    assert!((3_i32 * ctx.val_infty()).is_pos_infinity());
}

#[test]
fn vector_operators_reuse_unique_owners_and_preserve_borrows() {
    let ctx = Context::new();
    let a = ctx.int_vec([5, 2]);
    let b = ctx.int_vec([3, -4]);
    let sum = ctx.int_vec([8, -2]);
    let diff = ctx.int_vec([2, 6]);
    let owned = ctx.int_vec([5, 2]);
    let right = ctx.int_vec([3, -4]);
    crate::cow::reset_outer_allocations();
    assert!((owned - &b).is_equal(&diff));
    assert!((&a + right).is_equal(&sum));
    assert_eq!(crate::cow::outer_allocations(), 0);
    assert!((&a + &b).is_equal(&sum));
    assert!((a.clone() + &b).is_equal(&sum));
    assert!((&a - &b).is_equal(&diff));
    assert!((&a - b.clone()).is_equal(&diff));
    assert!((a.clone() - b.clone()).is_equal(&diff));
    assert!((-&a).is_equal(&ctx.int_vec([-5, -2])));
    assert!(a.is_equal(&ctx.int_vec([5, 2])));
    assert!(b.is_equal(&ctx.int_vec([3, -4])));
}

#[test]
fn borrowed_registry_tracks_tokens_independently_of_names() {
    let ctx = Context::new();
    let text = String::from("statement");
    let mut ids = IdMap::default();
    let first = ids.bind(&ctx, "S", text.as_str());
    let second = ids.bind_anonymous(&ctx, &text[1..]);
    let alias = ctx.id_with_token("alias", first.token().unwrap());
    assert_eq!(ids.get(&alias), Some(&"statement"));
    assert_eq!(ids.get(&ctx.id("S")), None);
    *ids.get_mut(&first).unwrap() = "changed";
    assert_eq!(ids.insert_for_id(&alias, "new"), Some("changed"));
    assert!(ids.contains(&second));
    assert_eq!(ids.remove(&second), Some("tatement"));
    assert_eq!(ids.len(), 1);
    let token = ids.insert_token("extra");
    assert_eq!(ids.get_by_token(token), Some(&"extra"));
    ids.clear();
    assert!(ids.is_empty());
}

#[test]
fn typed_spaces_keep_result_metadata() {
    let ctx = Context::new();
    let set = ctx
        .set_space(0, 0)
        .add_params(1)
        .set_param_name(0, "p")
        .add_set_dims(1)
        .set_dim_name(SetDim::Set, 0, "i")
        .set_tuple_name("S");
    assert_eq!((set.n_param(), set.n_set()), (1, 1));
    let map = ctx
        .map_space(0, 0, 0)
        .add_params(1)
        .set_param_id(0, ctx.id("p"))
        .add_domain_dims(1)
        .add_range_dims(2)
        .set_domain_tuple_name("S")
        .set_range_tuple_name("T")
        .set_dim_name(MapDim::In, 0, "i");
    assert_eq!(map.clone().reverse().range(), set);
    assert_eq!(MapSpace::try_from(Space::from(map.clone())).unwrap(), map);
    assert_eq!(
        SetSpace::try_from(Space::from(map.clone())).unwrap_err(),
        *map.as_ref()
    );
    assert_eq!(
        MultiVal::new(set.clone(), vec![ctx.val(1)])
            .from_range()
            .set_space(),
        set
    );
    assert_eq!(
        MultiId::new(set.clone(), vec![ctx.id("x")])
            .from_range()
            .set_space(),
        set
    );
    let mut sets = UnionSet::empty(ctx.params_space(0));
    sets.extend([Set::universe(set)]);
    let mut maps = UnionMap::empty(ctx.params_space(0));
    maps.extend([Map::universe(map)]);
    assert_eq!((sets.len(), maps.len()), (1, 1));
}

#[test]
fn affine_constraints_keep_divisions_and_drop_positive_denominator() {
    let ctx = Context::new();
    let local = LocalSpace::from(ctx.set_space(1, 1)).add_division(2, ctx.int_vec([0, 0, 1]));
    let aff = Aff::from_coefficients(local.clone(), -3, ctx.int_vec([1, -2, 3, -4]));
    let equality = Constraint::equality_from_aff(&aff);
    let inequality = Constraint::inequality_from_aff(aff);
    assert!(equality.is_equality() && inequality.is_inequality());
    let zero = Constraint::equality_zero(local.clone());
    let sparse = zero
        .clone()
        .set_constant(-1)
        .set_coefficient(D::Param, 0, 2)
        .set_coefficient(D::Set, 0, -3)
        .set_coefficient(D::Div, 0, 4);
    assert_eq!(zero.constant(), ctx.val(0));
    assert_eq!(sparse.coefficient(D::Div, 0), ctx.val(4));
    assert!(sparse.plain_is_equal(&equality));
    for c in [equality, inequality] {
        let expected = Constraint::new(local.clone(), c.kind(), ctx.int_vec([-1, 2, -3, 4]));
        let basic = BasicSet::from_constraint(c);
        assert!(basic.plain_is_equal(&BasicSet::from_constraints(local.clone(), vec![expected])));
    }
}

#[test]
fn sparse_map_constraint_uses_distinct_input_and_output_columns() {
    let ctx = Context::new();
    let map = ctx.map_space(1, 2, 1);
    let c = Constraint::inequality_zero(map.clone())
        .set_constant(ctx.val(9))
        .set_coefficient(D::Param, 0, -2)
        .set_coefficient(D::In, 1, 3)
        .set_coefficient(D::Out, 0, -5);
    assert_eq!(c.coefficient(D::In, 0), ctx.val(0));
    let local = LocalSpace::from(map.clone());
    let row = Constraint::inequality(local.clone(), ctx.int_vec([9, -2, 0, 3, -5]));
    let basic = BasicMap::from_constraint(c);
    assert_eq!(basic.map_space(), map);
    assert!(basic.plain_is_equal(&BasicMap::from_constraints(local, vec![row])));
}

#[test]
fn constraint_preconditions_reject_invalid_inputs() {
    let ctx = Context::new();
    let set = ctx.set_space(0, 1);
    let c = Constraint::equality_zero(set.clone());
    let rejects =
        |f: &dyn Fn()| assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err());
    rejects(&|| {
        let _ = c.coefficient(D::In, 0);
    });
    rejects(&|| {
        let _ = c.clone().set_coefficient(D::Set, 1, 2);
    });
    rejects(&|| {
        let _ = c.clone().set_constant(ctx.val_fraction(1, 2));
    });
    rejects(&|| {
        let _ = c.clone().set_constant(Context::new().val(1));
    });
    rejects(&|| {
        let _ = BasicMap::from_constraint(c.clone());
    });
    rejects(&|| {
        let _ = BasicSet::from_constraint(Constraint::equality_zero(ctx.map_space(0, 1, 1)));
    });
    rejects(&|| {
        let _ = Constraint::equality_from_aff(Aff::nan_on_domain(set.clone().into()));
    });
    rejects(&|| {
        let _ = ctx.int_vec([1]) - ctx.int_vec([1, 2]);
    });
    rejects(&|| {
        let _ = &ctx.int_vec([1]) + Context::new().int_vec([1]);
    });
}

#[cfg(feature = "polynomial")]
#[test]
fn polynomial_unions_extend_by_inserting_pieces() {
    use super::{
        FoldKind, PwQPolynomial, PwQPolynomialFold, QPolynomial, UnionPwQPolynomial,
        UnionPwQPolynomialFold,
    };
    static_assertions::assert_not_impl_any!(UnionPwQPolynomial: std::ops::Add<PwQPolynomial>);
    static_assertions::assert_not_impl_any!(UnionPwQPolynomialFold: std::ops::Add<PwQPolynomialFold>);
    let ctx = Context::new();
    let pieces = ["S", "T"].map(|name| {
        let local = ctx.set_space(0, 1).set_tuple_name(name).into();
        PwQPolynomial::from_qpolynomial(QPolynomial::constant(local, ctx.val(3)))
    });
    let mut union = UnionPwQPolynomial::empty(ctx.params_space(0));
    union.extend(pieces.clone());
    assert_eq!(union.len(), 2);
    let mut folds = UnionPwQPolynomialFold::empty(FoldKind::Min, ctx.params_space(0));
    folds.extend(pieces.map(|piece| PwQPolynomialFold::from_pw_qpolynomial(FoldKind::Min, piece)));
    assert_eq!(folds.len(), 2);
}
