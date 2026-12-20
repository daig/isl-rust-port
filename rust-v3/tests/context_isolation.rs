use isl::{
    Aff, AstBuild, AstExpr, AstNode, AstOp, BasicMap, BasicSet, Constraint, Context, IdArg,
    LocalSpace, Map, MapSpace, MultiAff, MultiId, MultiPwAff, MultiUnionPwAff, MultiVal, Point,
    PwAff, PwMultiAff, Schedule, ScheduleConstraints, ScheduleConstraintsData, Set, SetDim,
    SetSpace, SpaceDim, SpaceTuple, UnionAccessInfo, UnionAccessInfoData, UnionMap, UnionPwAff,
    UnionPwMultiAff, UnionSet,
};

fn set_space(ctx: &Context, dims: usize) -> SetSpace {
    ctx.set_space(0, dims)
}

fn map_space(ctx: &Context) -> MapSpace {
    ctx.map_space(0, 1, 1)
}

fn local_space(ctx: &Context) -> LocalSpace {
    LocalSpace::from(ctx.set_space(0, 1))
}

fn universe(ctx: &Context, dims: usize) -> Set {
    Set::universe(set_space(ctx, dims))
}

fn union_set(ctx: &Context) -> UnionSet {
    UnionSet::empty(ctx.params_space(0))
}

fn union_map(ctx: &Context) -> UnionMap {
    UnionMap::empty(ctx.params_space(0))
}

fn schedule(ctx: &Context) -> Schedule {
    Schedule::from_domain(union_set(ctx))
}

fn expr(ctx: &Context) -> AstExpr {
    AstExpr::integer(ctx.val(1))
}

fn node(ctx: &Context) -> AstNode {
    AstNode::user(expr(ctx))
}

macro_rules! rejects_foreign {
    ($($(#[$attr:meta])* fn $name:ident($left:ident, $right:ident) $body:block)*) => {
        $(
            $(#[$attr])*
            #[test]
            #[should_panic(expected = "different contexts")]
            fn $name() {
                let $left = &Context::new();
                let $right = &Context::new();
                $body
            }
        )*
    };
}

rejects_foreign! {
    fn mix_val_arithmetic(left, right) {
        let _ = left.val(1) + right.val(2);
    }

    fn foreign_val_conversion(left, right) {
        let _ = left.val(right.val(1));
    }

    fn foreign_borrowed_val_conversion(left, right) {
        let foreign = right.val(1);
        let _ = <&isl::Val as isl::IntoVal>::into_val(&foreign, left);
    }

    fn mix_val_min(left, right) {
        let _ = left.val_nan().min(right.val(1));
    }

    fn mix_val_gcd(left, right) {
        let _ = left.val(1).gcd(right.val(1));
    }

    fn foreign_id_conversion(left, right) {
        let _ = left.params_space(1).set_dim_id(SpaceDim::Param, 0, IdArg::Id(right.id("p")));
    }

    fn mix_id_space(left, right) {
        let _ = left.set_space(0, 1).into_space().set_tuple_id(SpaceTuple::Set, right.id("S"));
    }

    fn mix_spaces(left, right) {
        let _ = MapSpace::from_domain_and_range(set_space(left, 1), set_space(right, 1));
    }

    fn mix_space_alignment(left, right) {
        let _ = left.params_space(0).align_params(&right.params_space(0));
    }

    fn mix_local_space_intersection(left, right) {
        let _ = local_space(left).intersect(local_space(right));
    }

    fn mix_low_level(left, right) {
        let _ = Constraint::equality(local_space(left), right.int_vec([0, 1]));
    }

    fn mix_vector_matrix(left, right) {
        let _ = left.int_vec([1]).mul_matrix(right.int_mat(vec![vec![2]]));
    }

    fn mix_matrix_concat(left, right) {
        let _ = left.int_mat(vec![]).concat_rows(right.int_mat(vec![]));
    }

    fn mix_matrix_solve(left, right) {
        let _ = left.int_mat(vec![vec![0]]).solve_matrix(right.int_mat(vec![vec![1]]));
    }

    fn mix_matrix_element(left, right) {
        let _ = left.int_mat(vec![vec![1]]).set_element(0, 0, right.val(3));
    }

    fn mix_affine(left, right) {
        let _ = MultiAff::new(map_space(left), vec![Aff::zero_on_domain(local_space(right))]);
    }

    fn mix_multi_value_splice(left, right) {
        let _ = MultiVal::zero(set_space(left, 1)).range_splice(0, MultiVal::zero(set_space(right, 1)));
    }

    fn mix_multi_id_element(left, right) {
        let _ = MultiId::new(set_space(left, 1), vec![left.id("i")]).set_at(0, right.id("i"));
    }

    fn mix_basic_relation(left, right) {
        let basic = BasicSet::universe(set_space(left, 1));
        let foreign = Constraint::equality(local_space(right), right.int_vec([0, 1]));
        let _ = basic.add_constraint(foreign);
    }

    fn mix_relation(left, right) {
        let _ = universe(left, 1).plain_is_equal(universe(right, 1));
    }

    fn mix_map_disjunct(left, right) {
        let _ = Map::empty(map_space(left)).add_basic_map(BasicMap::universe(map_space(right)));
    }

    fn mix_point_coordinate(left, right) {
        let point = Point::new(set_space(left, 1), 1, left.int_vec([0]));
        let _ = point.set_coordinate(SetDim::Set, 0, right.val(1));
    }

    fn mix_union(left, right) {
        let _ = union_set(left).add_set(universe(right, 1));
    }

    fn mix_empty_union_member(left, right) {
        let _ = union_set(left).add_set(Set::empty(set_space(right, 1)));
    }

    fn mix_union_pw_aff(left, right) {
        let _ = UnionPwAff::empty(left.params_space(0)).add_pw_aff(PwAff::empty(set_space(right, 1)));
    }

    fn mix_union_pw_multi_aff(left, right) {
        let _ = UnionPwMultiAff::empty(left.params_space(0))
            .add_pw_multi_aff(PwMultiAff::empty(map_space(right), None));
    }

    fn mix_pw_multi_aff_empty_domain(left, right) {
        let _ = PwMultiAff::empty(map_space(left), Some(universe(right, 1)));
    }

    fn mix_pw_aff_range_id(left, right) {
        let _ = PwAff::empty(set_space(left, 1)).set_range_tuple_id(right.id("range"));
    }

    fn mix_multi_pw_aff(left, right) {
        let _ = MultiPwAff::new(map_space(left), vec![PwAff::empty(set_space(right, 1))], None);
    }

    fn mix_multi_union_pw_aff(left, right) {
        let _ = MultiUnionPwAff::new(set_space(left, 0), vec![], Some(union_set(right)));
    }

    fn mix_schedule(left, right) {
        let _ = schedule(left).root().child(0).insert_mark(right.id("mark")).unwrap();
    }

    fn mix_schedule_sequence(left, right) {
        let _ = schedule(left).root().child(0).insert_sequence([union_set(left), union_set(right)]).unwrap();
    }

    fn mix_schedule_replacement(left, right) {
        let _ = schedule(left).root().child(0).replace_with(&schedule(right).root().child(0));
    }

    fn mix_schedule_band_options(left, right) {
        let _ = schedule(left).root().child(0).band_set_ast_build_options(union_set(right));
    }

    fn mix_schedule_constraints(left, right) {
        let _ = ScheduleConstraints::new(ScheduleConstraintsData {
            proximity: union_map(right),
            ..ScheduleConstraintsData::on_domain(union_set(left))
        });
    }

    fn mix_ast(left, right) {
        let _ = AstExpr::operation(AstOp::Add, vec![expr(left), expr(right)]);
    }

    fn mix_ast_block(left, right) {
        let _ = left.ast_block(vec![node(right)]);
    }

    fn mix_ast_else(left, right) {
        let _ = AstNode::if_node(expr(left), node(left), Some(node(right)));
    }

    fn mix_ast_annotation(left, right) {
        let _ = node(left).set_annotation(Some(right.id("mark")));
    }

    fn mix_ast_build_context(left, right) {
        let _ = AstBuild::from_context(universe(left, 1)).set_context(universe(right, 1));
    }

    fn mix_ast_build_options(left, right) {
        let _ = AstBuild::from_context(universe(left, 1)).set_options(union_map(right));
    }

    fn mix_flow(left, right) {
        let _ = UnionAccessInfo::from_sink(union_map(left)).set_must_source(union_map(right));
    }

    fn mix_flow_constructor(left, right) {
        let _ = UnionAccessInfo::new(UnionAccessInfoData {
            kill: union_map(right),
            ..UnionAccessInfoData::from_sink(union_map(left))
        });
    }

    #[cfg(feature = "polynomial")]
    fn mix_polynomial(left, right) {
        let _ = isl::QPolynomial::constant(local_space(left), right.val(1));
    }

    #[cfg(feature = "polynomial")]
    fn mix_polynomial_fold(left, right) {
        let fold = isl::QPolynomialFold::empty(isl::FoldKind::Min, set_space(left, 1));
        let _ = fold.add_piece(isl::QPolynomial::constant(local_space(right), right.val(1)));
    }

    #[cfg(feature = "polynomial")]
    fn mix_polynomial_union(left, right) {
        let _ = isl::UnionPwQPolynomial::empty(left.params_space(0))
            .add_piece(isl::PwQPolynomial::empty(set_space(right, 1)));
    }
}

rejects_foreign! {
    fn piecewise_alignment_rejects_foreign_model(left, right) {
        let _ = PwAff::from_aff(Aff::zero_on_domain(local_space(left)))
            .align_params(&right.params_space(0));
    }

    fn piecewise_multi_alignment_rejects_foreign_model(left, right) {
        let _ = PwMultiAff::empty(map_space(left), None).align_params(&right.params_space(0));
    }

    fn multi_aff_alignment_rejects_foreign_model(left, right) {
        let _ = MultiAff::new(map_space(left), vec![Aff::zero_on_domain(local_space(left))])
            .align_params(&right.params_space(0));
    }

    fn multi_pw_aff_alignment_rejects_foreign_model(left, right) {
        let value = PwAff::from_aff(Aff::zero_on_domain(local_space(left)));
        let _ = MultiPwAff::new(map_space(left), vec![value], None)
            .align_params(&right.params_space(0));
    }

    fn multi_union_alignment_rejects_foreign_model(left, right) {
        let part = UnionPwAff::empty(left.params_space(0));
        let _ = MultiUnionPwAff::new(set_space(left, 1), vec![part], None)
            .align_params(&right.params_space(0));
    }

    fn multi_union_equality_rejects_foreign_multi(left, right) {
        let build = |ctx: &Context| {
            MultiUnionPwAff::new(set_space(ctx, 1), vec![UnionPwAff::empty(ctx.params_space(0))], None)
        };
        let _ = build(left).plain_is_equal(&build(right));
    }

    fn union_set_alignment_rejects_foreign_model(left, right) {
        let _ = union_set(left).align_params(&right.params_space(0));
    }

    fn union_map_alignment_rejects_foreign_model(left, right) {
        let _ = union_map(left).align_params(&right.params_space(0));
    }

    fn union_pw_aff_alignment_rejects_foreign_model(left, right) {
        let _ = UnionPwAff::empty(left.params_space(0)).align_params(&right.params_space(0));
    }

    fn grouped_union_alignment_rejects_foreign_model(left, right) {
        let _ = UnionPwMultiAff::empty(left.params_space(0)).align_params(&right.params_space(0));
    }

    #[cfg(feature = "polynomial")]
    fn pw_polynomial_alignment_rejects_foreign_model(left, right) {
        let _ = isl::PwQPolynomial::empty(set_space(left, 1)).align_params(&right.params_space(0));
    }

    #[cfg(feature = "polynomial")]
    fn pw_fold_alignment_rejects_foreign_model(left, right) {
        let _ = isl::PwQPolynomialFold::empty(isl::FoldKind::Max, set_space(left, 1))
            .align_params(&right.params_space(0));
    }

    #[cfg(feature = "polynomial")]
    fn union_polynomial_alignment_rejects_foreign_model(left, right) {
        let _ = isl::UnionPwQPolynomial::empty(left.params_space(0))
            .align_params(&right.params_space(0));
    }

    #[cfg(feature = "polynomial")]
    fn union_fold_alignment_rejects_foreign_model(left, right) {
        let _ = isl::UnionPwQPolynomialFold::empty(isl::FoldKind::Max, left.params_space(0))
            .align_params(&right.params_space(0));
    }
}

rejects_foreign! {
    fn integer_intersection_checks_context_before_cancellation(left, right) {
        let a = universe(left, 1);
        let b = universe(right, 1);
        left.cancel_token().cancel();
        let _ = a.intersect(b);
    }

    fn integer_composition_checks_context_before_quota(left, right) {
        let a = Map::universe(map_space(left));
        let b = Map::universe(map_space(right));
        let _ = left.with_max_operations(1, |ctx| {
            ctx.check()?;
            a.apply_range(b)
        });
    }

    fn integer_objective_checks_context_before_quota(left, right) {
        let set = universe(left, 1);
        let objective = Aff::zero_on_domain(local_space(right));
        let _ = left.with_max_operations(1, |ctx| {
            ctx.check()?;
            set.min_val(&objective)
        });
    }

    fn piecewise_preimage_checks_context_before_cancellation(left, right) {
        let map = Map::universe(map_space(left));
        let affine = MultiAff::new(map_space(right), vec![Aff::zero_on_domain(local_space(right))]);
        let affine = PwMultiAff::from_multi_aff(affine);
        left.cancel_token().cancel();
        let _ = map.preimage_domain_pw_multi_aff(affine);
    }
}

rejects_foreign! {
    fn stage2d_subtract_asserts_context_before_cancellation(left, right) {
        let a = universe(left, 1);
        let b = universe(right, 1);
        left.cancel_token().cancel();
        let _ = a.subtract(b);
    }

    fn stage2d_partial_lexopt_asserts_context_before_quota(left, right) {
        let a = BasicMap::universe(map_space(left));
        let b = BasicSet::universe(set_space(right, 1));
        left.set_max_operations(1);
        let _ = left.check();
        let _ = a.partial_lexmin(b);
    }

    fn stage2d_subset_asserts_context_before_cancellation(left, right) {
        let a = universe(left, 1);
        let b = universe(right, 1);
        left.cancel_token().cancel();
        let _ = a.is_subset(&b);
    }

    fn stage2d_equality_asserts_context_before_quota(left, right) {
        let a = Map::universe(map_space(left));
        let b = Map::universe(map_space(right));
        left.set_max_operations(1);
        let _ = left.check();
        let _ = a.is_equal(&b);
    }

    fn stage2d_disjoint_asserts_context_before_cancellation(left, right) {
        let a = universe(left, 1);
        let b = universe(right, 1);
        left.cancel_token().cancel();
        let _ = a.is_disjoint_from(&b);
    }

    fn stage2d_basic_is_disjoint_asserts_context_before_cancellation(left, right) {
        let a = BasicSet::universe(set_space(left, 1));
        let b = BasicSet::universe(set_space(right, 1));
        left.cancel_token().cancel();
        let _ = a.is_disjoint(&b);
    }

    fn stage2d_pw_equality_asserts_context_before_cancellation(left, right) {
        let make = |ctx| PwMultiAff::from_multi_aff(MultiAff::new(map_space(ctx),
            vec![Aff::zero_on_domain(local_space(ctx))]));
        let a = make(left);
        let b = make(right);
        left.cancel_token().cancel();
        let _ = a.is_equal(&b);
    }
}

fn exhaust_quota(ctx: &Context) {
    ctx.reset_operations();
    ctx.set_max_operations(1);
    ctx.check().unwrap();
}

rejects_foreign! {
    fn stage2e_gist_checks_context_before_cancellation(left, right) {
        let a = universe(left, 1);
        let b = universe(right, 1);
        left.cancel_token().cancel();
        let _ = a.gist(b);
    }

    fn stage2e_plain_hull_checks_context_before_quota(left, right) {
        let a = BasicSet::universe(set_space(left, 1));
        let b = BasicSet::universe(set_space(right, 1));
        exhaust_quota(left);
        let _ = a.plain_unshifted_simple_hull(b);
    }

    fn stage2e_list_hull_checks_all_contexts_before_cancellation(left, right) {
        let a = universe(left, 1);
        let b = universe(right, 1);
        left.cancel_token().cancel();
        let _ = a.clone().unshifted_simple_hull_from_set_list(&[a, b]);
    }

    fn stage2e_affine_add_checks_context_before_quota(left, right) {
        let a = Aff::zero_on_domain(local_space(left));
        let b = Aff::zero_on_domain(local_space(right));
        exhaust_quota(left);
        let _ = a.add(b);
    }

    fn stage2e_affine_gist_checks_context_before_cancellation(left, right) {
        let a = Aff::zero_on_domain(local_space(left));
        let b = universe(right, 1);
        left.cancel_token().cancel();
        let _ = a.gist(b);
    }

    fn stage2e_piecewise_union_add_checks_context_before_quota(left, right) {
        let a = PwAff::from_aff(Aff::zero_on_domain(local_space(left)));
        let b = PwAff::from_aff(Aff::zero_on_domain(local_space(right)));
        exhaust_quota(left);
        let _ = a.union_add(b);
    }

    fn stage2e_union_gist_checks_context_before_quota(left, right) {
        let a = union_set(left);
        let b = union_set(right);
        exhaust_quota(left);
        let _ = a.gist(b);
    }

    fn stage2e_union_apply_checks_context_before_cancellation(left, right) {
        let a = union_map(left);
        let b = union_map(right);
        left.cancel_token().cancel();
        let _ = a.apply_range(b);
    }

    fn stage2e_union_subset_checks_context_before_quota(left, right) {
        let a = union_map(left);
        let b = union_map(right);
        exhaust_quota(left);
        let _ = a.is_subset(&b);
    }

    fn stage2e_union_min_checks_context_before_cancellation(left, right) {
        let a = union_set(left);
        let b = MultiUnionPwAff::zero(set_space(right, 0));
        left.cancel_token().cancel();
        let _ = a.min_multi_union_pw_aff(&b);
    }

    fn stage2e_multi_piecewise_preimage_checks_context_before_quota(left, right) {
        let a = universe(left, 1);
        let b = MultiPwAff::identity(map_space(right));
        exhaust_quota(left);
        let _ = a.preimage_multi_pw_aff(b);
    }

    fn stage2e_add_pw_aff_checks_context_before_cancellation(left, right) {
        let a = UnionPwAff::empty(left.params_space(0));
        let b = PwAff::from_aff(Aff::zero_on_domain(local_space(right)));
        left.cancel_token().cancel();
        let _ = a.add_pw_aff(b);
    }

    fn stage2e_add_pw_multi_aff_checks_context_before_quota(left, right) {
        let a = UnionPwMultiAff::empty(left.params_space(0));
        let b = PwMultiAff::identity(map_space(right));
        exhaust_quota(left);
        let _ = a.add_pw_multi_aff(b);
    }
}

macro_rules! foreign_stage3a_lifting {
    ($cancel:ident, $quota:ident, $constructor:expr, $lift:path) => {
        rejects_foreign! {
            fn $cancel(left, right) {
                let domain = union_set(left);
                let value = ($constructor)(right);
                left.cancel_token().cancel();
                let _ = $lift(domain, value);
            }

            fn $quota(left, right) {
                let domain = union_set(left);
                let value = ($constructor)(right);
                exhaust_quota(left);
                let _ = $lift(domain, value);
            }
        }
    };
}

foreign_stage3a_lifting!(
    stage3a_pw_aff_checks_context_before_cancellation,
    stage3a_pw_aff_checks_context_before_quota,
    |ctx: &Context| PwAff::from_aff(Aff::zero_on_domain(LocalSpace::from(ctx.params_space(0)))),
    UnionPwAff::pw_aff_on_domain
);

foreign_stage3a_lifting!(
    stage3a_multi_val_checks_context_before_cancellation,
    stage3a_multi_val_checks_context_before_quota,
    |ctx: &Context| MultiVal::zero(set_space(ctx, 1)),
    MultiUnionPwAff::multi_val_on_domain
);

foreign_stage3a_lifting!(
    stage3a_multi_aff_checks_context_before_cancellation,
    stage3a_multi_aff_checks_context_before_quota,
    |ctx: &Context| MultiAff::zero(ctx.set_space(0, 1).into_space()),
    MultiUnionPwAff::multi_aff_on_domain
);

foreign_stage3a_lifting!(
    stage3a_pw_multi_aff_checks_context_before_cancellation,
    stage3a_pw_multi_aff_checks_context_before_quota,
    |ctx: &Context| PwMultiAff::from_multi_aff(MultiAff::zero(ctx.set_space(0, 1).into_space())),
    MultiUnionPwAff::pw_multi_aff_on_domain
);

rejects_foreign! {
    fn stage4b_union_flow_context_precedes_cancellation(left, right) {
        let sink = union_map(left);
        left.cancel_token().cancel();
        let _ = sink.compute_flow(union_map(left), union_map(left), union_map(right));
    }

    fn stage4b_union_access_context_precedes_cancellation(left, right) {
        let sink = UnionAccessInfo::from_sink(union_map(left));
        left.cancel_token().cancel();
        let _ = sink.set_kill(union_map(right));
    }

    fn stage4b_access_source_context_precedes_quota(left, right) {
        let sink = isl::AccessInfo::new(Map::universe(map_space(left)), (), |(), ()| 0);
        let source = Map::universe(map_space(right));
        let _ = left.with_max_operations(1, |ctx| {
            ctx.check()?;
            isl::LimitResult::Ok(sink.add_source(source, true, ()))
        });
    }

    fn stage4b_restriction_context_precedes_cancellation(left, right) {
        let zero = left.map_space(0, 0, 0);
        let token = left.cancel_token();
        let foreign = universe(right, 0);
        let input = isl::AccessInfo::new(Map::universe(zero.clone()), 1, |a, b| usize::from(a < b))
            .add_source(Map::universe(zero), true, 0)
            .set_restrict(move |_, _, _, _| {
                token.cancel();
                Ok(isl::AccessRestriction::output(foreign.clone()))
            });
        drop(input.compute_flow());
    }

    fn stage4b_schedule_position_context_precedes_cancellation(left, right) {
        let first = schedule(left).root();
        let second = schedule(right).root();
        left.cancel_token().cancel();
        let _ = first.same_position(&second);
    }
}

#[test]
fn stage4b_flow_and_schedule_operations_honor_limits() {
    use isl::{AccessInfo, LimitResult, ScheduleError};

    fn check_limits(ctx: &Context, mut run: impl FnMut() -> LimitResult<()>) {
        for max_operations in [1, 7] {
            assert_eq!(
                ctx.with_max_operations(max_operations, |_| run()),
                Err(isl::LimitError::QuotaExceeded { max_operations })
            );
        }
        ctx.cancel_token().cancel();
        assert_eq!(run(), Err(isl::LimitError::Aborted));
        ctx.resume();
        run().unwrap();
    }

    let ctx = Context::new();
    let zero = ctx.map_space(0, 0, 0);
    let access = Map::universe(zero);
    let accesses = UnionMap::from_map(access.clone());
    let tree = Schedule::from_domain(accesses.clone().domain().unwrap());
    let sources = accesses.clone();
    let union = UnionAccessInfo::from_sink(accesses.clone())
        .set_must_source(sources.clone())
        .set_schedule(tree.clone());
    check_limits(&ctx, || union.clone().compute_flow().map(drop));
    check_limits(&ctx, || {
        accesses
            .clone()
            .compute_flow(sources.clone(), union_map(&ctx), accesses.clone())
            .map(drop)
    });
    check_limits(&ctx, || {
        AccessInfo::new(access.clone(), 1, |first, second| {
            usize::from(first < second)
        })
        .add_source(access.clone(), true, 0)
        .compute_flow()
        .map(drop)
    });

    let leaf = tree
        .root()
        .child(0)
        .insert_mark(ctx.id("test"))
        .unwrap()
        .child(0);
    for query in [
        |n: &isl::ScheduleNode| n.prefix_schedule_multi_union_pw_aff().map(drop),
        |n: &isl::ScheduleNode| n.prefix_schedule_union_pw_multi_aff().map(drop),
        |n: &isl::ScheduleNode| n.prefix_schedule_union_map().map(drop),
        |n: &isl::ScheduleNode| n.prefix_schedule_relation().map(drop),
        |n: &isl::ScheduleNode| n.domain().map(drop),
        |n: &isl::ScheduleNode| n.universe_domain().map(drop),
        |n: &isl::ScheduleNode| {
            n.schedule()
                .try_walk_top_down::<(), ScheduleError>(|_| {
                    Ok(std::ops::ControlFlow::Continue(isl::Walk::Descend))
                })
                .map(drop)
        },
    ] {
        assert_eq!(
            ctx.with_max_operations(1, |_| query(&leaf)),
            Err(ScheduleError::Limit(isl::LimitError::QuotaExceeded {
                max_operations: 1
            }))
        );
        ctx.cancel_token().cancel();
        assert_eq!(
            query(&leaf),
            Err(ScheduleError::Limit(isl::LimitError::Aborted))
        );
        ctx.resume();
        query(&leaf).unwrap();
    }
    let root = leaf.schedule().root();
    let token = ctx.cancel_token();
    assert_eq!(
        root.try_walk_top_down::<(), ScheduleError>(|_| {
            token.cancel();
            Ok(std::ops::ControlFlow::Continue(isl::Walk::Descend))
        }),
        Err(ScheduleError::Limit(isl::LimitError::Aborted))
    );
    ctx.resume();
    let stop = ScheduleError::DomainRootRequired;
    assert_eq!(
        root.try_walk_top_down::<(), ScheduleError>(|_| Err(stop.clone())),
        Err(stop)
    );
}
