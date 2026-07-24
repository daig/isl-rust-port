use isl::{
    Aff, AstBuild, AstExpr, AstExprKind, AstNodeKind, AstOp, Context, Id, Map, PwAff,
    ScheduleConstraints, ScheduleNodeKind, Set, UnionAccessInfo, UnionMap, UnionSet,
};

#[test]
fn set_and_map_algebra_regressions() {
    let ctx = Context::new();

    let left: Set = ctx.parse("{ [i] : 0 <= i <= 4 }").unwrap();
    let right: Set = ctx.parse("{ [i] : 2 <= i <= 6 }").unwrap();
    let intersection: Set = ctx.parse("{ [i] : 2 <= i <= 4 }").unwrap();
    let union: Set = ctx.parse("{ [i] : 0 <= i <= 6 }").unwrap();
    let difference: Set = ctx.parse("{ [i] : 0 <= i < 2 }").unwrap();
    assert!(
        left.clone()
            .intersect(right.clone())
            .is_equal(&intersection)
    );
    assert!(left.clone().union(right.clone()).is_equal(&union));
    assert!(left.clone().subtract(right).is_equal(&difference));

    let lattice: Set = ctx.parse("{ [i, j] : j = 2 * i }").unwrap();
    let evens: Set = ctx.parse("{ [j] : j mod 2 = 0 }").unwrap();
    assert!(lattice.project_out_set(0..1).is_equal(&evens));

    let first: Map = ctx.parse("{ A[i] -> B[j] : j = i + 1 }").unwrap();
    let second: Map = ctx.parse("{ B[j] -> C[k] : k = 2 * j }").unwrap();
    let composed: Map = ctx.parse("{ A[i] -> C[k] : k = 2 * i + 2 }").unwrap();
    assert!(first.apply_range(second).is_equal(&composed));

    let relation: Map = ctx.parse("{ A[i] -> B[j] : j = i + 3 }").unwrap();
    let reversed: Map = ctx.parse("{ B[j] -> A[i] : i = j - 3 }").unwrap();
    assert!(relation.reverse().is_equal(&reversed));
}

#[test]
fn affine_and_piecewise_affine_regressions() {
    let ctx = Context::new();

    let affine: Aff = ctx.parse("{ [i] -> [2 * i + 3] }").unwrap();
    let offset: Aff = ctx.parse("{ [i] -> [i + 1] }").unwrap();
    let difference: Aff = ctx.parse("{ [i] -> [i + 2] }").unwrap();
    assert!(affine.clone().sub(offset.clone()).is_equal(&difference));

    let sum: Aff = ctx.parse("{ [i] -> [3 * i + 4] }").unwrap();
    assert!(affine.add(offset).is_equal(&sum));

    let half_shift: Aff = ctx.parse("{ [i] -> [(i + 1) / 2] }").unwrap();
    let split_half: Aff = ctx.parse("{ [i] -> [i / 2 + 1 / 2] }").unwrap();
    assert!(half_shift.is_equal(&split_half));

    let absolute: PwAff = ctx
        .parse("{ [i] -> [i] : i >= 0; [i] -> [-i] : i < 0 }")
        .unwrap();
    let one: PwAff = ctx.parse("{ [i] -> [1] }").unwrap();
    let plus_one: PwAff = ctx
        .parse("{ [i] -> [i + 1] : i >= 0; [i] -> [1 - i] : i < 0 }")
        .unwrap();
    assert!(absolute.clone().add(one.clone()).is_equal(&plus_one));

    let unit_points: Set = ctx.parse("{ [-1]; [1] }").unwrap();
    assert!(absolute.clone().eq_set(one).is_equal(&unit_points));

    let bounded: Set = ctx.parse("{ [i] : -3 <= i <= 2 }").unwrap();
    let restricted = absolute.intersect_domain(bounded.clone());
    assert!(restricted.domain().is_equal(&bounded));
    assert_eq!(restricted.min_val().to_i64(), Some(0));
    assert_eq!(restricted.max_val().to_i64(), Some(3));
}

#[test]
fn zero_dimensional_subtraction_handles_existential_locals() {
    let ctx = Context::new();
    let universe: Set = ctx.parse("{ [] }").unwrap();
    let existential: Set = ctx.parse("{ [] : exists e : 0 <= e <= 1 }").unwrap();
    assert!(universe.subtract(existential).is_empty());
}

#[test]
fn closure_and_lexicographic_optimization_regressions() {
    let ctx = Context::new();

    let candidates: Set = ctx
        .parse("{ [i, j] : 0 <= i <= 2 and 0 <= j <= 2 and i + j >= 2 }")
        .unwrap();
    let minimum: Set = ctx.parse("{ [0, 2] }").unwrap();
    let maximum: Set = ctx.parse("{ [2, 2] }").unwrap();
    assert!(candidates.clone().lexmin().is_equal(&minimum));
    assert!(candidates.lexmax().is_equal(&maximum));

    let choices: Map = ctx
        .parse("{ [i] -> [j] : 0 <= i <= 2 and i <= j <= 2 }")
        .unwrap();
    let choice_min: Map = ctx.parse("{ [0] -> [0]; [1] -> [1]; [2] -> [2] }").unwrap();
    let choice_max: Map = ctx.parse("{ [0] -> [2]; [1] -> [2]; [2] -> [2] }").unwrap();
    assert!(choices.clone().lexmin().is_equal(&choice_min));
    assert!(choices.lexmax().is_equal(&choice_max));

    let parity: Map = ctx
        .parse("{ S[] -> T[i] : 2 * floor(i / 2) = i and 0 <= i <= 9 }")
        .unwrap();
    let parity_maximum: Map = ctx.parse("{ S[] -> T[8] }").unwrap();
    assert!(parity.lexmax().is_equal(&parity_maximum));

    let shift: Map = ctx.parse("{ [i] -> [j] : j = i + 2 }").unwrap();
    let expected_shift_closure: Map = ctx
        .parse("{ [i] -> [j] : j > i and (j - i) mod 2 = 0 }")
        .unwrap();
    let (shift_closure, shift_exact) = shift.clone().transitive_closure();
    assert!(shift_exact);
    assert!(shift_closure.is_equal(&expected_shift_closure));

    let shift_six: Map = ctx.parse("{ [i] -> [j] : j = i + 6 }").unwrap();
    assert!(shift.power(3).is_equal(&shift_six));

    let successor: Map = ctx
        .parse("{ [i] -> [j] : 0 <= i <= 2 and 0 <= j <= 2 and j = i + 1 }")
        .unwrap();
    let expected_successor_closure: Map =
        ctx.parse("{ [0] -> [1]; [0] -> [2]; [1] -> [2] }").unwrap();
    let (successor_closure, successor_exact) = successor.transitive_closure();
    assert!(successor_exact);
    assert!(successor_closure.is_equal(&expected_successor_closure));
}

#[test]
fn flow_regressions() {
    let ctx = Context::new();

    let writes: UnionMap = ctx.parse("{ S[i] -> A[i] : 0 <= i < 4 }").unwrap();
    let reads: UnionMap = ctx.parse("{ T[i] -> A[i - 1] : 1 <= i < 4 }").unwrap();
    let schedule: UnionMap = ctx
        .parse("{ S[i] -> [2 * i]; T[i] -> [2 * i + 1] }")
        .unwrap();
    let flow = UnionAccessInfo::from_sink(reads)
        .set_must_source(writes)
        .set_schedule_map(schedule)
        .compute_flow();
    let expected: UnionMap = ctx
        .parse("{ S[i] -> T[j] : j = i + 1 and 0 <= i < 3 }")
        .unwrap();
    assert!(
        flow.must_dependence().is_equal(&expected),
        "actual: {}",
        flow.must_dependence()
    );
    assert!(flow.may_dependence().is_empty());
    assert!(flow.must_no_source().is_empty());

    let repeated_writes: UnionMap = ctx.parse("{ W[i] -> A[0] : 0 <= i <= 3 }").unwrap();
    let final_read: UnionMap = ctx.parse("{ R[] -> A[0] }").unwrap();
    let serial: UnionMap = ctx
        .parse("{ W[i] -> [i] : 0 <= i <= 3; R[] -> [4] }")
        .unwrap();
    let latest = UnionAccessInfo::from_sink(final_read)
        .set_must_source(repeated_writes)
        .set_schedule_map(serial)
        .compute_flow();
    let expected_latest: UnionMap = ctx.parse("{ W[3] -> R[] }").unwrap();
    assert!(latest.must_dependence().is_equal(&expected_latest));
    assert!(latest.may_dependence().is_empty());

    let source: UnionMap = ctx.parse("{ W[] -> A[0] }").unwrap();
    let kill: UnionMap = ctx.parse("{ K[] -> A[0] }").unwrap();
    let sink: UnionMap = ctx.parse("{ R[] -> A[0] }").unwrap();
    let order: UnionMap = ctx.parse("{ W[] -> [0]; K[] -> [1]; R[] -> [2] }").unwrap();
    let killed = UnionAccessInfo::from_sink(sink)
        .set_must_source(source)
        .set_kill(kill)
        .set_schedule_map(order)
        .compute_flow();
    assert!(killed.must_dependence().is_empty());
    assert!(!killed.must_no_source().is_empty());
}

#[test]
fn scheduling_regressions() {
    let ctx = Context::new();
    let domain: UnionSet = ctx
        .parse("{ S[i] : 0 <= i < 4; T[i] : 0 <= i < 4 }")
        .unwrap();
    let validity: UnionMap = ctx.parse("{ S[i] -> T[i] : 0 <= i < 4 }").unwrap();
    let schedule = ScheduleConstraints::on_domain(domain.clone())
        .set_validity(validity)
        .compute_schedule()
        .unwrap();

    assert!(schedule.domain().is_equal(&domain));
    assert_eq!(schedule.root().kind(), ScheduleNodeKind::Domain);
    let band = schedule.root().first_child();
    assert_eq!(band.kind(), ScheduleNodeKind::Band);
    assert_eq!(band.band_members(), 2);
    assert_eq!(band.clone().descendants().count(), 1);

    let expected_map: UnionMap = ctx
        .parse(
            "{ S[i] -> [0, i] : 0 <= i < 4; \
               T[i] -> [1, i] : 0 <= i < 4 }",
        )
        .unwrap();
    assert!(schedule.get_map().is_equal(&expected_map));

    let empty: UnionSet = ctx.parse("{}").unwrap();
    let empty_schedule = ScheduleConstraints::on_domain(empty.clone())
        .compute_schedule()
        .unwrap();
    assert!(empty_schedule.domain().is_equal(&empty));
}

#[test]
fn ast_generation_regressions() {
    let ctx = Context::new();

    let a = AstExpr::from_id(Id::new(&ctx, "A"));
    let b = AstExpr::from_id(Id::new(&ctx, "B"));
    let negated = -(a.clone() + b.clone());
    let equivalent = -(a + b);
    assert!(negated.is_equal(&equivalent));
    assert_eq!(negated.kind(), AstExprKind::Op);
    assert_eq!(negated.op(), Some(AstOp::Minus));
    assert_eq!(negated.argument_count(), 1);
    let sum = negated.argument(0).unwrap();
    assert_eq!(sum.op(), Some(AstOp::Add));
    assert_eq!(sum.argument_count(), 2);

    let domain: UnionSet = ctx
        .parse("[N] -> { S[i] : 0 <= i < N; T[i] : 0 <= i < N }")
        .unwrap();
    let schedule = ScheduleConstraints::on_domain(domain)
        .compute_schedule()
        .unwrap();
    let ast = AstBuild::new(&ctx).node_from_schedule(schedule);
    assert_eq!(ast.kind(), AstNodeKind::Block);
    assert_eq!(ast.children().len(), 2);
    assert!(
        ast.children().all(|node| node.kind() == AstNodeKind::If),
        "{ast}"
    );
    assert!(
        ast.descendants()
            .any(|node| node.kind() == AstNodeKind::For)
    );
    assert!(
        ast.descendants()
            .any(|node| node.kind() == AstNodeKind::User)
    );

    let ordered_domain: UnionSet = ctx.parse("{ S[]; T[] }").unwrap();
    let validity: UnionMap = ctx.parse("{ T[] -> S[] }").unwrap();
    let ordered_schedule = ScheduleConstraints::on_domain(ordered_domain)
        .set_validity(validity)
        .compute_schedule()
        .unwrap();
    let ordered_ast = AstBuild::new(&ctx).node_from_schedule(ordered_schedule);
    let users = ordered_ast
        .descendants()
        .filter(|node| node.kind() == AstNodeKind::User)
        .count();
    assert_eq!(users, 2);
}
