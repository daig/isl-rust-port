use isl::{Aff, Context, Map, MultiAff, MultiUnionPwAff, PwAff, PwMultiAff, Set};

fn main() {
    let ctx = Context::new();
    let a: Set = ctx.parse("[n] -> { A[i] : 0 <= i < n }").unwrap();
    let b: Set = ctx.parse("[n] -> { A[j] : 2 <= j < n }").unwrap();
    let intersection = a.clone().intersect(b.clone());
    assert!(!intersection.is_empty());
    assert!(intersection.is_subset(&a));
    assert!(a.clone().union(b).is_equal(&a));
    let redundant: Set = ctx
        .parse("[n] -> { A[i] : 0 <= i and 0 <= i and i < n and i <= n }")
        .unwrap();
    assert!(redundant.coalesce().is_equal(&a));
    let context: Set = ctx.parse("[n] -> { A[i] : i >= 0 }").unwrap();
    let constrained: Set = ctx.parse("[n] -> { A[i] : i >= 0 and i < n }").unwrap();
    let gist = constrained.clone().gist(&context);
    assert!(
        gist.intersect(context.clone())
            .is_equal(&constrained.intersect(context))
    );
    let lattice: Set = ctx.parse("{ [i, j] : j = 2 * i }").unwrap();
    let projected = lattice.project_out_set(0..1);
    let even: Set = ctx.parse("{ [j] : j mod 2 = 0 }").unwrap();
    assert!(projected.is_equal(&even));
    let collapsed: Set = ctx.parse("{ [i, j, k] : i = j and j = k }").unwrap();
    let scalar = collapsed.project_out_set(0..2);
    let universe: Set = ctx.parse("{ [k] }").unwrap();
    assert!(scalar.is_equal(&universe));
    let finite: Set = ctx
        .parse("{ [i, j] : -1 <= i <= 2 and 0 <= j < 2 and (i + j) mod 2 = 0 }")
        .unwrap();
    assert_eq!(finite.count().to_i64(), Some(4));
    let sample = finite.sample_point().unwrap();
    assert_eq!(sample.coordinates().len(), 2);
    let fixed_box = finite.simple_fixed_box_hull().unwrap();
    assert_eq!(fixed_box.offset[0].to_i64(), Some(-1));
    assert_eq!(fixed_box.size[0].to_i64(), Some(4));
    let point_count = ctx
        .with_max_operations(16, |scope| finite.points(scope).count())
        .unwrap();
    assert_eq!(point_count, 4);
    let hull: Set = ctx
        .parse("{ [i, j] : 0 <= j <= 1 and 0 <= i + j <= 2 }")
        .unwrap();
    assert!(finite.clone().convex_hull().to_set().is_equal(&hull));
    let diagonal: Set = ctx.parse("{ [i, j] : i = j and i >= 0 }").unwrap();
    let diagonal_line: Set = ctx.parse("{ [i, j] : i = j }").unwrap();
    assert!(diagonal.affine_hull().to_set().is_equal(&diagonal_line));
    let candidates: Set = ctx
        .parse("{ [i, j] : 0 <= i <= 2 and 0 <= j <= 2 and i + j >= 2 }")
        .unwrap();
    let minimum: Set = ctx.parse("{ [0, 2] }").unwrap();
    let maximum: Set = ctx.parse("{ [2, 2] }").unwrap();
    assert!(candidates.clone().lexmin().is_equal(&minimum));
    assert!(candidates.lexmax().is_equal(&maximum));

    let choices: Map = ctx
        .parse("{ [i] -> [j] : 0 <= i <= 2 and 0 <= j <= 2 and i <= j }")
        .unwrap();
    let choice_min: Map = ctx.parse("{ [0] -> [0]; [1] -> [1]; [2] -> [2] }").unwrap();
    assert!(choices.lexmin().is_equal(&choice_min));

    let shift: Map = ctx.parse("{ [i] -> [j] : j = i + 2 }").unwrap();
    let (shift_closure, exact) = shift.clone().transitive_closure();
    let expected_closure: Map = ctx
        .parse("{ [i] -> [j] : j > i and (j - i) mod 2 = 0 }")
        .unwrap();
    assert!(exact);
    assert!(shift_closure.is_equal(&expected_closure));
    let shift_six: Map = ctx.parse("{ [i] -> [j] : j = i + 6 }").unwrap();
    assert!(shift.power(3).is_equal(&shift_six));

    let successor: Map = ctx
        .parse("{ [i] -> [j] : 0 <= i <= 2 and 0 <= j <= 2 and j = i + 1 }")
        .unwrap();
    let (successor_closure, exact) = successor.transitive_closure();
    let expected_successor_closure: Map =
        ctx.parse("{ [0] -> [1]; [0] -> [2]; [1] -> [2] }").unwrap();
    assert!(exact);
    assert!(successor_closure.is_equal(&expected_successor_closure));

    let first: Map = ctx.parse("{ A[i] -> B[j] : j = i + 1 }").unwrap();
    let second: Map = ctx.parse("{ B[j] -> C[k] : k = 2 * j }").unwrap();
    let composed = first.apply_range(second);
    let expected: Map = ctx.parse("{ A[i] -> C[k] : k = 2 * i + 2 }").unwrap();
    println!("composed: {composed}");
    println!("expected: {expected}");
    assert!(composed.is_equal(&expected));
    println!("{composed}");

    let half_shift: Aff = ctx.parse("{ [i] -> [(i + 1) / 2] }").unwrap();
    let split_half: Aff = ctx.parse("{ [i] -> [i / 2 + 1 / 2] }").unwrap();
    assert!(half_shift.is_equal(&split_half));
    println!("{half_shift}");

    let absolute: PwAff = ctx
        .parse("{ [i] -> [i] : i >= 0; [i] -> [-i] : i < 0 }")
        .unwrap();
    assert!(!absolute.domain().is_empty());
    println!("{absolute}");

    let multi: MultiAff = ctx.parse("{ A[i] -> B[i + 1, 2 * i] }").unwrap();
    assert_eq!(multi.len(), 2);
    println!("{multi}");

    let piecewise_multi: PwMultiAff = ctx
        .parse("{ A[i] -> B[i, -i] : i >= 0; A[i] -> B[-i, i] : i < 0 }")
        .unwrap();
    assert_eq!(piecewise_multi.pieces().len(), 2);
    println!("{piecewise_multi}");

    let schedule: MultiUnionPwAff = ctx.parse("[{ A[i] -> [i] }, { A[i] -> [2 * i] }]").unwrap();
    assert_eq!(schedule.len(), 2);
    println!("{schedule}");

    let disjunction: Set = ctx.parse("{ [i] : i = 0 or i = 2 }").unwrap();
    assert_eq!(disjunction.basic_sets().len(), 2);
    let relation: Map = ctx
        .parse("{ [i] -> [j] : (i = 0 and j = 1) or (i = 2 and j = 3) }")
        .unwrap();
    assert_eq!(relation.basic_maps().len(), 2);
    assert_eq!(relation.into_union().maps().len(), 1);
}
