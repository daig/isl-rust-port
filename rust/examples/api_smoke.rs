use isl::low_level::{Constraint, IntMat, IntVec};
use isl::{BasicSet, Context, LocalSpace, Set, SetSpace, sccs_by};

fn main() {
    let ctx = Context::new();

    let components = sccs_by(0..5, |left, right| {
        matches!((*left, *right), (0, 1) | (1, 0) | (1, 2) | (3, 4) | (4, 3))
    });
    assert!(components.iter().any(|component| component == &[0, 1]));
    assert!(components.iter().any(|component| component == &[3, 4]));

    let vector = IntVec::from_values(&ctx, [1, 2, 3]);
    assert_eq!(vector.dot(&vector).to_i64(), Some(14));
    assert_eq!(vector.clone().drop_range(1..2).len(), 2);
    assert_eq!(vector.concat(IntVec::from_values(&ctx, [4])).len(), 4);

    let left = IntMat::identity(&ctx, 2).set(0, 1, 3);
    let right = IntMat::identity(&ctx, 2).set(1, 0, 2);
    let product = left.multiply(&right);
    assert_eq!(product.get(0, 0).to_i64(), Some(7));
    assert_eq!(product.get(0, 1).to_i64(), Some(3));

    let space = SetSpace::new(&ctx, 0, 1);
    let local = LocalSpace::new(space.as_space().clone());
    let constraint = Constraint::inequality(local)
        .set_constant(-1)
        .set_coefficient(isl::AffCoeffDim::In, 0, 1);
    let constrained = BasicSet::universe(space).add_constraint(constraint);
    let expected: BasicSet = ctx.parse("{ [i] : i >= 1 }").unwrap();
    assert!(constrained.is_equal(&expected));

    let finite: Set = ctx.parse("{ [i] : 0 <= i <= 3 }").unwrap();
    let mut visited = Vec::new();
    ctx.with_max_operations(100, |scope| {
        finite.try_for_each_point(scope, |point| {
            visited.push(point.coordinate(0).to_i64().unwrap());
            Ok::<_, ()>(())
        })
    })
    .unwrap()
    .unwrap();
    assert_eq!(visited, [0, 1, 2, 3]);
}
