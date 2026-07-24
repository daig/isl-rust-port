use isl::{BasicSet, Constraint, Context, Dyn, LocalSpace, SetSpace};

fn main() {
    Context::with(|left| {
        let basic = BasicSet::<Dyn>::universe(
            SetSpace::<Dyn>::try_from_space(left.set_space(0, 1)).unwrap(),
        );
        Context::with(|right| {
            let constraint = Constraint::equality(
                LocalSpace::from_space(right.set_space(0, 1)),
                right.int_vec([0, 1]),
            );
            let _ = basic.add_constraint(constraint);
        });
    });
}
