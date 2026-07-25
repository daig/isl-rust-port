use isl::{Context, Set, SetSpace};

fn main() {
    Context::with(|left| {
        let lhs = Set::universe(
            SetSpace::try_from_space(left.set_space(0, 1)).unwrap(),
        );
        Context::with(|right| {
            let rhs = Set::universe(
                SetSpace::try_from_space(right.set_space(0, 1)).unwrap(),
            );
            let _ = lhs.plain_is_equal(&rhs);
        });
    });
}
