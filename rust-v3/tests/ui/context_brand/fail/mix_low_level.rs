use isl::{Constraint, Context, LocalSpace};

fn main() {
    Context::with(|left| {
        let local = LocalSpace::from_space(left.set_space(0, 1));
        Context::with(|right| {
            let _ = Constraint::equality(local, right.int_vec([0, 1]));
        });
    });
}
