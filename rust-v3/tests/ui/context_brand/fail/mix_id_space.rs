use isl::{Context, SpaceDim};

fn main() {
    Context::with(|left| {
        Context::with(|right| {
            let _ = left.set_space(0, 1).set_dim_id(SpaceDim::Set, 0, right.id("i"));
        });
    });
}
