use isl::{Context, SpaceDim};

fn main() {
    Context::with(|left| {
        Context::with(|right| {
            let foreign = right.id("p");
            let _ = left.params_space(1).set_dim_id(SpaceDim::Param, 0, foreign);
        });
    });
}
