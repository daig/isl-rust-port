use isl::{Aff, Context, LocalSpace, PwAff};

fn main() {
    let _escaped = Context::with(|ctx| {
        let affine = Aff::zero_on_domain(LocalSpace::from_space(ctx.set_space(0, 1)));
        PwAff::from_aff(affine)
    });
}
