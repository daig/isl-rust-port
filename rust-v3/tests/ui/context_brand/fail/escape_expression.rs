use isl::{Aff, Context, Dyn, LocalSpace, PwAff};

fn main() {
    let _escaped = Context::with(|ctx| {
        let affine = Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(ctx.set_space(0, 1)));
        PwAff::<Dyn>::from_aff(affine)
    });
}
