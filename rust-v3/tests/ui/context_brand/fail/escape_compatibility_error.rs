use isl::{Aff, Context, LocalSpace};

fn main() {
    let mut escaped = None;
    Context::with(|ctx| {
        let left = Aff::zero_on_domain(LocalSpace::from(ctx.set_space(0, 1)));
        let right = Aff::zero_on_domain(LocalSpace::from(ctx.set_space(0, 2)));
        escaped = Some(left.add(right).unwrap_err());
    });
    let _ = escaped;
}
