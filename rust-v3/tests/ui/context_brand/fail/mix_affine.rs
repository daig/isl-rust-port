use isl::{Aff, Context, LocalSpace, MapSpace, MultiAff};

fn main() {
    Context::with(|left| {
        let space =
            MapSpace::try_from_space(left.map_space(0, 1, 1)).unwrap();
        Context::with(|right| {
            let affine =
                Aff::zero_on_domain(LocalSpace::from_space(right.set_space(0, 1)));
            let _ = MultiAff::new(space, vec![affine]);
        });
    });
}
