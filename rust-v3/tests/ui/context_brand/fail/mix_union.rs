use isl::{Context, Dyn, Set, SetSpace, UnionSet};

fn main() {
    Context::with(|left| {
        let union = UnionSet::<Dyn>::empty(left.params_space(0));
        Context::with(|right| {
            let set = Set::<Dyn>::universe(
                SetSpace::<Dyn>::try_from_space(right.set_space(0, 1)).unwrap(),
            );
            let _ = union.add_set(set);
        });
    });
}
