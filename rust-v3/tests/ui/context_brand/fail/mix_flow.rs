use isl::{Context, UnionAccessInfo, UnionMap};

fn main() {
    Context::with(|left| {
        let info = UnionAccessInfo::<isl::Dyn, isl::Dyn>::from_sink(
            UnionMap::<isl::Dyn, isl::Dyn>::empty(left.params_space(0)),
        );
        Context::with(|right| {
            let source = UnionMap::<isl::Dyn, isl::Dyn>::empty(right.params_space(0));
            let _ = info.set_must_source(source);
        });
    });
}
