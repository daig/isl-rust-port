use isl::{Context, UnionAccessInfo, UnionMap};

fn main() {
    Context::with(|left| {
        let info = UnionAccessInfo::from_sink(
            UnionMap::empty(left.params_space(0)),
        );
        Context::with(|right| {
            let source = UnionMap::empty(right.params_space(0));
            let _ = info.set_must_source(source);
        });
    });
}
