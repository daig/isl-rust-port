use isl::{Space, SpaceTuple, TupleSpec};

struct Rogue;

impl TupleSpec for Rogue {
    type Weakened = Self;

    fn matches(_: &Space<'_>, _: SpaceTuple) -> bool {
        true
    }
}

fn main() {}
