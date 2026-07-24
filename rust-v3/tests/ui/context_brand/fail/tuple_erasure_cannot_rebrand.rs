use isl::{Dyn, Set};

fn rebrand<'left, 'right>(value: Set<'left, Dyn>) -> Set<'right, Dyn> {
    value.erase()
}

fn main() {}
