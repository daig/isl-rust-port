use isl::{Dyn, Map, Set, UnionMap, UnionSet};

fn old<'id>(
    set: &Set<'id, Dyn>,
    map: &Map<'id, Dyn, Dyn>,
    union_set: &UnionSet<'id, Dyn>,
    union_map: &UnionMap<'id, Dyn, Dyn>,
) {
    let _ = set.basic_set(0);
    let _ = map.basic_map(0);
    let _ = union_set.entry(0);
    let _ = union_map.entry(0);
}

fn main() {}
