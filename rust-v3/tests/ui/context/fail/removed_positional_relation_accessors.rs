use isl::{  Map, Set, UnionMap, UnionSet};

fn old(
    set: &Set,
    map: &Map,
    union_set: &UnionSet,
    union_map: &UnionMap,
) {
    let _ = set.basic_set(0);
    let _ = map.basic_map(0);
    let _ = union_set.entry(0);
    let _ = union_map.entry(0);
}

fn main() {}
