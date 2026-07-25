use isl::{  Map, Set, UnionMap, UnionSet};

fn old<'id>(
    set: &Set<'id>,
    map: &Map<'id>,
    union_set: &UnionSet<'id>,
    union_map: &UnionMap<'id>,
) {
    let _ = set.basic_set(0);
    let _ = map.basic_map(0);
    let _ = union_set.entry(0);
    let _ = union_map.entry(0);
}

fn main() {}
