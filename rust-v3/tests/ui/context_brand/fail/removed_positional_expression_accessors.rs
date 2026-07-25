use isl::{  PwAff, PwMultiAff, UnionPwAff, UnionPwMultiAff};

fn old<'id>(
    piecewise: &PwAff<'id>,
    piecewise_multi: &PwMultiAff<'id>,
    union: &UnionPwAff<'id>,
    union_multi: &UnionPwMultiAff<'id>,
) {
    let _ = piecewise.piece(0);
    let _ = piecewise_multi.piece(0);
    let _ = union.entry(0);
    let _ = union_multi.entry(0);
}

fn main() {}
