use isl::{  PwAff, PwMultiAff, UnionPwAff, UnionPwMultiAff};

fn old(
    piecewise: &PwAff,
    piecewise_multi: &PwMultiAff,
    union: &UnionPwAff,
    union_multi: &UnionPwMultiAff,
) {
    let _ = piecewise.piece(0);
    let _ = piecewise_multi.piece(0);
    let _ = union.entry(0);
    let _ = union_multi.entry(0);
}

fn main() {}
