use isl::{Dyn, PwAff, PwMultiAff, UnionPwAff, UnionPwMultiAff};

fn old<'id>(
    piecewise: &PwAff<'id, Dyn>,
    piecewise_multi: &PwMultiAff<'id, Dyn, Dyn>,
    union: &UnionPwAff<'id, Dyn>,
    union_multi: &UnionPwMultiAff<'id, Dyn, Dyn>,
) {
    let _ = piecewise.piece(0);
    let _ = piecewise_multi.piece(0);
    let _ = union.entry(0);
    let _ = union_multi.entry(0);
}

fn main() {}
