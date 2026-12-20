use isl::{PwQPolynomial, UnionPwQPolynomial};

fn insert(union: UnionPwQPolynomial, piece: PwQPolynomial) {
    let _ = union + piece;
}

fn main() {}
