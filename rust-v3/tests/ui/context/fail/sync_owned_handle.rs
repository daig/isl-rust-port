use isl::{AstNode, Schedule, Set, Val};

fn assert_sync<T: Sync>() {}

fn main() {
    assert_sync::<Val>();
    assert_sync::<Set>();
    assert_sync::<Schedule>();
    assert_sync::<AstNode>();
}
