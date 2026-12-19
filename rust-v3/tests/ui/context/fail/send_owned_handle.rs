use isl::{AstNode, Schedule, Set, Val};

fn assert_send<T: Send>() {}

fn main() {
    assert_send::<Val>();
    assert_send::<Set>();
    assert_send::<Schedule>();
    assert_send::<AstNode>();
}
