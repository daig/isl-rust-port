use isl::Context;

fn assert_sync<T: Sync>() {}

fn main() {
    assert_sync::<Context>();
}
