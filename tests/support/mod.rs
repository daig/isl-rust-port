use std::panic::{AssertUnwindSafe, catch_unwind};

#[track_caller]
pub(crate) fn assert_panics<T>(f: impl FnOnce() -> T) {
    assert!(catch_unwind(AssertUnwindSafe(f)).is_err());
}
