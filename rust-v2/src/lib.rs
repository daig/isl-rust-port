//! Native Rust implementation of isl integer set and relation algebra.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod ctx;

#[cfg(feature = "polynomial")]
pub use ctx::BoundAlgorithm;
pub use ctx::{
    CancelKind, CancelScope, CancelToken, Cancelled, Context, ScheduleAlgorithm, ScopeError,
};

mod private;
