//! Native Rust implementation of isl integer set and relation algebra.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod ctx;
pub mod error;
pub mod id;
pub mod val;

#[cfg(feature = "polynomial")]
pub use ctx::BoundAlgorithm;
pub use ctx::{
    CancelKind, CancelScope, CancelToken, Cancelled, Context, ScheduleAlgorithm, ScopeError,
};
pub use error::{Parse, ParseError, ParseErrorKind, SourceSpan, UnsupportedError};
pub use id::{Id, IdArg, IntoIdArg, IntoName};
pub use private::graph::{sccs_by, try_sccs_by};
pub use val::{IntoVal, Val};

mod private;
