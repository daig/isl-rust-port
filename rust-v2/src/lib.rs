//! Native Rust implementation of isl integer set and relation algebra.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod aff;
pub mod ctx;
pub mod error;
pub mod id;
pub mod low_level;
pub mod map;
pub mod set;
pub mod space;
pub mod tuple;
pub mod val;

pub use aff::{Aff, MultiAff, MultiId, MultiVal};
#[cfg(feature = "polynomial")]
pub use ctx::BoundAlgorithm;
pub use ctx::{
    CancelKind, CancelScope, CancelToken, Cancelled, Context, ScheduleAlgorithm, ScopeError,
};
pub use error::{Parse, ParseError, ParseErrorKind, SourceSpan, UnsupportedError};
pub use id::{Id, IdArg, IntoIdArg, IntoName};
pub use low_level::Constraint;
pub use map::{BasicMap, Map};
pub use private::graph::{sccs_by, try_sccs_by};
pub use set::{BasicSet, FixedBox, Point, Set, StrideInfo};
pub use space::{
    AffCoeffDim, BasicMapDim, BasicSetDim, ConstraintDim, LocalSpace, LocalSpaceDim, MapDim,
    MapSpace, SetDim, SetSpace, Space, SpaceDim, SpaceTuple,
};
pub use tuple::{Anonymous, Dyn, Exact, Fixed, Pair, Role, TupleMismatch, TupleSchema, TupleSpec};
pub use val::{IntoVal, Val};

mod private;
