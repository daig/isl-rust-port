//! Internal implementation modules.

/// Prevents downstream implementations of closed public conversion traits.
pub trait Sealed {}

pub(crate) mod format;
pub(crate) mod graph;
pub(crate) mod int;
pub(crate) mod shared;
pub(crate) mod sort;
pub(crate) mod syntax;
