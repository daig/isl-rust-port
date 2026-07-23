//! Internal implementation modules.

use crate::space::{Space, SpaceTuple};

/// Prevents downstream implementations of closed public conversion traits.
pub trait Sealed {}

/// Seals tuple descriptors while exposing their runtime proof internally.
pub trait TupleSpecSealed {
    /// Checks the descriptor against one tuple of a dynamic space.
    fn matches(space: &Space, tuple: SpaceTuple) -> bool;

    /// Describes the proof obligation in a checked-refinement error.
    fn description() -> String;
}

pub(crate) mod coeff;
pub(crate) mod composite;
pub(crate) mod format;
pub(crate) mod graph;
pub(crate) mod int;
pub(crate) mod relation;
pub(crate) mod shared;
pub(crate) mod sort;
pub(crate) mod syntax;
pub(crate) mod typed_handle;
