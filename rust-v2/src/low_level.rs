//! Initialized exact-integer structural tools.

pub(crate) mod constraint;
mod mat;
pub(crate) mod vec;

pub(crate) use constraint::{Constraint, equality_from_aff, inequality_from_aff};
pub use mat::{IntMat, MapMatrixOrder, MatrixError, SetMatrixOrder};
pub use vec::IntVec;
