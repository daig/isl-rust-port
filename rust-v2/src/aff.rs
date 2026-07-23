//! Affine-domain values and concrete result tuples.

mod model;
pub(crate) mod structural;
mod value_tuple;

pub use model::{Aff, MultiAff};
pub use value_tuple::{MultiId, MultiVal};
