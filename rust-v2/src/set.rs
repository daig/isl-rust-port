//! Integer sets and exact points.

mod model;
mod point;
pub(crate) mod structural;

pub use model::{BasicSet, FixedBox, Set, StrideInfo};
pub use point::Point;
