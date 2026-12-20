//! Exact integer and polyhedral algorithms shared by relation handles.

pub(crate) mod affine_hull;
pub(crate) mod equalities;
pub(crate) mod gbr;
pub(crate) mod ilp;
pub(crate) mod lp;
pub(crate) mod morph;
pub(crate) mod pip;
pub(crate) mod raw_mat;
pub(crate) mod sample;
pub(crate) mod seq;
pub(crate) mod simplify;
pub(crate) mod subtract;
pub(crate) mod tab;

pub(crate) type Tick<'a> = dyn FnMut() -> crate::LimitResult<()> + 'a;
