//! Native Rust implementation of isl integer set and relation algebra.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

mod aff;
pub mod ctx;
pub mod error;
pub mod id;
pub mod low_level;
mod map;
mod set;
pub mod space;
pub mod tuple;
pub mod val;

pub(crate) use aff::{Aff, MultiAff};
pub use aff::{MultiId, MultiVal};
#[cfg(feature = "polynomial")]
pub use ctx::BoundAlgorithm;
pub use ctx::{
    CancelKind, CancelScope, CancelToken, Cancelled, Context, ScheduleAlgorithm, ScopeError,
};
pub use error::{Parse, ParseError, ParseErrorKind, SourceSpan, UnsupportedError};
pub use id::{Id, IdArg, IdUser, IntoIdArg, IntoName};
pub(crate) use low_level::Constraint;
pub(crate) use map::{BasicMap, Map};
pub use private::graph::{sccs_by, try_sccs_by};
pub(crate) use set::{BasicSet, FixedBox, Point, Set, StrideInfo};
pub use space::{
    AffCoeffDim, BasicMapDim, BasicSetDim, ConstraintDim, LocalSpace, LocalSpaceDim, MapDim,
    MapSpace, SetDim, SetSpace, Space, SpaceDim, SpaceTuple,
};
pub use tuple::{Anonymous, Dyn, Exact, Fixed, Pair, Role, TupleMismatch, TupleSchema, TupleSpec};
pub use val::{IntoVal, Val};

#[cfg(all(test, feature = "polynomial"))]
pub(crate) mod audit_internals {
    use crate::private::coeff::DenseMatrix;
    use crate::private::int::Integer;
    use crate::{
        Aff, BasicMap, BasicSet, Context, Dyn, LocalSpace, Map, MultiAff, Pair, Set, SetSpace,
        Space, TupleSpec,
    };

    /// Returns whether two handles retain the same context allocation.
    pub fn same_context(left: &Context, right: &Context) -> bool {
        left.same_context(right)
    }

    /// Applies wrapped-domain reversal to a dynamically parsed affine value.
    pub fn aff_domain_reverse(value: Aff<Dyn>) -> Aff<Dyn> {
        value.retag::<Pair<Dyn, Dyn>>().domain_reverse().erase()
    }

    /// Returns the complete dynamic map space retained by a multi-affine value.
    pub fn multi_aff_space<D: TupleSpec, R: TupleSpec>(value: &MultiAff<D, R>) -> Space {
        value.handle.space().as_space().clone()
    }

    /// Applies wrapped-domain reversal to a dynamically constructed
    /// multi-affine value.
    pub fn multi_aff_domain_reverse(value: MultiAff<Dyn, Dyn>) -> MultiAff<Dyn, Dyn> {
        value
            .retag::<Pair<Dyn, Dyn>, Dyn>()
            .domain_reverse()
            .retag()
    }

    /// Constructs a local space from the raw C-layout division table.
    pub fn local_space_from_divisions(
        space: Space,
        rows: usize,
        cols: usize,
        values: &[i64],
    ) -> LocalSpace {
        assert_eq!(values.len(), rows * cols);
        let values = values.iter().copied().map(Integer::from).collect();
        LocalSpace::from_divisions(space, DenseMatrix::from_data(rows, cols, values))
    }

    /// Extracts one local division through the exact C-mapped implementation.
    pub fn local_space_div(local: &LocalSpace, pos: usize) -> Aff<Dyn> {
        local.div(pos)
    }

    /// Marks one basic set rational for predicate differential fixtures.
    pub fn basic_set_set_rational(value: BasicSet<Dyn>) -> BasicSet<Dyn> {
        value.payload().set_rational(true);
        value
    }

    /// Marks one basic map rational for predicate differential fixtures.
    pub fn basic_map_set_rational(value: BasicMap<Dyn, Dyn>) -> BasicMap<Dyn, Dyn> {
        value.payload().set_rational(true);
        value
    }

    /// Reinterprets a dynamically checked wrapped basic set as a basic map.
    pub fn basic_set_unwrap(value: BasicSet<Dyn>) -> BasicMap<Dyn, Dyn> {
        let (space, payload) = value.handle.into_parts();
        let wrapped = SetSpace::<Pair<Dyn, Dyn>>::from_valid_space(space.into_space());
        BasicSet::from_parts(wrapped, payload).unwrap()
    }

    /// Returns the stored basic-set pieces without invoking set formatting.
    pub fn set_basic_sets(value: &Set<Dyn>) -> Vec<BasicSet<Dyn>> {
        value
            .handle
            .payload()
            .pieces()
            .iter()
            .cloned()
            .map(|payload| BasicSet::from_parts(value.space().clone(), payload))
            .collect()
    }

    /// Returns the stored basic-map pieces without invoking map formatting.
    pub fn map_basic_maps(value: &Map<Dyn, Dyn>) -> Vec<BasicMap<Dyn, Dyn>> {
        value
            .handle
            .payload()
            .pieces()
            .iter()
            .cloned()
            .map(|payload| BasicMap::from_parts(value.space().clone(), payload))
            .collect()
    }
}

mod private;

#[cfg(all(test, feature = "polynomial"))]
#[path = "../../rust-port-audits/phase012-regressions/src/main.rs"]
mod phase012_regression_driver;

#[cfg(all(test, feature = "polynomial"))]
#[test]
#[ignore = "run by rust-port-audits/phase012-regressions/run.py"]
fn phase012_audit_stdout() {
    println!("__ISL_PHASE012_AUDIT_BEGIN__");
    phase012_regression_driver::emit(false);
    println!("__ISL_PHASE012_AUDIT_END__");
}

#[cfg(all(test, feature = "polynomial"))]
#[test]
#[ignore = "run by rust-port-audits/phase012-regressions/run.py"]
fn phase012_audit_dump() {
    phase012_regression_driver::emit(true);
}
