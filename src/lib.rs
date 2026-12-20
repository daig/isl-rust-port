#![forbid(unsafe_code)]
//! A safe, pure-Rust port of the Integer Set Library (isl 0.27) for polyhedral
//! compilation. It models integer sets and relations and provides dependence
//! analysis, scheduling, and code generation.
//!
//! # Owned contexts and handles
//!
//! Every isl object belongs to a [`Context`]. Create one with [`Context::new`]
//! or customize its behavior with [`Context::with_options`]. Contexts and object
//! handles are owned, `'static`, and cheap to clone. Each object keeps its context
//! alive. [`Context::with`] and [`Context::with_configured`] can return handles
//! that outlive the closure that created them.
//!
//! Contexts and object handles are `!Send + !Sync` and stay on their creating
//! thread. A [`CancelToken`] is `Send + Sync` and can signal cancellation from
//! another thread. [`Context::with_max_operations`] gives checked operations a
//! deterministic operation budget.
//!
//! # Complexity and errors
//!
//! 1. **Tier 1 — structural operations.** Handle clones are O(1). Simple space
//!    edits and coefficient operations typically take O(1) or O(dimensions)
//!    work, excluding big-integer costs. Spaces, [`Val`], [`MultiVal`], [`IntVec`],
//!    [`Aff`], [`MultiAff`] and [`Constraint`] support direct construction or
//!    manipulation. Use infix arithmetic such as `2 * &i + &n - 1` for affine
//!    expressions. These operations record work without checking the budget.
//!    Invalid dimensions and incompatible operands panic. APIs annotated with
//!    `#[track_caller]` report the caller's location.
//! 2. **Tier 2 — Presburger solvers.** Operations such as [`Set::intersect`]
//!    return [`LimitResult`]. The only errors are cancellation and quota
//!    exhaustion. [`LimitError`] carries these without heap allocation.
//! 3. **Tier 3 — I/O and partial operations.** Readers and writers report
//!    [`ParseError`] and [`PrintError`]. Matrix operations, optimization, scanning,
//!    schedule rewrites and code generation expose [`MatrixError`], [`LexOptError`],
//!    [`ScanError`], [`ScheduleError`] and [`CodegenError`] respectively. Use
//!    [`IslResult`] and `?` to combine these errors and limits into [`IslError`].
//!
//! Operations that combine objects from different contexts panic before checking
//! cancellation or consuming quota. Use [`Context::same_context`] to check
//! context identity. Numeric comparisons of [`Val`], identity comparisons of
//! [`Id`], and structural equality of [`Space`] work across contexts.
//!
//! # Polyhedral model
//!
//! - A [`Space`] describes parameters and tuple dimensions. [`SetSpace`] and
//!   [`MapSpace`] distinguish set and map shapes at compile time. Construct them
//!   with [`Context::set_space`] and [`Context::map_space`]. A [`LocalSpace`] adds integer divisions.
//! - A [`BasicSet`] or [`BasicMap`] is a conjunction of linear [`Constraint`]s.
//!   [`Set`] and [`Map`] are finite unions in one space. [`UnionSet`] and
//!   [`UnionMap`] can hold members from multiple spaces.
//! - [`Aff`] represents an affine expression. [`PwAff`] partitions its domain,
//!   [`MultiAff`] groups outputs, and [`UnionPwAff`] spans several spaces.
//!   [`PwMultiAff`], [`MultiPwAff`], [`UnionPwMultiAff`], and [`MultiUnionPwAff`]
//!   combine these forms.
//! - [`FixedBox`], [`StrideInfo`], and [`Vertices`] describe derived geometry.
//!
//! Store application metadata in an `IdMap<V>` keyed by [`Id`] tokens. Two
//! identifiers with the same printed name can carry distinct tokens.
//! Iterate over `&set` with [`IntoIterator`] to visit basic sets, or use
//! [`Set::points`] to enumerate points lazily after a boundedness check.
//! [`ScheduleNode::walk_top_down`] visits nodes on demand and supports pruning
//! and early exit.
//!
//! # Compiler pipeline
//!
//! [`UnionAccessInfo`] computes exact dependences as [`UnionFlow`] from accesses
//! and their execution order. [`ScheduleConstraints`] computes a [`Schedule`]
//! with the default Pluto-style scheduler or the Feautrier algorithm. Schedule
//! trees can also be built declaratively with [`ScheduleSpec`] and
//! [`Schedule::from_spec`]. Follow zero-based child indices with [`Schedule::at`],
//! for example `schedule.at([0, 1])`. The resulting cursors support [band tiling](ScheduleNode::band_tile) and
//! [loop generation options](ScheduleNode::band_member_set_ast_loop_type).
//! [`AstBuild`] lowers a schedule to an [`AstNode`]. [`Printer`] can emit C code
//! and any macros the generated code needs.
//!
//! ```
//! use isl::{AstBuild, Context, IslResult, ScheduleConstraints, UnionAccessInfo};
//!
//! # fn main() -> IslResult<()> {
//! let ctx = Context::new();
//! let domain = ctx.read_union_set("{ S[i] : 1 <= i < 16 }")?;
//! let reads = ctx.read_union_map("{ S[i] -> A[i - 1] : 1 <= i < 16 }")?;
//! let writes = ctx.read_union_map("{ S[i] -> A[i] : 1 <= i < 16 }")?;
//! let order = ctx.read_union_map("{ S[i] -> [i] }")?;
//! let flow = UnionAccessInfo::from_sink(reads)
//!     .set_must_source(writes)
//!     .set_schedule_map(order)
//!     .compute_flow()?;
//! let schedule = ScheduleConstraints::on_domain(domain)
//!     .set_validity(flow.must_dependence())
//!     .compute_schedule()?;
//! let ast = AstBuild::new(&ctx).node_from_schedule(schedule)?;
//! let c = ast.to_c_str()?;
//! assert!(c.contains("for ("));
//! assert!(c.contains("S(c0);"));
//! println!("{c}");
//! # Ok(())
//! # }
//! ```
//!
//! # Text and YAML I/O
//!
//! Object types provide `read_from_str` and `read_from` for isl text,
//! or YAML for objects such as schedules and ASTs. A context also provides
//! readers such as [`Context::read_set`] and [`Context::read_schedule`].
//! Use `Display` for the default text representation and [`Printer`] to select
//! an output format or YAML style. [`Printer::to_str`] creates a `Printer<String>`
//! with [`Printer::into_string`]. [`Printer::to_writer`] creates a
//! `Printer<IoWriter<W>>` and accepts borrowed writers such as `&mut Vec<u8>`
//! without requiring a `'static` lifetime.
//!
//! Both Cargo features are enabled by default.
//! The `polynomial` feature enables quasi-polynomials and folds. The
//! `stream` feature exposes incremental text and YAML reading with `Stream`
//! and `Context::stream_str`.

mod aff;
mod ast_model;
mod context;
mod cow;

mod derived;
mod error;
mod expression;
mod flow_model;
mod graph;
mod id;
mod int;
mod local_space;
mod math;
#[cfg(feature = "polynomial")]
#[cfg_attr(
    doctest,
    doc = include_str!("../tests/ui/context/polynomial/fail/removed_positional_polynomial_accessors.md")
)]
mod polynomial;
mod printer;
mod relation;
mod schedule;
mod space;
mod storage;
mod stream;
mod template;
#[cfg(test)]
#[path = "../tests/support/mod.rs"]
mod test_support;
mod val;

pub use aff::{Aff, Constraint, ConstraintKind, MultiAff, MultiId, MultiVal};
pub use ast_model::{
    AstBuild, AstExpr, AstExprKind, AstExprView, AstNode, AstNodeKind, AstNodeView, AstOp,
    AstPrintOptions,
};
#[cfg(feature = "polynomial")]
pub use context::{BernsteinRecurse, BoundAlgorithm};
pub use context::{
    CancelToken, ClosureAlgorithm, Context, ContextOptions, ConvexHullAlgorithm, GbrMode,
    PipContext, ScheduleAlgorithm, SeparationBounds,
};
pub use derived::{Cell, FixedBox, StrideInfo, Vertex, Vertices};
pub use error::*;
pub use expression::{
    MultiPwAff, MultiUnionPwAff, PwAff, PwMultiAff, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet,
};
pub use flow_model::{
    AccessInfo, AccessLevelBefore, AccessRestriction, ExecutionOrder, Flow, UnionAccessInfo,
    UnionAccessInfoData, UnionFlow,
};
pub use graph::{component_sccs_by, sccs_by, try_component_sccs_by, try_sccs_by};
pub use id::{Id, IdArg, IdMap, IdToken, IntoIdArg, IntoName};
pub use local_space::{LocalSpace, LocalSpaceDim};
#[cfg(feature = "polynomial")]
pub use polynomial::{
    FoldKind, PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, Term,
    UnionPwQPolynomial, UnionPwQPolynomialFold,
};
pub use printer::{DynPrinter, IoWriter, OutputFormat, Printer, YamlStyle};
pub use relation::{BasicMap, BasicSet, LpResult, Map, Point, Points, Set};
pub use schedule::{
    AstLoopType, BandSpec, Schedule, ScheduleConstraints, ScheduleConstraintsData, ScheduleNode,
    ScheduleNodeKind, ScheduleNodeView, ScheduleSpec,
};
pub use space::{AffCoeffDim, MapDim, MapSpace, SetDim, SetSpace, Space, SpaceDim, SpaceTuple};
pub use storage::{IntMat, IntVec};
pub use val::{IntoVal, Val};

#[cfg(feature = "stream")]
pub use stream::{Stream, StreamObj, Token, TokenKind};

#[cfg(test)]
mod typed_api_tests;

macro_rules! borrowed_handle {
    ($($handle:ty),*) => {
        $(
            impl From<&$handle> for $handle {
                fn from(value: &$handle) -> Self {
                    value.clone()
                }
            }
        )*
    };
}
borrowed_handle!(
    Id,
    Val,
    IntVec,
    IntMat,
    Space,
    SetSpace,
    MapSpace,
    LocalSpace,
    Constraint,
    Aff,
    MultiAff,
    MultiVal,
    MultiId,
    BasicSet,
    BasicMap,
    Set,
    Map,
    Point,
    UnionSet,
    UnionMap,
    PwAff,
    PwMultiAff,
    MultiPwAff,
    UnionPwAff,
    UnionPwMultiAff,
    MultiUnionPwAff,
    Schedule,
    ScheduleNode,
    ScheduleConstraints,
    UnionAccessInfo,
    UnionFlow,
    AstBuild,
    AstNode,
    AstExpr
);
#[cfg(feature = "polynomial")]
borrowed_handle!(
    Term,
    QPolynomial,
    QPolynomialFold,
    PwQPolynomial,
    PwQPolynomialFold,
    UnionPwQPolynomial,
    UnionPwQPolynomialFold
);
mod iteration;
pub use iteration::Walk;

#[cfg(doctest)]
mod manual_doctests {
    #[doc = include_str!("../docs/manual/01-context-options-values-ids-storage.md")]
    mod ch01 {}
    #[doc = include_str!("../docs/manual/02-spaces-local-spaces-constraints.md")]
    mod ch02 {}
    #[doc = include_str!("../docs/manual/03-sets-maps-unions.md")]
    mod ch03 {}
    #[doc = include_str!("../docs/manual/04-simplification-hulls-closures-geometry.md")]
    mod ch04 {}
    #[doc = include_str!("../docs/manual/05-affine-and-piecewise-expressions.md")]
    mod ch05 {}
    #[doc = include_str!("../docs/manual/06-optimization-lp-ilp-pip.md")]
    mod ch06 {}
    #[cfg(feature = "polynomial")]
    #[doc = include_str!("../docs/manual/07-polynomials-folds-bounds.md")]
    mod ch07 {}
    #[doc = include_str!("../docs/manual/08-dependence-and-dataflow.md")]
    mod ch08 {}
    #[doc = include_str!("../docs/manual/09-schedules-trees-and-scheduler.md")]
    mod ch09 {}
    #[cfg(feature = "stream")]
    #[doc = include_str!("../docs/manual/10-ast-codegen-printing-parsing.md")]
    mod ch10 {}
    #[cfg(all(feature = "polynomial", feature = "stream"))]
    #[doc = include_str!("../docs/manual/11-c-to-rust-migration-map.md")]
    mod ch11 {}
}

#[cfg(doctest)]
mod guide_doctests {
    #[doc = include_str!("../docs/guide/01-quickstart.md")]
    mod ch01 {}
    #[doc = include_str!("../docs/guide/02-contexts-ownership-errors.md")]
    mod ch02 {}
    #[cfg(feature = "stream")]
    #[doc = include_str!("../docs/guide/03-notation-and-io.md")]
    mod ch03 {}
    #[doc = include_str!("../docs/guide/04-spaces-and-constraints.md")]
    mod ch04 {}
    #[doc = include_str!("../docs/guide/05-sets-maps-and-unions.md")]
    mod ch05 {}
    #[doc = include_str!("../docs/guide/06-affine-and-piecewise-expressions.md")]
    mod ch06 {}
    #[doc = include_str!("../docs/guide/07-simplification-geometry-closure.md")]
    mod ch07 {}
    #[doc = include_str!("../docs/guide/08-optimization-lp-ilp-pip.md")]
    mod ch08 {}
    #[cfg(feature = "polynomial")]
    #[doc = include_str!("../docs/guide/09-quasi-polynomials-and-bounds.md")]
    mod ch09 {}
    #[doc = include_str!("../docs/guide/10-dependence-and-dataflow.md")]
    mod ch10 {}
    #[doc = include_str!("../docs/guide/11-schedules-and-scheduler.md")]
    mod ch11 {}
    #[doc = include_str!("../docs/guide/12-ast-codegen-and-printing.md")]
    mod ch12 {}
    #[cfg(all(feature = "polynomial", feature = "stream"))]
    #[doc = include_str!("../docs/guide/appendix-c-c-migration.md")]
    mod app_c {}
}
