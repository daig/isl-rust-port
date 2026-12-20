#![forbid(unsafe_code)]
//! A native Rust representation of isl's persistent data model.
//!
//! # Owned contexts and handles
//!
//! Every isl object belongs to one [`Context`]. Use [`Context::new`] for default
//! settings or [`Context::with_options`] to supply a configuration. Contexts and
//! object handles are owned, `'static`, and cheap to clone. Each object keeps its
//! context alive, so it can be stored in a compiler pass, cache, or other
//! long-lived data structure. [`Context::with`] and [`Context::with_configured`]
//! pass a new context to a closure, which can return handles.
//!
//! ```
//! use isl::{Context, Schedule, Set, SetSpace, UnionSet};
//!
//! struct CompilerPass {
//!     ctx: Context,
//!     domain: Set,
//!     schedule: Schedule,
//! }
//!
//! let pass = Context::with(|ctx| {
//!     let space = SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap();
//!     let domain = Set::universe(space);
//!     let schedule = Schedule::from_domain(
//!         UnionSet::empty(ctx.params_space(0)).add_set(domain.clone()),
//!     );
//!     CompilerPass { ctx, domain, schedule }
//! });
//! assert!(pass.ctx.same_context(pass.domain.ctx()));
//! assert!(pass.ctx.same_context(pass.schedule.ctx()));
//! ```
//!
//! Contexts and objects are `!Send + !Sync`. A [`CancelToken`] is `Send + Sync`
//! and can signal a context from another thread.
//!
//! # Context isolation
//!
//! Operations that combine objects panic if the operands belong to different
//! contexts, before changing either operand. Use [`Context::same_context`] to
//! check whether two handles refer to the same context. Numeric comparisons of
//! [`Val`], identity comparisons of [`Id`], and structural equality of
//! [`Space`] also work across independent contexts.
//!
//! # Construction
//!
//! Context-only roots include [`Context::val`], [`Context::id`],
//! [`Context::set_space`], [`Context::map_space`], [`Context::int_vec`], and
//! [`Context::int_mat`]. Other constructors infer the context from their inputs.
//! For example, [`Set::universe`] takes a [`SetSpace`].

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
    CancelToken, ClosureAlgorithm, Context, ContextOptions, ConvexHullAlgorithm, GbrMode, OnError,
    PipContext, ScheduleAlgorithm, SeparationBounds,
};
pub use derived::{Cell, FixedBox, StrideInfo, Vertex, Vertices};
pub use error::{IslError, IslResult, MatrixError};
pub use expression::{
    MultiPwAff, MultiUnionPwAff, PwAff, PwMultiAff, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet,
};
pub use flow_model::{
    AccessInfo, AccessLevelBefore, AccessRestriction, ExecutionOrder, Flow, UnionAccessInfo,
    UnionAccessInfoData, UnionFlow,
};
pub use graph::{component_sccs_by, sccs_by, try_component_sccs_by, try_sccs_by};
pub use id::{Id, IdArg, IdToken, IntoIdArg, IntoName};
pub use local_space::{LocalSpace, LocalSpaceDim};
#[cfg(feature = "polynomial")]
pub use polynomial::{
    FoldKind, PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, Term,
    UnionPwQPolynomial, UnionPwQPolynomialFold,
};
pub use printer::{OutputFormat, Printer, YamlStyle};
pub use relation::{BasicMap, BasicSet, LpResult, Map, Point, Set};
pub use schedule::{
    AstLoopType, Schedule, ScheduleConstraints, ScheduleConstraintsData, ScheduleNode,
    ScheduleNodeKind, ScheduleNodeView,
};
pub use space::{AffCoeffDim, MapDim, MapSpace, SetDim, SetSpace, Space, SpaceDim, SpaceTuple};
pub use storage::{IntMat, IntVec};
pub use val::{IntoVal, Val};

#[cfg(feature = "stream")]
pub use stream::{Stream, StreamObj, Token, TokenKind};
