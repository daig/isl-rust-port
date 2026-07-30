#![forbid(unsafe_code)]
//! A native Rust representation of isl's persistent data model.
//!
//! # Context-scoped object universes
//!
//! Every isl object belongs to exactly one [`Context`]. A context is created with
//! [`Context::with`], which supplies a fresh, invariant lifetime brand to its closure:
//!
//! ```
//! use isl::Context;
//!
//! let answer = Context::with(|ctx| {
//!     let value = ctx.val(40) + ctx.val(2);
//!     value.to_i64()
//! });
//! assert_eq!(answer, Some(42));
//! ```
//!
//! `Context<'id>` and values such as [`Set<'id>`](Set), and
//! [`Schedule<'id>`](Schedule) are ordinary owned, movable, O(1)-clone handles. The `'id`
//! parameter is not a borrow of the closure's local `ctx` variable. It statically identifies the
//! one context universe reached by the handle. Object graphs can therefore use normal containers
//! and helper functions while the closure is active:
//!
//! ```
//! use isl::{Context, Val};
//!
//! struct Analysis<'id> {
//!     values: Vec<Val<'id>>,
//! }
//!
//! fn analyze<'id>(ctx: Context<'id>) -> i64 {
//!     let analysis = Analysis {
//!         values: vec![ctx.val(20), ctx.val(22)],
//!     };
//!     analysis
//!         .values
//!         .iter()
//!         .map(|value| value.to_i64().unwrap())
//!         .sum()
//! }
//!
//! let answer = Context::with(analyze);
//! assert_eq!(answer, 42);
//! ```
//!
//! The closure may return only context-free output. A context or branded object cannot escape:
//!
//! ```compile_fail
//! use isl::Context;
//!
//! let _escaped = Context::with(|ctx| ctx.val(1));
//! ```
//!
//! This boundary also prevents accidental cross-context algebra. Nested contexts may coexist, and
//! pure comparisons of values, IDs, and spaces have explicit cross-brand semantics, but operands
//! of one algebraic operation must have the same brand:
//!
//! ```compile_fail
//! use isl::Context;
//!
//! Context::with(|left| {
//!     let lhs = left.val(1);
//!     Context::with(|right| {
//!         let _ = lhs + right.val(2);
//!     });
//! });
//! ```
//!
//! # Construction
//!
//! Context-only roots are methods on [`Context`], including [`Context::val`],
//! [`Context::id`], [`Context::params_space`], [`Context::set_space`],
//! [`Context::map_space`], [`Context::int_vec`], and [`Context::int_mat`]. Constructors with a
//! richer witness remain on the result type; for example, a set is constructed from a branded
//! [`SetSpace`]. Existing objects derive their context from their receiver, so safe APIs do not
//! accept a redundant context argument.
//!
//! # Application lifetime
//!
//! Build and consume long-lived isl-backed application state inside one `Context::with` call,
//! passing it through functions generic over `'id`. Return context-free results at the boundary.
//! Frameworks that require ordinary `'static` application state must instead scope a context to a
//! session/callback and retain only context-free output between invocations. The primary API does
//! not erase a live brand or provide a runtime-checked owner wrapper.
//!
//! All context-bearing handles are `!Send + !Sync`. [`CancelToken`] is the deliberate exception:
//! it is context-free and may cross threads to signal work running inside its originating context.

mod aff;
mod ast_model;
mod context;
mod cow;
mod decl;

mod derived;
mod error;
mod expression;
mod flow_model;
mod graph;
mod id;
mod local_space;
mod logic;
#[cfg(feature = "polynomial")]
mod polynomial;
mod relation;
mod schedule;
mod solver;
mod space;
mod storage;
mod val;

pub use aff::{Aff, Constraint, ConstraintKind, MultiAff, MultiId, MultiVal};
pub use ast_model::{
    AstBlockOwned, AstBlockRef, AstBuild, AstBuildData, AstExpr, AstExprKind, AstExprOwned,
    AstExprView, AstForOwned, AstForRef, AstIdentifierOwned, AstIdentifierRef, AstIfOwned,
    AstIfRef, AstIntegerOwned, AstIntegerRef, AstMarkOwned, AstMarkRef, AstNode, AstNodeKind,
    AstNodeOwned, AstNodeView, AstOp, AstOperationOwned, AstOperationRef, AstPrintOptions,
    AstPrintOptionsData, AstUserOwned, AstUserRef,
};
#[cfg(feature = "polynomial")]
pub use context::BoundAlgorithm;
pub use context::{
    BudgetExceeded, CancelKind, CancelScope, CancelToken, Cancelled, Context, ContextOptions,
    ScheduleAlgorithm, ScopeError, SeparationBounds, WorkBudget, WorkScope, WorkScopeError,
};
pub use decl::{
    AstBuildDecl, AstForDecl, AstIfDecl, AstMarkDecl, AstNodeDecl, AstPrintOptionsDecl,
    BandMemberDecl, BandNodeDecl, BasicRelationDecl, ContextOptionsDecl, Declare, IntMatDecl,
    IntVecDecl, LabelDecl, MapSpaceDecl, ParamsSpaceDecl, PointCoordDecl, PointDecl,
    ScheduleConstraintsDecl, SetSpaceDecl, SpaceLabelsDecl, UnionAccessInfoDecl,
};
pub use derived::{Cell, ExternalVertex, FixedBox, StrideInfo, Vertex, Vertices};
pub use error::{CompatibilityError, CompatibilityKind, KindDowncastError, MatrixError};
pub use expression::{
    MultiPwAff, MultiUnionPwAff, PwAff, PwMultiAff, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet,
};
pub use flow_model::{ExecutionOrder, UnionAccessInfo, UnionAccessInfoData, UnionFlow};
pub use graph::{sccs_by, try_sccs_by};
pub use id::{Id, IdArg, IdToken, IntoIdArg, IntoName};
pub use local_space::{LocalSpace, LocalSpaceDim};
#[cfg(feature = "polynomial")]
pub use polynomial::{
    FoldKind, PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, QPolynomialNodeKind,
    Term, UnionPwQPolynomial, UnionPwQPolynomialFold,
};
pub use relation::{BasicMap, BasicSet, Map, Point, Set};
pub use schedule::{
    AstLoopType, BandNode, BandNodeRef, ContextNode, ContextNodeRef, DomainNode, DomainNodeRef,
    ExpansionNode, ExpansionNodeRef, ExtensionNode, ExtensionNodeRef, FilterNode, FilterNodeRef,
    GuardNode, GuardNodeRef, LeafNode, LeafNodeRef, MarkNode, MarkNodeRef, Schedule,
    ScheduleConstraints, ScheduleConstraintsData, ScheduleNode, ScheduleNodeKind,
    ScheduleNodeOwned, ScheduleNodeView, SequenceNode, SequenceNodeRef, SetNode, SetNodeRef,
};
pub use space::{AffCoeffDim, MapDim, MapSpace, SetDim, SetSpace, Space, SpaceDim, SpaceTuple};
pub use storage::{IntMat, IntVec};
pub use val::{IntoVal, Val};
