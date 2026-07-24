#![forbid(unsafe_code)]
#![doc = "A native Rust representation of isl's persistent data model."]

mod aff;
mod ast_model;
mod context;
mod cow;
mod derived;
mod error;
mod expression;
mod flow_model;
mod id;
mod local_space;
#[cfg(feature = "polynomial")]
mod polynomial;
mod relation;
mod schedule;
mod space;
mod storage;
mod tuple;
mod val;

pub use aff::{Aff, Constraint, ConstraintKind, MultiAff, MultiId, MultiVal};
pub use ast_model::{
    AstBlockOwned, AstBlockRef, AstBuild, AstExpr, AstExprKind, AstExprOwned, AstExprView,
    AstForOwned, AstForRef, AstIdentifierOwned, AstIdentifierRef, AstIfOwned, AstIfRef,
    AstIntegerOwned, AstIntegerRef, AstMarkOwned, AstMarkRef, AstNode, AstNodeKind, AstNodeOwned,
    AstNodeView, AstOp, AstOperationOwned, AstOperationRef, AstPrintOptions, AstUserOwned,
    AstUserRef,
};
pub use context::{CancelKind, CancelScope, CancelToken, Cancelled, Context, ScopeError};
pub use derived::{Cell, ExternalVertex, FixedBox, StrideInfo, Vertex, Vertices};
pub use error::KindDowncastError;
pub use expression::{
    MultiPwAff, MultiUnionPwAff, PwAff, PwMultiAff, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet,
};
pub use flow_model::{ExecutionOrder, UnionAccessInfo, UnionFlow};
pub use id::{Id, IdArg, IntoIdArg, IntoName};
pub use local_space::LocalSpace;
#[cfg(feature = "polynomial")]
pub use polynomial::{
    FoldKind, PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, Term,
    UnionPwQPolynomial, UnionPwQPolynomialFold,
};
pub use relation::{BasicMap, BasicSet, Map, Point, Set};
pub use schedule::{
    AstLoopType, BandNode, BandNodeRef, ContextNode, ContextNodeRef, DomainNode, DomainNodeRef,
    ExpansionNode, ExpansionNodeRef, ExtensionNode, ExtensionNodeRef, FilterNode, FilterNodeRef,
    GuardNode, GuardNodeRef, LeafNode, LeafNodeRef, MarkNode, MarkNodeRef, Schedule,
    ScheduleConstraints, ScheduleNode, ScheduleNodeKind, ScheduleNodeOwned, ScheduleNodeView,
    SequenceNode, SequenceNodeRef, SetNode, SetNodeRef,
};
pub use space::{AffCoeffDim, MapDim, MapSpace, SetDim, SetSpace, Space, SpaceDim, SpaceTuple};
pub use storage::{IntMat, IntVec};
pub use tuple::{Anonymous, Dyn, Exact, Fixed, Pair, Role, TupleMismatch, TupleSchema, TupleSpec};
pub use val::{IntoVal, Val};
