#![forbid(unsafe_code)]

pub mod aff;
pub mod ast;
mod basic_map;
pub mod ctx;
pub mod flow;
mod formula;
pub mod graph;
pub mod id;
mod int;
pub mod low_level;
pub mod map;
mod native_relation;
pub mod polynomial;
pub mod printer;
mod relation;
mod sample;
pub(crate) mod scanner;
pub mod schedule;
mod scheduler;
pub mod set;
pub mod space;
pub mod stream;
mod tableau;
pub mod tuple;
pub mod val;
pub use ast::{
    AstBuild, AstExpr, AstExprKind, AstExprOwned, AstExprView, AstIdExpr, AstIdExprRef, AstIntExpr,
    AstIntExprRef, AstNode, AstNodeKind, AstNodeOwned, AstNodeView, AstOp, AstOpExpr, AstOpExprRef,
    BlockNode, BlockNodeRef, ForNode, ForNodeRef, IfNode, IfNodeRef, MarkNode, MarkNodeRef,
    UserNode, UserNodeRef,
};

pub use aff::{
    Aff, MultiAff, MultiId, MultiPwAff, MultiUnionPwAff, MultiVal, PwAff, PwMultiAff, UnionPwAff,
    UnionPwMultiAff,
};
pub use ctx::{
    CancelKind, CancelScope, CancelToken, Cancelled, Context, Parse, ParseError, ScopeError,
};
pub use flow::{UnionAccessInfo, UnionFlow};
pub use graph::{sccs_by, try_sccs_by};
pub use id::{Id, IdArg, IntoIdArg};
pub use map::{BasicMap, Map, UnionMap};
pub use polynomial::{
    FoldType, PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, Term,
    UnionPwQPolynomial, UnionPwQPolynomialFold,
};
pub use printer::{Format, PrintError, Printer, WriteTo, YamlStyle};
pub use schedule::{
    BandNode, BandNodeRef, KindDowncastError, Schedule, ScheduleConstraints, ScheduleError,
    ScheduleNode, ScheduleNodeKind, ScheduleNodeOwned, ScheduleNodeRef, ScheduleNodeView,
};
pub use set::{BasicSet, FixedBox, Point, Set, StrideInfo, UnionSet};
pub use space::{
    AffCoeffDim, LocalSpace, MapDim, MapSpace, SetDim, SetSpace, Space, SpaceDim, SpaceTuple,
};
pub use stream::Value;
pub use tuple::{
    Anonymous, Dyn, Exact, Fixed, Pair, Role, TupleCheckError, TupleExpectation, TupleSchema,
    TupleSpec,
};
pub use val::{IntoVal, Val};
