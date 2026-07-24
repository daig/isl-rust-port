#[cfg(test)]
use crate::ScheduleNodeKind;
use crate::{
    Context, Dyn, Id, KindDowncastError, ScheduleNode, Set, SpaceDim, SpaceTuple, UnionMap, Val,
};
use core::fmt;
use std::rc::Rc;

/// Every operation kind accepted by isl AST expressions.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum AstOp {
    And,
    AndThen,
    Or,
    OrElse,
    Max,
    Min,
    Minus,
    Add,
    Sub,
    Mul,
    Div,
    FloorDivQ,
    PositiveDivQ,
    PositiveDivR,
    ZeroDivR,
    Conditional,
    Select,
    Eq,
    Le,
    Lt,
    Ge,
    Gt,
    Call,
    Access,
    Member,
    AddressOf,
}

impl AstOp {
    #[track_caller]
    fn validate_arity(self, arity: usize) {
        let valid = match self {
            Self::Minus | Self::AddressOf => arity == 1,
            Self::Conditional | Self::Select => arity == 3,
            Self::Max | Self::Min | Self::Call | Self::Access => arity >= 1,
            Self::And
            | Self::AndThen
            | Self::Or
            | Self::OrElse
            | Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::FloorDivQ
            | Self::PositiveDivQ
            | Self::PositiveDivR
            | Self::ZeroDivR
            | Self::Eq
            | Self::Le
            | Self::Lt
            | Self::Ge
            | Self::Gt
            | Self::Member => arity == 2,
        };
        assert!(valid, "invalid AST operation arity for {self:?}");
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum AstExprKind {
    Integer,
    Identifier,
    Operation,
}

#[derive(Clone, Debug)]
enum AstExprData {
    Integer(Val),
    Identifier(Id),
    Operation { op: AstOp, arguments: Vec<AstExpr> },
}

#[derive(Clone, Debug)]
struct AstExprInner {
    ctx: Context,
    data: AstExprData,
}

/// A persistent AST expression with exhaustive, safe variants.
#[derive(Clone)]
pub struct AstExpr(Rc<AstExprInner>);

impl AstExpr {
    #[must_use]
    pub fn integer(value: Val) -> Self {
        Self(crate::cow::new(AstExprInner {
            ctx: value.ctx().clone(),
            data: AstExprData::Integer(value),
        }))
    }

    #[must_use]
    pub fn identifier(id: Id) -> Self {
        Self(crate::cow::new(AstExprInner {
            ctx: id.ctx().clone(),
            data: AstExprData::Identifier(id),
        }))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the argument count is invalid, no arguments are supplied, or arguments belong to different contexts.
    pub fn operation(op: AstOp, arguments: Vec<Self>) -> Self {
        op.validate_arity(arguments.len());
        let first = arguments.first().expect("AST operation requires arguments");
        let ctx = first.ctx().clone();
        for argument in &arguments[1..] {
            ctx.assert_same(argument.ctx());
        }
        Self(crate::cow::new(AstExprInner {
            ctx,
            data: AstExprData::Operation { op, arguments },
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0.ctx
    }

    #[must_use]
    pub fn kind(&self) -> AstExprKind {
        match self.0.data {
            AstExprData::Integer(_) => AstExprKind::Integer,
            AstExprData::Identifier(_) => AstExprKind::Identifier,
            AstExprData::Operation { .. } => AstExprKind::Operation,
        }
    }

    #[must_use]
    pub fn view(&self) -> AstExprView<'_> {
        match self.kind() {
            AstExprKind::Integer => AstExprView::Integer(AstIntegerRef(self)),
            AstExprKind::Identifier => AstExprView::Identifier(AstIdentifierRef(self)),
            AstExprKind::Operation => AstExprView::Operation(AstOperationRef(self)),
        }
    }

    #[must_use]
    pub fn into_owned(self) -> AstExprOwned {
        match self.kind() {
            AstExprKind::Integer => AstExprOwned::Integer(AstIntegerOwned(self)),
            AstExprKind::Identifier => AstExprOwned::Identifier(AstIdentifierOwned(self)),
            AstExprKind::Operation => AstExprOwned::Operation(AstOperationOwned(self)),
        }
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the expression is not an integer.
    pub fn try_into_integer(self) -> Result<AstIntegerOwned, KindDowncastError<Self, AstExprKind>> {
        self.try_owned(AstExprKind::Integer, AstIntegerOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the expression is not an identifier.
    pub fn try_into_identifier(
        self,
    ) -> Result<AstIdentifierOwned, KindDowncastError<Self, AstExprKind>> {
        self.try_owned(AstExprKind::Identifier, AstIdentifierOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the expression is not an operation.
    pub fn try_into_operation(
        self,
    ) -> Result<AstOperationOwned, KindDowncastError<Self, AstExprKind>> {
        self.try_owned(AstExprKind::Operation, AstOperationOwned)
    }

    fn try_owned<T>(
        self,
        expected: AstExprKind,
        wrap: impl FnOnce(Self) -> T,
    ) -> Result<T, KindDowncastError<Self, AstExprKind>> {
        let actual = self.kind();
        if actual == expected {
            Ok(wrap(self))
        } else {
            Err(KindDowncastError::new(self, expected, actual))
        }
    }
}

impl fmt::Debug for AstExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.data.fmt(f)
    }
}

pub struct AstIntegerRef<'a>(&'a AstExpr);
pub struct AstIdentifierRef<'a>(&'a AstExpr);
pub struct AstOperationRef<'a>(&'a AstExpr);

impl AstIntegerRef<'_> {
    #[must_use]
    pub fn as_expr(&self) -> &AstExpr {
        self.0
    }

    #[must_use]
    pub fn value(&self) -> &Val {
        match &self.0.0.data {
            AstExprData::Integer(value) => value,
            _ => unreachable!("checked integer refinement"),
        }
    }
}

impl AstIdentifierRef<'_> {
    #[must_use]
    pub fn as_expr(&self) -> &AstExpr {
        self.0
    }

    #[must_use]
    pub fn id(&self) -> &Id {
        match &self.0.0.data {
            AstExprData::Identifier(id) => id,
            _ => unreachable!("checked identifier refinement"),
        }
    }
}

impl AstOperationRef<'_> {
    #[must_use]
    pub fn as_expr(&self) -> &AstExpr {
        self.0
    }

    #[must_use]
    pub fn op(&self) -> AstOp {
        match &self.0.0.data {
            AstExprData::Operation { op, .. } => *op,
            _ => unreachable!("checked operation refinement"),
        }
    }

    #[must_use]
    pub fn arguments(&self) -> &[AstExpr] {
        match &self.0.0.data {
            AstExprData::Operation { arguments, .. } => arguments,
            _ => unreachable!("checked operation refinement"),
        }
    }
}

pub enum AstExprView<'a> {
    Integer(AstIntegerRef<'a>),
    Identifier(AstIdentifierRef<'a>),
    Operation(AstOperationRef<'a>),
}

pub struct AstIntegerOwned(AstExpr);
pub struct AstIdentifierOwned(AstExpr);
pub struct AstOperationOwned(AstExpr);

macro_rules! expr_owned_common {
    ($name:ident) => {
        impl $name {
            #[must_use]
            pub fn as_expr(&self) -> &AstExpr {
                &self.0
            }

            #[must_use]
            pub fn into_expr(self) -> AstExpr {
                self.0
            }
        }
    };
}

expr_owned_common!(AstIntegerOwned);
expr_owned_common!(AstIdentifierOwned);
expr_owned_common!(AstOperationOwned);

impl AstOperationOwned {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `argument` belongs to another context or `position` is out of bounds.
    pub fn replace_argument(mut self, position: usize, argument: AstExpr) -> Self {
        self.0.ctx().assert_same(argument.ctx());
        let inner = crate::cow::make_mut(&mut self.0.0);
        let AstExprData::Operation { op, arguments } = &mut inner.data else {
            unreachable!("checked operation refinement");
        };
        assert!(position < arguments.len(), "AST argument out of bounds");
        arguments[position] = argument;
        op.validate_arity(arguments.len());
        self
    }
}

pub enum AstExprOwned {
    Integer(AstIntegerOwned),
    Identifier(AstIdentifierOwned),
    Operation(AstOperationOwned),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum AstNodeKind {
    Block,
    If,
    For,
    User,
    Mark,
}

#[derive(Clone, Debug)]
enum AstNodeData {
    Block(Vec<AstNode>),
    If {
        condition: AstExpr,
        then_node: AstNode,
        else_node: Option<AstNode>,
    },
    For {
        iterator: Id,
        init: AstExpr,
        condition: Option<AstExpr>,
        increment: Option<AstExpr>,
        body: AstNode,
        degenerate: bool,
    },
    User(AstExpr),
    Mark {
        mark: Id,
        node: AstNode,
    },
}

#[derive(Clone, Debug)]
struct AstNodeInner {
    ctx: Context,
    annotation: Option<Id>,
    data: AstNodeData,
}

/// A persistent AST statement node with optional annotation.
#[derive(Clone)]
pub struct AstNode(Rc<AstNodeInner>);

impl AstNode {
    #[must_use]
    pub fn block(ctx: &Context, children: Vec<Self>) -> Self {
        for child in &children {
            ctx.assert_same(child.ctx());
        }
        Self(crate::cow::new(AstNodeInner {
            ctx: ctx.clone(),
            annotation: None,
            data: AstNodeData::Block(children),
        }))
    }

    #[must_use]
    #[track_caller]
    pub fn if_node(condition: AstExpr, then_node: Self, else_node: Option<Self>) -> Self {
        let ctx = condition.ctx().clone();
        ctx.assert_same(then_node.ctx());
        if let Some(otherwise) = &else_node {
            ctx.assert_same(otherwise.ctx());
        }
        Self(crate::cow::new(AstNodeInner {
            ctx,
            annotation: None,
            data: AstNodeData::If {
                condition,
                then_node,
                else_node,
            },
        }))
    }

    #[must_use]
    #[track_caller]
    pub fn for_node(
        iterator: Id,
        init: AstExpr,
        condition: AstExpr,
        increment: AstExpr,
        body: Self,
    ) -> Self {
        validate_for_context(&iterator, &init, Some(&condition), Some(&increment), &body);
        Self(crate::cow::new(AstNodeInner {
            ctx: iterator.ctx().clone(),
            annotation: None,
            data: AstNodeData::For {
                iterator,
                init,
                condition: Some(condition),
                increment: Some(increment),
                body,
                degenerate: false,
            },
        }))
    }

    #[must_use]
    #[track_caller]
    pub fn degenerate_for(iterator: Id, init: AstExpr, body: Self) -> Self {
        validate_for_context(&iterator, &init, None, None, &body);
        Self(crate::cow::new(AstNodeInner {
            ctx: iterator.ctx().clone(),
            annotation: None,
            data: AstNodeData::For {
                iterator,
                init,
                condition: None,
                increment: None,
                body,
                degenerate: true,
            },
        }))
    }

    #[must_use]
    pub fn user(expression: AstExpr) -> Self {
        Self(crate::cow::new(AstNodeInner {
            ctx: expression.ctx().clone(),
            annotation: None,
            data: AstNodeData::User(expression),
        }))
    }

    #[must_use]
    #[track_caller]
    pub fn mark(mark: Id, node: Self) -> Self {
        mark.ctx().assert_same(node.ctx());
        Self(crate::cow::new(AstNodeInner {
            ctx: mark.ctx().clone(),
            annotation: None,
            data: AstNodeData::Mark { mark, node },
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0.ctx
    }

    #[must_use]
    pub fn annotation(&self) -> Option<&Id> {
        self.0.annotation.as_ref()
    }

    #[must_use]
    #[track_caller]
    pub fn with_annotation(mut self, annotation: Option<Id>) -> Self {
        if let Some(id) = &annotation {
            self.ctx().assert_same(id.ctx());
        }
        crate::cow::make_mut(&mut self.0).annotation = annotation;
        self
    }

    #[must_use]
    pub fn kind(&self) -> AstNodeKind {
        match self.0.data {
            AstNodeData::Block(_) => AstNodeKind::Block,
            AstNodeData::If { .. } => AstNodeKind::If,
            AstNodeData::For { .. } => AstNodeKind::For,
            AstNodeData::User(_) => AstNodeKind::User,
            AstNodeData::Mark { .. } => AstNodeKind::Mark,
        }
    }

    #[must_use]
    pub fn view(&self) -> AstNodeView<'_> {
        match self.kind() {
            AstNodeKind::Block => AstNodeView::Block(AstBlockRef(self)),
            AstNodeKind::If => AstNodeView::If(AstIfRef(self)),
            AstNodeKind::For => AstNodeView::For(AstForRef(self)),
            AstNodeKind::User => AstNodeView::User(AstUserRef(self)),
            AstNodeKind::Mark => AstNodeView::Mark(AstMarkRef(self)),
        }
    }

    #[must_use]
    pub fn into_owned(self) -> AstNodeOwned {
        match self.kind() {
            AstNodeKind::Block => AstNodeOwned::Block(AstBlockOwned(self)),
            AstNodeKind::If => AstNodeOwned::If(AstIfOwned(self)),
            AstNodeKind::For => AstNodeOwned::For(AstForOwned(self)),
            AstNodeKind::User => AstNodeOwned::User(AstUserOwned(self)),
            AstNodeKind::Mark => AstNodeOwned::Mark(AstMarkOwned(self)),
        }
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a block.
    pub fn try_into_block(self) -> Result<AstBlockOwned, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::Block, AstBlockOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not an `if` node.
    pub fn try_into_if(self) -> Result<AstIfOwned, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::If, AstIfOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a `for` node.
    pub fn try_into_for(self) -> Result<AstForOwned, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::For, AstForOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a user node.
    pub fn try_into_user(self) -> Result<AstUserOwned, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::User, AstUserOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a mark.
    pub fn try_into_mark(self) -> Result<AstMarkOwned, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::Mark, AstMarkOwned)
    }

    fn try_owned<T>(
        self,
        expected: AstNodeKind,
        wrap: impl FnOnce(Self) -> T,
    ) -> Result<T, KindDowncastError<Self, AstNodeKind>> {
        let actual = self.kind();
        if actual == expected {
            Ok(wrap(self))
        } else {
            Err(KindDowncastError::new(self, expected, actual))
        }
    }
}

fn validate_for_context(
    iterator: &Id,
    init: &AstExpr,
    condition: Option<&AstExpr>,
    increment: Option<&AstExpr>,
    body: &AstNode,
) {
    let ctx = iterator.ctx();
    ctx.assert_same(init.ctx());
    ctx.assert_same(body.ctx());
    if let Some(condition) = condition {
        ctx.assert_same(condition.ctx());
    }
    if let Some(increment) = increment {
        ctx.assert_same(increment.ctx());
    }
}

impl fmt::Debug for AstNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AstNode")
            .field("annotation", &self.0.annotation)
            .field("data", &self.0.data)
            .finish()
    }
}

pub struct AstBlockRef<'a>(&'a AstNode);
pub struct AstIfRef<'a>(&'a AstNode);
pub struct AstForRef<'a>(&'a AstNode);
pub struct AstUserRef<'a>(&'a AstNode);
pub struct AstMarkRef<'a>(&'a AstNode);

macro_rules! node_ref_common {
    ($name:ident) => {
        impl<'a> $name<'a> {
            #[must_use]
            pub fn as_node(&self) -> &AstNode {
                self.0
            }
        }
    };
}

node_ref_common!(AstBlockRef);
node_ref_common!(AstIfRef);
node_ref_common!(AstForRef);
node_ref_common!(AstUserRef);
node_ref_common!(AstMarkRef);

impl AstBlockRef<'_> {
    #[must_use]
    pub fn children(&self) -> &[AstNode] {
        match &self.0.0.data {
            AstNodeData::Block(children) => children,
            _ => unreachable!("checked block refinement"),
        }
    }
}

impl AstIfRef<'_> {
    fn parts(&self) -> (&AstExpr, &AstNode, Option<&AstNode>) {
        match &self.0.0.data {
            AstNodeData::If {
                condition,
                then_node,
                else_node,
            } => (condition, then_node, else_node.as_ref()),
            _ => unreachable!("checked if refinement"),
        }
    }

    #[must_use]
    pub fn condition(&self) -> &AstExpr {
        self.parts().0
    }

    #[must_use]
    pub fn then_node(&self) -> &AstNode {
        self.parts().1
    }

    #[must_use]
    pub fn else_node(&self) -> Option<&AstNode> {
        self.parts().2
    }
}

impl AstForRef<'_> {
    fn parts(
        &self,
    ) -> (
        &Id,
        &AstExpr,
        Option<&AstExpr>,
        Option<&AstExpr>,
        &AstNode,
        bool,
    ) {
        match &self.0.0.data {
            AstNodeData::For {
                iterator,
                init,
                condition,
                increment,
                body,
                degenerate,
            } => (
                iterator,
                init,
                condition.as_ref(),
                increment.as_ref(),
                body,
                *degenerate,
            ),
            _ => unreachable!("checked for refinement"),
        }
    }

    #[must_use]
    pub fn iterator(&self) -> &Id {
        self.parts().0
    }

    #[must_use]
    pub fn init(&self) -> &AstExpr {
        self.parts().1
    }

    #[must_use]
    pub fn condition(&self) -> Option<&AstExpr> {
        self.parts().2
    }

    #[must_use]
    pub fn increment(&self) -> Option<&AstExpr> {
        self.parts().3
    }

    #[must_use]
    pub fn body(&self) -> &AstNode {
        self.parts().4
    }

    #[must_use]
    pub fn is_degenerate(&self) -> bool {
        self.parts().5
    }
}

impl AstUserRef<'_> {
    #[must_use]
    pub fn expression(&self) -> &AstExpr {
        match &self.0.0.data {
            AstNodeData::User(expression) => expression,
            _ => unreachable!("checked user refinement"),
        }
    }
}

impl AstMarkRef<'_> {
    #[must_use]
    pub fn mark(&self) -> &Id {
        match &self.0.0.data {
            AstNodeData::Mark { mark, .. } => mark,
            _ => unreachable!("checked mark refinement"),
        }
    }

    #[must_use]
    pub fn node(&self) -> &AstNode {
        match &self.0.0.data {
            AstNodeData::Mark { node, .. } => node,
            _ => unreachable!("checked mark refinement"),
        }
    }
}

pub enum AstNodeView<'a> {
    Block(AstBlockRef<'a>),
    If(AstIfRef<'a>),
    For(AstForRef<'a>),
    User(AstUserRef<'a>),
    Mark(AstMarkRef<'a>),
}

pub struct AstBlockOwned(AstNode);
pub struct AstIfOwned(AstNode);
pub struct AstForOwned(AstNode);
pub struct AstUserOwned(AstNode);
pub struct AstMarkOwned(AstNode);

macro_rules! node_owned_common {
    ($name:ident) => {
        impl $name {
            #[must_use]
            pub fn as_node(&self) -> &AstNode {
                &self.0
            }

            #[must_use]
            pub fn into_node(self) -> AstNode {
                self.0
            }
        }
    };
}

node_owned_common!(AstBlockOwned);
node_owned_common!(AstIfOwned);
node_owned_common!(AstForOwned);
node_owned_common!(AstUserOwned);
node_owned_common!(AstMarkOwned);

impl AstBlockOwned {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `child` belongs to another context or `position` is out of bounds.
    pub fn replace_child(mut self, position: usize, child: AstNode) -> Self {
        self.0.ctx().assert_same(child.ctx());
        let AstNodeData::Block(children) = &mut crate::cow::make_mut(&mut self.0.0).data else {
            unreachable!("checked block refinement");
        };
        assert!(position < children.len(), "AST block child out of bounds");
        children[position] = child;
        self
    }
}

impl AstIfOwned {
    #[must_use]
    pub fn set_else(mut self, else_node: Option<AstNode>) -> Self {
        if let Some(node) = &else_node {
            self.0.ctx().assert_same(node.ctx());
        }
        let AstNodeData::If {
            else_node: current, ..
        } = &mut crate::cow::make_mut(&mut self.0.0).data
        else {
            unreachable!("checked if refinement");
        };
        *current = else_node;
        self
    }
}

impl AstForOwned {
    #[must_use]
    pub fn set_body(mut self, body: AstNode) -> Self {
        self.0.ctx().assert_same(body.ctx());
        let AstNodeData::For { body: current, .. } = &mut crate::cow::make_mut(&mut self.0.0).data
        else {
            unreachable!("checked for refinement");
        };
        *current = body;
        self
    }
}

impl AstMarkOwned {
    #[must_use]
    pub fn set_node(mut self, node: AstNode) -> Self {
        self.0.ctx().assert_same(node.ctx());
        let AstNodeData::Mark { node: current, .. } = &mut crate::cow::make_mut(&mut self.0.0).data
        else {
            unreachable!("checked mark refinement");
        };
        *current = node;
        self
    }
}

pub enum AstNodeOwned {
    Block(AstBlockOwned),
    If(AstIfOwned),
    For(AstForOwned),
    User(AstUserOwned),
    Mark(AstMarkOwned),
}

#[derive(Clone, Debug)]
struct AstBuildInner {
    context: Set<Dyn>,
    options: UnionMap<Dyn, Dyn>,
    iterators: Vec<Id>,
    schedule_node: Option<ScheduleNode<Dyn>>,
}

/// Persistent AST-build state without stored callbacks or generation algorithms.
#[derive(Clone)]
pub struct AstBuild(Rc<AstBuildInner>);

impl AstBuild {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the context set contains a known local division or is not parameter-only.
    pub fn from_context(context: Set<Dyn>) -> Self {
        assert!(
            context.basic_sets().all(|basic| {
                (0..basic.local_space().n_div())
                    .all(|position| basic.local_space().div_is_known(position))
            }),
            "AST build context contains unknown local divisions"
        );
        let parameters = parameter_space_from(context.space());
        let iterators = default_iterators(&context);
        Self(crate::cow::new(AstBuildInner {
            context,
            options: UnionMap::empty(parameters),
            iterators,
            schedule_node: None,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.context.ctx()
    }

    #[must_use]
    #[track_caller]
    pub fn set_options(mut self, options: UnionMap<Dyn, Dyn>) -> Self {
        self.ctx().assert_same(options.ctx());
        validate_ast_options(&options);
        crate::cow::make_mut(&mut self.0).options = options;
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if an iterator belongs to another context or fewer iterators are provided than required by the outer schedule.
    pub fn set_iterators(mut self, iterators: impl IntoIterator<Item = Id>) -> Self {
        let iterators = iterators.into_iter().collect::<Vec<_>>();
        for iterator in &iterators {
            self.ctx().assert_same(iterator.ctx());
        }
        let depth = self
            .0
            .context
            .space()
            .tuple_dim(SpaceTuple::Set)
            .expect("checked set context");
        assert!(
            self.0.iterators.len() >= depth,
            "AST build has fewer iterators than outer schedule dimensions"
        );
        let inner = crate::cow::make_mut(&mut self.0);
        inner.iterators.truncate(depth);
        inner.iterators.extend(iterators);
        self
    }

    #[cfg(test)]
    #[track_caller]
    fn set_schedule_node(mut self, node: Option<ScheduleNode<Dyn>>) -> Self {
        if let Some(node) = &node {
            self.ctx().assert_same(node.ctx());
            assert_eq!(
                node.kind(),
                ScheduleNodeKind::Band,
                "AST build schedule node must be a band"
            );
            assert_eq!(
                &parameter_space_from(self.0.context.space()),
                node.schedule().domain().parameter_space(),
                "AST build schedule node has incompatible parameters"
            );
        }
        crate::cow::make_mut(&mut self.0).schedule_node = node;
        self
    }
}

impl fmt::Debug for AstBuild {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AstBuild")
            .field("context", &self.0.context)
            .field("options", &self.0.options)
            .field("iterators", &self.0.iterators)
            .field(
                "schedule_node_kind",
                &self.0.schedule_node.as_ref().map(ScheduleNode::kind),
            )
            .finish()
    }
}

fn default_iterators(context: &Set<Dyn>) -> Vec<Id> {
    let space = context.space();
    let dimensions = space
        .tuple_dim(SpaceTuple::Set)
        .expect("checked set context");
    (0..dimensions)
        .map(|position| {
            space
                .dim_id(SpaceDim::Set, position)
                .cloned()
                .unwrap_or_else(|| generated_iterator_id(space, position))
        })
        .collect()
}

fn generated_iterator_id(space: &crate::Space, position: usize) -> Id {
    let stem = format!("c{position}");
    if !parameter_has_name(space, &stem) {
        return Id::new(space.ctx(), stem);
    }
    for suffix in 0..=space.n_param() {
        let candidate = format!("{stem}_{suffix}");
        if !parameter_has_name(space, &candidate) {
            return Id::new(space.ctx(), candidate);
        }
    }
    unreachable!("usize iterator suffix space exhausted")
}

fn parameter_has_name(space: &crate::Space, name: &str) -> bool {
    (0..space.n_param())
        .any(|position| space.dim_id(SpaceDim::Param, position).and_then(Id::name) == Some(name))
}

fn validate_ast_options(options: &UnionMap<Dyn, Dyn>) {
    for option in options.entries() {
        let space = option.space();
        assert_eq!(
            space.tuple_dim(SpaceTuple::Out),
            Some(1),
            "AST option range must contain one loop position"
        );
        assert!(
            space.nested(SpaceTuple::Out).is_none(),
            "AST option range must not be nested"
        );
        let name = space
            .tuple_id(SpaceTuple::Out)
            .and_then(Id::name)
            .expect("AST option range must be named");
        assert!(
            matches!(name, "atomic" | "unroll" | "separate"),
            "unknown AST loop option"
        );
    }
}

#[derive(Clone, Debug)]
struct AstPrintOptionsInner {
    ctx: Context,
    print_outermost_block: bool,
    print_macro_once: bool,
}

/// Persistent callback-free AST formatting options.
#[derive(Clone, Debug)]
pub struct AstPrintOptions(Rc<AstPrintOptionsInner>);

impl AstPrintOptions {
    #[must_use]
    pub fn new(ctx: &Context) -> Self {
        Self(crate::cow::new(AstPrintOptionsInner {
            ctx: ctx.clone(),
            print_outermost_block: true,
            print_macro_once: false,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0.ctx
    }

    #[must_use]
    pub fn print_outermost_block(&self) -> bool {
        self.0.print_outermost_block
    }

    #[must_use]
    pub fn print_macro_once(&self) -> bool {
        self.0.print_macro_once
    }

    #[must_use]
    pub fn set_print_outermost_block(mut self, enabled: bool) -> Self {
        crate::cow::make_mut(&mut self.0).print_outermost_block = enabled;
        self
    }

    #[must_use]
    pub fn set_print_macro_once(mut self, enabled: bool) -> Self {
        crate::cow::make_mut(&mut self.0).print_macro_once = enabled;
        self
    }
}

fn parameter_space_from(space: &crate::Space) -> crate::Space {
    let mut parameters = crate::Space::params(space.ctx(), space.n_param());
    for position in 0..space.n_param() {
        if let Some(id) = space.dim_id(crate::SpaceDim::Param, position) {
            parameters = parameters.set_dim_id(crate::SpaceDim::Param, position, id);
        }
    }
    parameters
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BasicSet, LocalSpace, Map, MapSpace, MultiUnionPwAff, Schedule, SetSpace, Space,
        UnionPwAff, UnionSet,
    };

    fn set_space(space: Space) -> SetSpace<Dyn> {
        SetSpace::try_from_space(space).expect("set space")
    }

    fn option(ctx: &Context, name: &str) -> UnionMap<Dyn, Dyn> {
        let space = Space::map(ctx, 0, 0, 1).set_tuple_id(SpaceTuple::Out, Id::new(ctx, name));
        let map = Map::universe(MapSpace::try_from_space(space).expect("map space"));
        UnionMap::empty(Space::params(ctx, 0)).add_map(map)
    }

    #[test]
    fn ast_build_initializes_outer_iterators_and_validates_configuration() {
        let ctx = Context::new();
        let named = Id::new(&ctx, "outer");
        let context_space = Space::set(&ctx, 1, 2)
            .set_dim_id(SpaceDim::Param, 0, Id::new(&ctx, "c1"))
            .set_dim_id(SpaceDim::Set, 0, named.clone());
        let context = Set::universe(set_space(context_space));
        let build = AstBuild::from_context(context);
        assert_eq!(build.0.iterators.len(), 2);
        assert_eq!(build.0.iterators[0], named);
        assert_eq!(build.0.iterators[1].name(), Some("c1_0"));

        let unnamed = AstBuild::from_context(Set::universe(set_space(Space::set(&ctx, 0, 2))));
        assert_eq!(unnamed.0.iterators[0].name(), Some("c0"));
        assert_eq!(unnamed.0.iterators[1].name(), Some("c1"));

        let configured = build
            .clone()
            .set_iterators([Id::new(&ctx, "inner")])
            .set_options(option(&ctx, "unroll"));
        assert_eq!(configured.0.iterators.len(), 3);
        assert_eq!(configured.0.iterators[2].name(), Some("inner"));
        assert_eq!(configured.0.options.len(), 1);
        assert_eq!(build.0.iterators.len(), 2);
        assert!(build.0.options.is_empty());

        let parameters = parameter_space_from(build.0.context.space());
        let schedule = Schedule::from_domain(UnionSet::empty(parameters.clone()));
        let range = build
            .0
            .context
            .space()
            .clone()
            .drop_dims(SpaceDim::Set, 0, 2)
            .insert_dims(SpaceDim::Set, 0, 1);
        let partial_schedule =
            MultiUnionPwAff::new(set_space(range), vec![UnionPwAff::empty(parameters)], None);
        let band = schedule
            .root()
            .child(0)
            .insert_partial_schedule(partial_schedule)
            .into_node();
        let scheduled = configured.clone().set_schedule_node(Some(band));
        assert_eq!(
            scheduled.0.schedule_node.as_ref().map(ScheduleNode::kind),
            Some(ScheduleNodeKind::Band)
        );
        assert!(configured.0.schedule_node.is_none());

        let preserved = configured.clone();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = configured.set_options(option(&ctx, "unknown"));
            }))
            .is_err()
        );
        assert_eq!(preserved.0.options.len(), 1);

        let foreign = Context::new();
        let preserved_again = preserved.clone();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = preserved.set_iterators([Id::new(&foreign, "foreign")]);
            }))
            .is_err()
        );
        assert_eq!(preserved_again.0.iterators.len(), 3);
    }

    #[test]
    fn ast_build_rejects_unknown_context_divisions() {
        let ctx = Context::new();
        let local = LocalSpace::from_space(Space::set(&ctx, 0, 1)).add_unknown();
        let context = Set::from_basic_set(BasicSet::<Dyn>::from_local_space(local));
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = AstBuild::from_context(context);
            }))
            .is_err()
        );
    }

    #[test]
    fn for_node_context_validation_checks_every_operand() {
        let ctx = Context::new();
        let foreign = Context::new();
        let iterator = Id::new(&ctx, "i");
        let local = AstExpr::integer(Val::from_i64(&ctx, 1));
        let body = AstNode::user(local.clone());
        let foreign_expression = AstExpr::integer(Val::from_i64(&foreign, 1));

        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                validate_for_context(
                    &iterator,
                    &local,
                    Some(&foreign_expression),
                    Some(&local),
                    &body,
                );
            }))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                validate_for_context(
                    &iterator,
                    &local,
                    Some(&local),
                    Some(&foreign_expression),
                    &body,
                );
            }))
            .is_err()
        );
        let foreign_body = AstNode::user(foreign_expression);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                validate_for_context(&iterator, &local, Some(&local), Some(&local), &foreign_body);
            }))
            .is_err()
        );
    }
}
