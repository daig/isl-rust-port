use crate::{
    Context, Id, KindDowncastError, ScheduleNode, ScheduleNodeKind, Set, SpaceDim, SpaceTuple,
    UnionMap, Val,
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
enum AstExprData<'id> {
    Integer(Val<'id>),
    Identifier(Id<'id>),
    Operation {
        op: AstOp,
        arguments: Vec<AstExpr<'id>>,
    },
}

#[derive(Clone, Debug)]
struct AstExprInner<'id> {
    data: AstExprData<'id>,
}

/// A persistent AST expression with exhaustive, safe variants.
#[derive(Clone)]
pub struct AstExpr<'id>(Rc<AstExprInner<'id>>);

impl<'id> AstExpr<'id> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `value` is not an integer.
    pub fn integer(value: Val<'id>) -> Self {
        assert!(value.is_integer(), "expecting integer value");
        Self(crate::cow::new(AstExprInner {
            data: AstExprData::Integer(value),
        }))
    }

    #[must_use]
    pub fn identifier(id: Id<'id>) -> Self {
        Self(crate::cow::new(AstExprInner {
            data: AstExprData::Identifier(id),
        }))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the argument count is invalid or no arguments are supplied.
    pub fn operation(op: AstOp, arguments: Vec<Self>) -> Self {
        op.validate_arity(arguments.len());
        arguments.first().expect("AST operation requires arguments");
        Self(crate::cow::new(AstExprInner {
            data: AstExprData::Operation { op, arguments },
        }))
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics only if an internal invariant has been violated. Safe operation construction requires
    /// at least one argument.
    pub fn ctx(&self) -> &Context<'id> {
        match &self.0.data {
            AstExprData::Integer(value) => value.ctx(),
            AstExprData::Identifier(id) => id.ctx(),
            AstExprData::Operation { arguments, .. } => arguments
                .first()
                .expect("AST operation requires arguments")
                .ctx(),
        }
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
    pub fn view(&self) -> AstExprView<'id, '_> {
        match self.kind() {
            AstExprKind::Integer => AstExprView::Integer(AstIntegerRef(self)),
            AstExprKind::Identifier => AstExprView::Identifier(AstIdentifierRef(self)),
            AstExprKind::Operation => AstExprView::Operation(AstOperationRef(self)),
        }
    }

    #[must_use]
    pub fn into_owned(self) -> AstExprOwned<'id> {
        match self.kind() {
            AstExprKind::Integer => AstExprOwned::Integer(AstIntegerOwned(self)),
            AstExprKind::Identifier => AstExprOwned::Identifier(AstIdentifierOwned(self)),
            AstExprKind::Operation => AstExprOwned::Operation(AstOperationOwned(self)),
        }
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the expression is not an integer.
    pub fn try_into_integer(
        self,
    ) -> Result<AstIntegerOwned<'id>, KindDowncastError<Self, AstExprKind>> {
        self.try_owned(AstExprKind::Integer, AstIntegerOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the expression is not an identifier.
    pub fn try_into_identifier(
        self,
    ) -> Result<AstIdentifierOwned<'id>, KindDowncastError<Self, AstExprKind>> {
        self.try_owned(AstExprKind::Identifier, AstIdentifierOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the expression is not an operation.
    pub fn try_into_operation(
        self,
    ) -> Result<AstOperationOwned<'id>, KindDowncastError<Self, AstExprKind>> {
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

impl fmt::Debug for AstExpr<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.data.fmt(f)
    }
}

pub struct AstIntegerRef<'id, 'a>(&'a AstExpr<'id>);
pub struct AstIdentifierRef<'id, 'a>(&'a AstExpr<'id>);
pub struct AstOperationRef<'id, 'a>(&'a AstExpr<'id>);

impl<'id> AstIntegerRef<'id, '_> {
    #[must_use]
    pub fn as_expr(&self) -> &AstExpr<'id> {
        self.0
    }

    #[must_use]
    pub fn value(&self) -> &Val<'id> {
        match &self.0.0.data {
            AstExprData::Integer(value) => value,
            _ => unreachable!("checked integer refinement"),
        }
    }
}

impl<'id> AstIdentifierRef<'id, '_> {
    #[must_use]
    pub fn as_expr(&self) -> &AstExpr<'id> {
        self.0
    }

    #[must_use]
    pub fn id(&self) -> &Id<'id> {
        match &self.0.0.data {
            AstExprData::Identifier(id) => id,
            _ => unreachable!("checked identifier refinement"),
        }
    }
}

impl<'id> AstOperationRef<'id, '_> {
    #[must_use]
    pub fn as_expr(&self) -> &AstExpr<'id> {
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
    pub fn arguments(&self) -> &[AstExpr<'id>] {
        match &self.0.0.data {
            AstExprData::Operation { arguments, .. } => arguments,
            _ => unreachable!("checked operation refinement"),
        }
    }
}

pub enum AstExprView<'id, 'a> {
    Integer(AstIntegerRef<'id, 'a>),
    Identifier(AstIdentifierRef<'id, 'a>),
    Operation(AstOperationRef<'id, 'a>),
}

pub struct AstIntegerOwned<'id>(AstExpr<'id>);
pub struct AstIdentifierOwned<'id>(AstExpr<'id>);
pub struct AstOperationOwned<'id>(AstExpr<'id>);

macro_rules! expr_owned_common {
    ($name:ident) => {
        impl<'id> $name<'id> {
            #[must_use]
            pub fn as_expr(&self) -> &AstExpr<'id> {
                &self.0
            }

            #[must_use]
            pub fn into_expr(self) -> AstExpr<'id> {
                self.0
            }
        }
    };
}

expr_owned_common!(AstIntegerOwned);
expr_owned_common!(AstIdentifierOwned);
expr_owned_common!(AstOperationOwned);

impl<'id> AstOperationOwned<'id> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is out of bounds.
    pub fn replace_argument(mut self, position: usize, argument: AstExpr<'id>) -> Self {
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

pub enum AstExprOwned<'id> {
    Integer(AstIntegerOwned<'id>),
    Identifier(AstIdentifierOwned<'id>),
    Operation(AstOperationOwned<'id>),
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
enum AstBlockData<'id> {
    Empty(Context<'id>),
    Children(Vec<AstNode<'id>>),
}

#[derive(Clone, Debug)]
enum AstNodeData<'id> {
    Block(AstBlockData<'id>),
    If {
        condition: AstExpr<'id>,
        then_node: AstNode<'id>,
        else_node: Option<AstNode<'id>>,
    },
    For {
        iterator: Id<'id>,
        init: AstExpr<'id>,
        condition: Option<AstExpr<'id>>,
        increment: Option<AstExpr<'id>>,
        body: AstNode<'id>,
        degenerate: bool,
    },
    User(AstExpr<'id>),
    Mark {
        mark: Id<'id>,
        node: AstNode<'id>,
    },
}

#[derive(Clone, Debug)]
struct AstNodeInner<'id> {
    annotation: Option<Id<'id>>,
    data: AstNodeData<'id>,
}

/// A persistent AST statement node with optional annotation.
#[derive(Clone)]
pub struct AstNode<'id>(Rc<AstNodeInner<'id>>);

impl<'id> Context<'id> {
    #[must_use]
    pub fn ast_block(&self, children: Vec<AstNode<'id>>) -> AstNode<'id> {
        let block = if children.is_empty() {
            AstBlockData::Empty(self.clone())
        } else {
            AstBlockData::Children(children)
        };
        AstNode(crate::cow::new(AstNodeInner {
            annotation: None,
            data: AstNodeData::Block(block),
        }))
    }
}

impl<'id> AstNode<'id> {
    #[must_use]
    pub fn if_node(condition: AstExpr<'id>, then_node: Self, else_node: Option<Self>) -> Self {
        Self(crate::cow::new(AstNodeInner {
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
        iterator: Id<'id>,
        init: AstExpr<'id>,
        condition: AstExpr<'id>,
        increment: AstExpr<'id>,
        body: Self,
    ) -> Self {
        Self(crate::cow::new(AstNodeInner {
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
    pub fn degenerate_for(iterator: Id<'id>, init: AstExpr<'id>, body: Self) -> Self {
        Self(crate::cow::new(AstNodeInner {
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
    pub fn user(expression: AstExpr<'id>) -> Self {
        Self(crate::cow::new(AstNodeInner {
            annotation: None,
            data: AstNodeData::User(expression),
        }))
    }

    #[must_use]
    #[track_caller]
    pub fn mark(mark: Id<'id>, node: Self) -> Self {
        Self(crate::cow::new(AstNodeInner {
            annotation: None,
            data: AstNodeData::Mark { mark, node },
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        match &self.0.data {
            AstNodeData::Block(AstBlockData::Empty(ctx)) => ctx,
            AstNodeData::Block(AstBlockData::Children(children)) => children[0].ctx(),
            AstNodeData::If { condition, .. } => condition.ctx(),
            AstNodeData::For { iterator, .. } => iterator.ctx(),
            AstNodeData::User(expression) => expression.ctx(),
            AstNodeData::Mark { mark, .. } => mark.ctx(),
        }
    }

    #[must_use]
    pub fn annotation(&self) -> Option<&Id<'id>> {
        self.0.annotation.as_ref()
    }

    #[must_use]
    #[track_caller]
    pub fn with_annotation(mut self, annotation: Option<Id<'id>>) -> Self {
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
    pub fn view(&self) -> AstNodeView<'id, '_> {
        match self.kind() {
            AstNodeKind::Block => AstNodeView::Block(AstBlockRef(self)),
            AstNodeKind::If => AstNodeView::If(AstIfRef(self)),
            AstNodeKind::For => AstNodeView::For(AstForRef(self)),
            AstNodeKind::User => AstNodeView::User(AstUserRef(self)),
            AstNodeKind::Mark => AstNodeView::Mark(AstMarkRef(self)),
        }
    }

    #[must_use]
    pub fn into_owned(self) -> AstNodeOwned<'id> {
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
    pub fn try_into_block(
        self,
    ) -> Result<AstBlockOwned<'id>, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::Block, AstBlockOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not an `if` node.
    pub fn try_into_if(self) -> Result<AstIfOwned<'id>, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::If, AstIfOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a `for` node.
    pub fn try_into_for(self) -> Result<AstForOwned<'id>, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::For, AstForOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a user node.
    pub fn try_into_user(self) -> Result<AstUserOwned<'id>, KindDowncastError<Self, AstNodeKind>> {
        self.try_owned(AstNodeKind::User, AstUserOwned)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a mark.
    pub fn try_into_mark(self) -> Result<AstMarkOwned<'id>, KindDowncastError<Self, AstNodeKind>> {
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

impl fmt::Debug for AstNode<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AstNode")
            .field("annotation", &self.0.annotation)
            .field("data", &self.0.data)
            .finish()
    }
}

pub struct AstBlockRef<'id, 'a>(&'a AstNode<'id>);
pub struct AstIfRef<'id, 'a>(&'a AstNode<'id>);
pub struct AstForRef<'id, 'a>(&'a AstNode<'id>);
pub struct AstUserRef<'id, 'a>(&'a AstNode<'id>);
pub struct AstMarkRef<'id, 'a>(&'a AstNode<'id>);

macro_rules! node_ref_common {
    ($name:ident) => {
        impl<'id, 'a> $name<'id, 'a> {
            #[must_use]
            pub fn as_node(&self) -> &AstNode<'id> {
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

impl<'id> AstBlockRef<'id, '_> {
    #[must_use]
    pub fn children(&self) -> &[AstNode<'id>] {
        match &self.0.0.data {
            AstNodeData::Block(AstBlockData::Empty(_)) => &[],
            AstNodeData::Block(AstBlockData::Children(children)) => children,
            _ => unreachable!("checked block refinement"),
        }
    }
}

impl<'id> AstIfRef<'id, '_> {
    fn parts(&self) -> (&AstExpr<'id>, &AstNode<'id>, Option<&AstNode<'id>>) {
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
    pub fn condition(&self) -> &AstExpr<'id> {
        self.parts().0
    }

    #[must_use]
    pub fn then_node(&self) -> &AstNode<'id> {
        self.parts().1
    }

    #[must_use]
    pub fn else_node(&self) -> Option<&AstNode<'id>> {
        self.parts().2
    }
}

impl<'id> AstForRef<'id, '_> {
    fn parts(
        &self,
    ) -> (
        &Id<'id>,
        &AstExpr<'id>,
        Option<&AstExpr<'id>>,
        Option<&AstExpr<'id>>,
        &AstNode<'id>,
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
    pub fn iterator(&self) -> &Id<'id> {
        self.parts().0
    }

    #[must_use]
    pub fn init(&self) -> &AstExpr<'id> {
        self.parts().1
    }

    #[must_use]
    pub fn condition(&self) -> Option<&AstExpr<'id>> {
        self.parts().2
    }

    #[must_use]
    pub fn increment(&self) -> Option<&AstExpr<'id>> {
        self.parts().3
    }

    #[must_use]
    pub fn body(&self) -> &AstNode<'id> {
        self.parts().4
    }

    #[must_use]
    pub fn is_degenerate(&self) -> bool {
        self.parts().5
    }
}

impl<'id> AstUserRef<'id, '_> {
    #[must_use]
    pub fn expression(&self) -> &AstExpr<'id> {
        match &self.0.0.data {
            AstNodeData::User(expression) => expression,
            _ => unreachable!("checked user refinement"),
        }
    }
}

impl<'id> AstMarkRef<'id, '_> {
    #[must_use]
    pub fn mark(&self) -> &Id<'id> {
        match &self.0.0.data {
            AstNodeData::Mark { mark, .. } => mark,
            _ => unreachable!("checked mark refinement"),
        }
    }

    #[must_use]
    pub fn node(&self) -> &AstNode<'id> {
        match &self.0.0.data {
            AstNodeData::Mark { node, .. } => node,
            _ => unreachable!("checked mark refinement"),
        }
    }
}

pub enum AstNodeView<'id, 'a> {
    Block(AstBlockRef<'id, 'a>),
    If(AstIfRef<'id, 'a>),
    For(AstForRef<'id, 'a>),
    User(AstUserRef<'id, 'a>),
    Mark(AstMarkRef<'id, 'a>),
}

pub struct AstBlockOwned<'id>(AstNode<'id>);
pub struct AstIfOwned<'id>(AstNode<'id>);
pub struct AstForOwned<'id>(AstNode<'id>);
pub struct AstUserOwned<'id>(AstNode<'id>);
pub struct AstMarkOwned<'id>(AstNode<'id>);

macro_rules! node_owned_common {
    ($name:ident) => {
        impl<'id> $name<'id> {
            #[must_use]
            pub fn as_node(&self) -> &AstNode<'id> {
                &self.0
            }

            #[must_use]
            pub fn into_node(self) -> AstNode<'id> {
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

impl<'id> AstBlockOwned<'id> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is out of bounds.
    pub fn replace_child(mut self, position: usize, child: AstNode<'id>) -> Self {
        let AstNodeData::Block(block) = &mut crate::cow::make_mut(&mut self.0.0).data else {
            unreachable!("checked block refinement");
        };
        let AstBlockData::Children(children) = block else {
            panic!("AST block child out of bounds");
        };
        assert!(position < children.len(), "AST block child out of bounds");
        children[position] = child;
        self
    }
}

impl<'id> AstIfOwned<'id> {
    #[must_use]
    pub fn set_else(mut self, else_node: Option<AstNode<'id>>) -> Self {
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

impl<'id> AstForOwned<'id> {
    #[must_use]
    pub fn set_body(mut self, body: AstNode<'id>) -> Self {
        let AstNodeData::For { body: current, .. } = &mut crate::cow::make_mut(&mut self.0.0).data
        else {
            unreachable!("checked for refinement");
        };
        *current = body;
        self
    }
}

impl<'id> AstMarkOwned<'id> {
    #[must_use]
    pub fn set_node(mut self, node: AstNode<'id>) -> Self {
        let AstNodeData::Mark { node: current, .. } = &mut crate::cow::make_mut(&mut self.0.0).data
        else {
            unreachable!("checked mark refinement");
        };
        *current = node;
        self
    }
}

pub enum AstNodeOwned<'id> {
    Block(AstBlockOwned<'id>),
    If(AstIfOwned<'id>),
    For(AstForOwned<'id>),
    User(AstUserOwned<'id>),
    Mark(AstMarkOwned<'id>),
}

/// Logical state of an [`AstBuild`] handle.
///
/// Construct using [`AstBuildData::from_context`], assign any custom options or iterators,
/// and pass to [`AstBuild::new`].
///
/// The active schedule node is internal code generation state.
///
/// ```compile_fail
/// use isl::{AstBuildData, Context, Set, SetSpace};
/// Context::with(|ctx| {
///     let mut data = AstBuildData::from_context(Set::universe(SetSpace::anonymous(&ctx, 0, 0)));
///     data.schedule_node = None;
/// });
/// ```
#[derive(Clone, Debug)]
pub struct AstBuildData<'id> {
    pub context: Set<'id>,
    pub options: UnionMap<'id>,
    pub iterators: Vec<Id<'id>>,
    pub(crate) schedule_node: Option<ScheduleNode<'id>>,
}

impl<'id> AstBuildData<'id> {
    /// Default bag for a required context: empty options and default outer iterators.
    ///
    /// # Panics
    ///
    /// Panics if the context set is not set-shaped (iterator defaults need a set tuple).
    #[must_use]
    #[track_caller]
    pub fn from_context(context: Set<'id>) -> Self {
        let iterators = default_iterators(&context);
        let parameters = parameter_space_from(context.space());
        Self {
            context,
            options: UnionMap::empty(parameters),
            iterators,
            schedule_node: None,
        }
    }
}

/// Persistent AST-build state without stored callbacks or generation algorithms.
#[derive(Clone)]
pub struct AstBuild<'id>(Rc<AstBuildData<'id>>);

impl<'id> AstBuild<'id> {
    /// Builds AST-build state from its full logical state.
    ///
    /// `iterators` must contain at least as many entries as the context set arity.
    ///
    /// # Panics
    ///
    /// Panics if the context set contains an unknown local division, is not set-shaped, has
    /// fewer iterators than outer dimensions, or has an incompatible internal schedule node.
    #[must_use]
    #[track_caller]
    pub fn new(data: AstBuildData<'id>) -> Self {
        assert!(
            data.context
                .basic_sets()
                .all(|basic| basic.local_space().divs_known()),
            "AST build context contains unknown local divisions"
        );
        let depth = data
            .context
            .space()
            .tuple_dim(SpaceTuple::Set)
            .expect("AST build context must be set-shaped");
        assert!(
            data.iterators.len() >= depth,
            "AST build has fewer iterators than outer schedule dimensions"
        );
        if let Some(node) = &data.schedule_node {
            assert_eq!(
                node.kind(),
                ScheduleNodeKind::Band,
                "AST build schedule node must be a band"
            );
            assert_eq!(
                &parameter_space_from(data.context.space()),
                node.schedule().parameter_space(),
                "AST build schedule node has incompatible parameters"
            );
        }
        Self(crate::cow::new(data))
    }

    /// Minimal constructor: required context, empty options, default outer iterators.
    ///
    /// # Panics
    ///
    /// Panics if the context set contains an unknown local division or is not set-shaped.
    #[must_use]
    #[track_caller]
    pub fn from_context(context: Set<'id>) -> Self {
        Self::new(AstBuildData::from_context(context))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.context.ctx()
    }

    #[must_use]
    /// Replace the option maps used for code generation.
    pub fn set_options(mut self, options: UnionMap<'id>) -> Self {
        crate::cow::make_mut(&mut self.0).options = options;
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if fewer iterators are provided than required by the outer schedule.
    pub fn set_iterators(mut self, iterators: impl IntoIterator<Item = Id<'id>>) -> Self {
        let iterators = iterators.into_iter().collect::<Vec<_>>();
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
    fn set_schedule_node(mut self, node: Option<ScheduleNode<'id>>) -> Self {
        if let Some(node) = &node {
            assert_eq!(
                node.kind(),
                ScheduleNodeKind::Band,
                "AST build schedule node must be a band"
            );
            assert_eq!(
                &parameter_space_from(self.0.context.space()),
                node.schedule().parameter_space(),
                "AST build schedule node has incompatible parameters"
            );
        }
        crate::cow::make_mut(&mut self.0).schedule_node = node;
        self
    }
}

impl fmt::Debug for AstBuild<'_> {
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

fn default_iterators<'id>(context: &Set<'id>) -> Vec<Id<'id>> {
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

fn generated_iterator_id<'id>(space: &crate::Space<'id>, position: usize) -> Id<'id> {
    let stem = format!("c{position}");
    if !parameter_has_name(space, &stem) {
        return space.ctx().id(stem);
    }
    for suffix in 0..=space.n_param() {
        let candidate = format!("{stem}_{suffix}");
        if !parameter_has_name(space, &candidate) {
            return space.ctx().id(candidate);
        }
    }
    unreachable!("usize iterator suffix space exhausted")
}

fn parameter_has_name(space: &crate::Space<'_>, name: &str) -> bool {
    (0..space.n_param())
        .any(|position| space.dim_id(SpaceDim::Param, position).and_then(Id::name) == Some(name))
}

/// Logical state of an [`AstPrintOptions`] handle.
#[derive(Clone, Debug)]
pub struct AstPrintOptionsData<'id> {
    pub ctx: Context<'id>,
    pub print_outermost_block: bool,
    pub print_macro_once: bool,
}

impl<'id> AstPrintOptionsData<'id> {
    /// Default print options for `ctx`.
    #[must_use]
    pub fn default_for(ctx: &Context<'id>) -> Self {
        Self {
            ctx: ctx.clone(),
            print_outermost_block: true,
            print_macro_once: false,
        }
    }
}

/// Persistent callback-free AST formatting options.
#[derive(Clone, Debug)]
pub struct AstPrintOptions<'id>(Rc<AstPrintOptionsData<'id>>);

impl<'id> Context<'id> {
    /// Default AST print options for this context.
    #[must_use]
    pub fn ast_print_options(&self) -> AstPrintOptions<'id> {
        AstPrintOptions::new(AstPrintOptionsData::default_for(self))
    }
}

impl<'id> AstPrintOptions<'id> {
    /// Builds AST print options from their full logical state.
    #[must_use]
    pub fn new(data: AstPrintOptionsData<'id>) -> Self {
        Self(crate::cow::new(data))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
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

fn parameter_space_from<'id>(space: &crate::Space<'id>) -> crate::Space<'id> {
    let mut parameters = space.ctx().params_space(space.n_param());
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

    fn set_space<'id>(space: Space<'id>) -> SetSpace<'id> {
        SetSpace::try_from_space(space).expect("set space")
    }

    fn option<'id>(ctx: &Context<'id>, name: &str) -> UnionMap<'id> {
        let space = ctx
            .map_space(0, 0, 1)
            .set_tuple_id(SpaceTuple::Out, ctx.id(name));
        let map = Map::universe(MapSpace::try_from_space(space).expect("map space"));
        UnionMap::empty(ctx.params_space(0)).add_map(map)
    }

    #[test]
    fn ast_integer_requires_an_integer_value() {
        Context::with(|ctx| {
            for value in [
                ctx.val(0),
                ctx.val(-42),
                ctx.val(1_u128 << 100),
                ctx.val_fraction(18, 6),
            ] {
                let expression = AstExpr::integer(value.clone());
                let AstExprView::Integer(integer) = expression.view() else {
                    panic!("expected integer expression");
                };
                assert_eq!(integer.value(), &value);
            }
            for value in [
                ctx.val_fraction(1, 2),
                ctx.val_fraction(-7, 3),
                ctx.val_nan(),
                ctx.val_infty(),
                ctx.val_neg_infty(),
            ] {
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    AstExpr::integer(value)
                }));
                assert!(result.is_err());
            }
        });
    }

    #[test]
    fn ast_build_accepts_unrestricted_option_maps() {
        Context::with(|ctx| {
            let context = Set::universe(set_space(ctx.set_space(0, 1)));
            let range = MapSpace::try_from_space(ctx.map_space(0, 1, 1))
                .unwrap()
                .wrap()
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "separation_class");
            let separation =
                MapSpace::from_domain_and_range(set_space(ctx.set_space(0, 1)), set_space(range));
            let arbitrary = MapSpace::try_from_space(ctx.map_space(0, 1, 2)).unwrap();
            let options = option(&ctx, "unknown")
                .add_map(Map::universe(separation))
                .add_map(Map::universe(arbitrary));

            let mut data = AstBuildData::from_context(context.clone());
            data.options = options.clone();
            let from_data = AstBuild::new(data);
            assert!(from_data.0.options.plain_is_equal(&options));

            let empty = AstBuild::from_context(context);
            let configured = empty.clone().set_options(options.clone());
            assert!(configured.0.options.plain_is_equal(&options));
            assert!(empty.0.options.is_empty());

            let replacement = option(&ctx, "unroll");
            let replaced = configured.clone().set_options(replacement.clone());
            assert!(replaced.0.options.plain_is_equal(&replacement));
            assert!(configured.0.options.plain_is_equal(&options));
        });
    }

    #[test]
    fn ast_build_initializes_outer_iterators_and_validates_configuration() {
        Context::with(|ctx| {
            let named = ctx.id("outer");
            let context_space = ctx
                .set_space(1, 2)
                .set_dim_id(SpaceDim::Param, 0, ctx.id("c1"))
                .set_dim_id(SpaceDim::Set, 0, named.clone());
            let context = Set::universe(set_space(context_space));
            let build = AstBuild::from_context(context);
            assert_eq!(build.0.iterators.len(), 2);
            assert_eq!(build.0.iterators[0], named);
            assert_eq!(build.0.iterators[1].name(), Some("c1_0"));

            let unnamed = AstBuild::from_context(Set::universe(set_space(ctx.set_space(0, 2))));
            assert_eq!(unnamed.0.iterators[0].name(), Some("c0"));
            assert_eq!(unnamed.0.iterators[1].name(), Some("c1"));

            let mut data =
                AstBuildData::from_context(Set::universe(set_space(ctx.set_space(0, 2))));
            data.iterators = vec![ctx.id("c0"), ctx.id("c1")];
            let via_new = AstBuild::new(data);
            assert_eq!(via_new.0.iterators.len(), 2);
            assert_eq!(via_new.0.iterators[0].name(), Some("c0"));
            assert!(via_new.0.options.is_empty());

            let print = AstPrintOptions::new(AstPrintOptionsData {
                print_outermost_block: false,
                print_macro_once: true,
                ..AstPrintOptionsData::default_for(&ctx)
            });
            assert!(!print.print_outermost_block());
            assert!(print.print_macro_once());

            let configured = build
                .clone()
                .set_iterators([ctx.id("inner")])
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
            let replacement = option(&ctx, "unknown");
            let configured = configured.set_options(replacement.clone());
            assert!(configured.0.options.plain_is_equal(&replacement));
            assert!(preserved.0.options.plain_is_equal(&option(&ctx, "unroll")));
        });
    }

    #[test]
    fn ast_build_rejects_unknown_context_divisions() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1)).add_unknown();
            let context = Set::from_basic_set(BasicSet::from_local_space(local));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = AstBuild::from_context(context);
                }))
                .is_err()
            );
        });
    }

    #[test]
    fn for_node_retains_every_same_brand_operand() {
        Context::with(|ctx| {
            let iterator = ctx.id("i");
            let init = AstExpr::integer(ctx.val(0));
            let condition = AstExpr::integer(ctx.val(1));
            let increment = AstExpr::integer(ctx.val(1));
            let body = AstNode::user(init.clone());
            let node = AstNode::for_node(
                iterator.clone(),
                init.clone(),
                condition.clone(),
                increment.clone(),
                body.clone(),
            );

            let AstNodeView::For(node) = node.view() else {
                panic!("expected for node");
            };
            assert_eq!(node.iterator(), &iterator);
            assert!(node.init().ctx().same(&ctx));
            assert_eq!(node.condition().map(AstExpr::kind), Some(condition.kind()));
            assert_eq!(node.increment().map(AstExpr::kind), Some(increment.kind()));
            assert_eq!(node.body().kind(), body.kind());
            assert!(!node.is_degenerate());
        });
    }
}
