use crate::{Context, Id, Set, SpaceDim, SpaceTuple, UnionMap, Val};
#[cfg(test)]
use crate::{ScheduleNode, ScheduleNodeKind};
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
    pub fn integer(value: Val<'id>) -> Self {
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
        match &self.0.data {
            AstExprData::Integer(value) => AstExprView::Integer(value),
            AstExprData::Identifier(id) => AstExprView::Identifier(id),
            AstExprData::Operation { op, arguments } => {
                AstExprView::Operation { op: *op, arguments }
            }
        }
    }

    #[must_use]
    pub fn integer_val(&self) -> Option<&Val<'id>> {
        match self.view() {
            AstExprView::Integer(value) => Some(value),
            _ => None,
        }
    }

    #[must_use]
    pub fn identifier_id(&self) -> Option<&Id<'id>> {
        match self.view() {
            AstExprView::Identifier(id) => Some(id),
            _ => None,
        }
    }

    #[must_use]
    pub fn op(&self) -> Option<AstOp> {
        match self.view() {
            AstExprView::Operation { op, .. } => Some(op),
            _ => None,
        }
    }

    #[must_use]
    pub fn arguments(&self) -> Option<&[AstExpr<'id>]> {
        match self.view() {
            AstExprView::Operation { arguments, .. } => Some(arguments),
            _ => None,
        }
    }

    /// # Panics
    ///
    /// Panics if this expression is of another kind, the position is out of bounds,
    /// or the argument belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn replace_argument(mut self, position: usize, argument: Self) -> Self {
        assert!(
            self.ctx().same(argument.ctx()),
            "AST argument belongs to a different context"
        );
        let AstExprData::Operation { arguments, .. } = &mut crate::cow::make_mut(&mut self.0).data
        else {
            panic!("replacing an AST argument requires an operation");
        };
        *arguments
            .get_mut(position)
            .expect("AST argument out of bounds") = argument;
        self
    }
}

impl fmt::Debug for AstExpr<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.data.fmt(f)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum AstExprView<'id, 'a> {
    Integer(&'a Val<'id>),
    Identifier(&'a Id<'id>),
    Operation {
        op: AstOp,
        arguments: &'a [AstExpr<'id>],
    },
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
    pub fn set_annotation(mut self, annotation: Option<Id<'id>>) -> Self {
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
        match &self.0.data {
            AstNodeData::Block(AstBlockData::Empty(_)) => AstNodeView::Block { children: &[] },
            AstNodeData::Block(AstBlockData::Children(children)) => AstNodeView::Block { children },
            AstNodeData::If {
                condition,
                then_node,
                else_node,
            } => AstNodeView::If {
                guard: condition,
                then_node,
                else_node: else_node.as_ref(),
            },
            AstNodeData::For {
                iterator,
                init,
                condition,
                increment,
                body,
                degenerate,
            } => AstNodeView::For {
                iterator,
                init,
                condition: condition.as_ref(),
                increment: increment.as_ref(),
                body,
                is_degenerate: *degenerate,
            },
            AstNodeData::User(expr) => AstNodeView::User { expr },
            AstNodeData::Mark { mark, node } => AstNodeView::Mark { id: mark, node },
        }
    }

    /// # Panics
    ///
    /// Panics if this node is of another kind or the child position is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn block_replace_child(mut self, position: usize, child: Self) -> Self {
        let AstNodeData::Block(block) = &mut crate::cow::make_mut(&mut self.0).data else {
            panic!("replacing an AST child requires a block node");
        };
        let AstBlockData::Children(children) = block else {
            panic!("AST block child out of bounds");
        };
        *children
            .get_mut(position)
            .expect("AST block child out of bounds") = child;
        self
    }

    /// # Panics
    ///
    /// Panics if this node is of another kind.
    #[must_use]
    #[track_caller]
    pub fn if_set_else(mut self, else_node: Option<Self>) -> Self {
        let AstNodeData::If {
            else_node: current, ..
        } = &mut crate::cow::make_mut(&mut self.0).data
        else {
            panic!("if_set_else requires an AST if node");
        };
        *current = else_node;
        self
    }

    /// # Panics
    ///
    /// Panics if this node is of another kind.
    #[must_use]
    #[track_caller]
    pub fn for_set_body(mut self, body: Self) -> Self {
        let AstNodeData::For { body: current, .. } = &mut crate::cow::make_mut(&mut self.0).data
        else {
            panic!("for_set_body requires an AST for node");
        };
        *current = body;
        self
    }

    /// # Panics
    ///
    /// Panics if this node is of another kind.
    #[must_use]
    #[track_caller]
    pub fn mark_set_node(mut self, node: Self) -> Self {
        let AstNodeData::Mark { node: current, .. } = &mut crate::cow::make_mut(&mut self.0).data
        else {
            panic!("mark_set_node requires an AST mark node");
        };
        *current = node;
        self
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

#[derive(Clone, Copy, Debug)]
pub enum AstNodeView<'id, 'a> {
    Block {
        children: &'a [AstNode<'id>],
    },
    If {
        guard: &'a AstExpr<'id>,
        then_node: &'a AstNode<'id>,
        else_node: Option<&'a AstNode<'id>>,
    },
    For {
        iterator: &'a Id<'id>,
        init: &'a AstExpr<'id>,
        condition: Option<&'a AstExpr<'id>>,
        increment: Option<&'a AstExpr<'id>>,
        body: &'a AstNode<'id>,
        is_degenerate: bool,
    },
    User {
        expr: &'a AstExpr<'id>,
    },
    Mark {
        id: &'a Id<'id>,
        node: &'a AstNode<'id>,
    },
}

#[derive(Clone, Debug)]
struct AstBuildState<'id> {
    context: Set<'id>,
    options: UnionMap<'id>,
    iterators: Vec<Id<'id>>,
    #[cfg(test)]
    schedule_node: Option<ScheduleNode<'id>>,
}

/// Persistent AST-build state.
#[derive(Clone, Debug)]
pub struct AstBuild<'id>(Rc<AstBuildState<'id>>);

impl<'id> AstBuild<'id> {
    /// Creates build state with empty options and default outer iterators.
    ///
    /// # Panics
    ///
    /// Panics if the context set contains an unknown local division or is of another shape.
    #[must_use]
    #[track_caller]
    pub fn from_context(context: Set<'id>) -> Self {
        let iterators = default_iterators(&context);
        let options = UnionMap::empty(context.space().clone().params());
        Self(crate::cow::new(AstBuildState {
            context,
            options,
            iterators,
            #[cfg(test)]
            schedule_node: None,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.context().ctx()
    }

    #[must_use]
    pub fn context(&self) -> &Set<'id> {
        &self.0.context
    }

    #[must_use]
    pub fn options(&self) -> &UnionMap<'id> {
        &self.0.options
    }

    #[must_use]
    pub fn iterators(&self) -> &[Id<'id>] {
        &self.0.iterators
    }

    /// Replaces the context and regenerates its outer iterator prefix.
    /// Retains the configured options and inner iterators.
    ///
    /// # Panics
    ///
    /// Panics if the context set contains an unknown local division or is of another shape.
    #[must_use]
    #[track_caller]
    pub fn set_context(mut self, context: Set<'id>) -> Self {
        let mut iterators = default_iterators(&context);
        #[cfg(test)]
        if let Some(node) = &self.0.schedule_node {
            validate_ast_build_schedule(&context, node);
        }
        iterators.extend_from_slice(&self.iterators()[self.depth()..]);
        let inner = crate::cow::make_mut(&mut self.0);
        inner.context = context;
        inner.iterators = iterators;
        self
    }

    /// # Panics
    ///
    /// Panics if an option range is nested, has the wrong arity, or has an invalid name.
    #[must_use]
    #[track_caller]
    pub fn set_options(mut self, options: UnionMap<'id>) -> Self {
        validate_ast_options(&options);
        crate::cow::make_mut(&mut self.0).options = options;
        self
    }

    /// Replaces the inner iterators while retaining the outer iterator prefix.
    #[must_use]
    pub fn set_iterators(mut self, iterators: impl IntoIterator<Item = Id<'id>>) -> Self {
        let depth = self.depth();
        let inner = crate::cow::make_mut(&mut self.0);
        inner.iterators.truncate(depth);
        inner.iterators.extend(iterators);
        self
    }

    fn depth(&self) -> usize {
        self.context()
            .space()
            .tuple_dim(SpaceTuple::Set)
            .expect("checked set context")
    }

    #[cfg(test)]
    #[track_caller]
    fn set_schedule_node(mut self, node: Option<ScheduleNode<'id>>) -> Self {
        if let Some(node) = &node {
            validate_ast_build_schedule(self.context(), node);
        }
        crate::cow::make_mut(&mut self.0).schedule_node = node;
        self
    }
}

#[cfg(test)]
#[track_caller]
fn validate_ast_build_schedule(context: &Set<'_>, node: &ScheduleNode<'_>) {
    assert_eq!(
        node.kind(),
        ScheduleNodeKind::Band,
        "AST build schedule node must be a band"
    );
    assert_eq!(
        &context.space().clone().params(),
        node.schedule().domain().parameter_space(),
        "AST build schedule node has incompatible parameters"
    );
}

#[track_caller]
fn default_iterators<'id>(context: &Set<'id>) -> Vec<Id<'id>> {
    assert!(
        context.basic_sets().all(|basic| {
            let local = basic.local_space();
            (0..local.n_div()).all(|position| local.div_is_known(position))
        }),
        "AST build context contains unknown local divisions"
    );
    let space = context.space();
    let dimensions = space
        .tuple_dim(SpaceTuple::Set)
        .expect("AST build context must be set-shaped");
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

#[track_caller]
fn validate_ast_options(options: &UnionMap<'_>) {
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

/// AST print configuration associated with a context.
#[derive(Clone, Debug)]
pub struct AstPrintOptions<'id>(Context<'id>);

impl<'id> AstPrintOptions<'id> {
    #[must_use]
    pub fn new(ctx: &Context<'id>) -> Self {
        Self(ctx.clone())
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        &self.0
    }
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
    fn ast_build_initializes_outer_iterators_and_validates_configuration() {
        Context::with(|ctx| {
            let named = ctx.id("outer");
            let context_space = ctx
                .set_space(1, 2)
                .set_dim_id(SpaceDim::Param, 0, ctx.id("c1"))
                .set_dim_id(SpaceDim::Set, 0, named.clone());
            let context = Set::universe(set_space(context_space));
            let build = AstBuild::from_context(context);
            assert_eq!(build.iterators().len(), 2);
            assert_eq!(build.iterators()[0], named);
            assert_eq!(build.iterators()[1].name(), Some("c1_0"));

            let unnamed = AstBuild::from_context(Set::universe(set_space(ctx.set_space(0, 2))));
            assert_eq!(unnamed.iterators()[0].name(), Some("c0"));
            assert_eq!(unnamed.iterators()[1].name(), Some("c1"));

            let print = AstPrintOptions::new(&ctx);
            ctx.set_ast_print_outermost_block(false);
            ctx.set_ast_print_macro_once(true);
            assert!(print.ctx().same(&ctx));
            assert!(!print.ctx().ast_print_outermost_block());
            assert!(print.ctx().ast_print_macro_once());

            let configured = build
                .clone()
                .set_iterators([ctx.id("inner")])
                .set_options(option(&ctx, "unroll"));
            assert_eq!(configured.iterators().len(), 3);
            assert_eq!(configured.iterators()[2].name(), Some("inner"));
            assert_eq!(configured.options().len(), 1);
            assert_eq!(build.iterators().len(), 2);
            assert!(build.options().is_empty());

            let replacement = Set::universe(set_space(
                ctx.set_space(1, 1)
                    .set_dim_name(SpaceDim::Param, 0, "c1")
                    .set_dim_name(SpaceDim::Set, 0, "replacement"),
            ));
            let rebased = configured.clone().set_context(replacement);
            assert_eq!(
                rebased.context().space().tuple_dim(SpaceTuple::Set),
                Some(1)
            );
            assert_eq!(rebased.iterators()[0].name(), Some("replacement"));
            assert_eq!(rebased.iterators()[1].name(), Some("inner"));
            assert_eq!(rebased.options().len(), 1);
            assert_eq!(configured.iterators()[0], named);

            let parameters = build.context().space().clone().params();
            let schedule = Schedule::from_domain(UnionSet::empty(parameters.clone()));
            let range = build
                .context()
                .space()
                .clone()
                .drop_dims(SpaceDim::Set, 0, 2)
                .insert_dims(SpaceDim::Set, 0, 1);
            let partial_schedule =
                MultiUnionPwAff::new(set_space(range), vec![UnionPwAff::empty(parameters)], None);
            let band = schedule
                .root()
                .child(0)
                .insert_partial_schedule(partial_schedule);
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
            assert_eq!(preserved.options().len(), 1);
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

            let AstNodeView::For {
                iterator: actual_iterator,
                init: actual_init,
                condition: actual_condition,
                increment: actual_increment,
                body: actual_body,
                is_degenerate,
            } = node.view()
            else {
                panic!("expected for node");
            };
            assert_eq!(actual_iterator, &iterator);
            assert!(actual_init.ctx().same(&ctx));
            assert_eq!(actual_condition.map(AstExpr::kind), Some(condition.kind()));
            assert_eq!(actual_increment.map(AstExpr::kind), Some(increment.kind()));
            assert_eq!(actual_body.kind(), body.kind());
            assert!(!is_degenerate);
        });
    }
}
