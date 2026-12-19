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
enum AstExprData {
    Integer(Val),
    Identifier(Id),
    Operation {
        ctx: Context,
        op: AstOp,
        arguments: Vec<AstExpr>,
    },
}

#[derive(Clone, Debug)]
struct AstExprInner {
    data: AstExprData,
}

/// A persistent AST expression with exhaustive, safe variants.
#[derive(Clone)]
pub struct AstExpr(Rc<AstExprInner>);

impl AstExpr {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `value` is not an integer.
    pub fn integer(value: Val) -> Self {
        assert!(value.is_integer(), "expecting integer value");
        Self(crate::cow::new(AstExprInner {
            data: AstExprData::Integer(value),
        }))
    }

    #[must_use]
    pub fn identifier(id: Id) -> Self {
        Self(crate::cow::new(AstExprInner {
            data: AstExprData::Identifier(id),
        }))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the argument count is invalid or the arguments belong to different contexts.
    pub fn operation(op: AstOp, arguments: Vec<Self>) -> Self {
        op.validate_arity(arguments.len());
        let ctx = arguments
            .first()
            .expect("AST operation requires arguments")
            .ctx();
        for argument in &arguments[1..] {
            ctx.assert_same(argument.ctx());
        }
        Self(crate::cow::new(AstExprInner {
            data: AstExprData::Operation {
                ctx: ctx.clone(),
                op,
                arguments,
            },
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        match &self.0.data {
            AstExprData::Integer(value) => value.ctx(),
            AstExprData::Identifier(id) => id.ctx(),
            AstExprData::Operation { ctx, .. } => ctx,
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
    pub fn view(&self) -> AstExprView<'_> {
        match &self.0.data {
            AstExprData::Integer(value) => AstExprView::Integer(value),
            AstExprData::Identifier(id) => AstExprView::Identifier(id),
            AstExprData::Operation { op, arguments, .. } => {
                AstExprView::Operation { op: *op, arguments }
            }
        }
    }

    #[must_use]
    pub fn integer_val(&self) -> Option<&Val> {
        match self.view() {
            AstExprView::Integer(value) => Some(value),
            _ => None,
        }
    }

    #[must_use]
    pub fn identifier_id(&self) -> Option<&Id> {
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
    pub fn arguments(&self) -> Option<&[AstExpr]> {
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
        self.ctx().assert_same(argument.ctx());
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

impl fmt::Debug for AstExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.data.fmt(f)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum AstExprView<'a> {
    Integer(&'a Val),
    Identifier(&'a Id),
    Operation { op: AstOp, arguments: &'a [AstExpr] },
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
    Block {
        ctx: Context,
        children: Vec<AstNode>,
    },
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
    annotation: Option<Id>,
    data: AstNodeData,
}

/// A persistent AST statement node with optional annotation.
#[derive(Clone)]
pub struct AstNode(Rc<AstNodeInner>);

impl Context {
    /// Creates a block containing the given children.
    ///
    /// # Panics
    ///
    /// Panics if a child belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn ast_block(&self, children: Vec<AstNode>) -> AstNode {
        for child in &children {
            self.assert_same(child.ctx());
        }
        AstNode(crate::cow::new(AstNodeInner {
            annotation: None,
            data: AstNodeData::Block {
                ctx: self.clone(),
                children,
            },
        }))
    }
}

impl AstNode {
    /// Creates an if node with an optional else branch.
    ///
    /// # Panics
    ///
    /// Panics if the condition and branches belong to different contexts.
    #[must_use]
    #[track_caller]
    pub fn if_node(condition: AstExpr, then_node: Self, else_node: Option<Self>) -> Self {
        let ctx = condition.ctx();
        ctx.assert_same(then_node.ctx());
        if let Some(node) = &else_node {
            ctx.assert_same(node.ctx());
        }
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
        iterator: Id,
        init: AstExpr,
        condition: AstExpr,
        increment: AstExpr,
        body: Self,
    ) -> Self {
        let ctx = iterator.ctx();
        ctx.assert_same(init.ctx());
        ctx.assert_same(condition.ctx());
        ctx.assert_same(increment.ctx());
        ctx.assert_same(body.ctx());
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
    pub fn degenerate_for(iterator: Id, init: AstExpr, body: Self) -> Self {
        iterator.ctx().assert_same(init.ctx());
        iterator.ctx().assert_same(body.ctx());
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
    pub fn user(expression: AstExpr) -> Self {
        Self(crate::cow::new(AstNodeInner {
            annotation: None,
            data: AstNodeData::User(expression),
        }))
    }

    #[must_use]
    #[track_caller]
    pub fn mark(mark: Id, node: Self) -> Self {
        mark.ctx().assert_same(node.ctx());
        Self(crate::cow::new(AstNodeInner {
            annotation: None,
            data: AstNodeData::Mark { mark, node },
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        match &self.0.data {
            AstNodeData::Block { ctx, .. } => ctx,
            AstNodeData::If { condition, .. } => condition.ctx(),
            AstNodeData::For { iterator, .. } => iterator.ctx(),
            AstNodeData::User(expression) => expression.ctx(),
            AstNodeData::Mark { mark, .. } => mark.ctx(),
        }
    }

    #[must_use]
    pub fn annotation(&self) -> Option<&Id> {
        self.0.annotation.as_ref()
    }

    /// Sets or clears the node annotation.
    ///
    /// # Panics
    ///
    /// Panics if the annotation belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn set_annotation(mut self, annotation: Option<Id>) -> Self {
        if let Some(id) = &annotation {
            self.ctx().assert_same(id.ctx());
        }
        crate::cow::make_mut(&mut self.0).annotation = annotation;
        self
    }

    #[must_use]
    pub fn kind(&self) -> AstNodeKind {
        match self.0.data {
            AstNodeData::Block { .. } => AstNodeKind::Block,
            AstNodeData::If { .. } => AstNodeKind::If,
            AstNodeData::For { .. } => AstNodeKind::For,
            AstNodeData::User(_) => AstNodeKind::User,
            AstNodeData::Mark { .. } => AstNodeKind::Mark,
        }
    }

    #[must_use]
    pub fn view(&self) -> AstNodeView<'_> {
        match &self.0.data {
            AstNodeData::Block { children, .. } => AstNodeView::Block { children },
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
    /// Panics if this node is of another kind, the child position is out of bounds,
    /// or the child belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn block_replace_child(mut self, position: usize, child: Self) -> Self {
        self.ctx().assert_same(child.ctx());
        let AstNodeData::Block { children, .. } = &mut crate::cow::make_mut(&mut self.0).data
        else {
            panic!("replacing an AST child requires a block node");
        };
        *children
            .get_mut(position)
            .expect("AST block child out of bounds") = child;
        self
    }

    /// # Panics
    ///
    /// Panics if this node is of another kind or the replacement belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn if_set_else(mut self, else_node: Option<Self>) -> Self {
        if let Some(node) = &else_node {
            self.ctx().assert_same(node.ctx());
        }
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
    /// Panics if this node is of another kind or the replacement belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn for_set_body(mut self, body: Self) -> Self {
        self.ctx().assert_same(body.ctx());
        let AstNodeData::For { body: current, .. } = &mut crate::cow::make_mut(&mut self.0).data
        else {
            panic!("for_set_body requires an AST for node");
        };
        *current = body;
        self
    }

    /// # Panics
    ///
    /// Panics if this node is of another kind or the replacement belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn mark_set_node(mut self, node: Self) -> Self {
        self.ctx().assert_same(node.ctx());
        let AstNodeData::Mark { node: current, .. } = &mut crate::cow::make_mut(&mut self.0).data
        else {
            panic!("mark_set_node requires an AST mark node");
        };
        *current = node;
        self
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

#[derive(Clone, Copy, Debug)]
pub enum AstNodeView<'a> {
    Block {
        children: &'a [AstNode],
    },
    If {
        guard: &'a AstExpr,
        then_node: &'a AstNode,
        else_node: Option<&'a AstNode>,
    },
    For {
        iterator: &'a Id,
        init: &'a AstExpr,
        condition: Option<&'a AstExpr>,
        increment: Option<&'a AstExpr>,
        body: &'a AstNode,
        is_degenerate: bool,
    },
    User {
        expr: &'a AstExpr,
    },
    Mark {
        id: &'a Id,
        node: &'a AstNode,
    },
}

#[derive(Clone, Debug)]
struct AstBuildState {
    context: Set,
    options: UnionMap,
    iterators: Vec<Id>,
    #[cfg(test)]
    schedule_node: Option<ScheduleNode>,
}

/// Persistent AST-build state. The active schedule cursor belongs to the code generator.
///
/// ```compile_fail
/// use isl::{AstBuild, Context, Set, SetSpace};
/// let ctx = Context::new();
/// let build = AstBuild::from_context(Set::universe(SetSpace::anonymous(&ctx, 0, 0)));
/// let _ = build.set_schedule_node(None);
/// ```
#[derive(Clone, Debug)]
pub struct AstBuild(Rc<AstBuildState>);

impl AstBuild {
    /// Creates build state with empty options and default outer iterators.
    ///
    /// # Panics
    ///
    /// Panics if the context set contains an unknown local division or is of another shape.
    #[must_use]
    #[track_caller]
    pub fn from_context(context: Set) -> Self {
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
    pub fn ctx(&self) -> &Context {
        self.context().ctx()
    }

    #[must_use]
    pub fn context(&self) -> &Set {
        &self.0.context
    }

    #[must_use]
    pub fn options(&self) -> &UnionMap {
        &self.0.options
    }

    #[must_use]
    pub fn iterators(&self) -> &[Id] {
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
    pub fn set_context(mut self, context: Set) -> Self {
        self.ctx().assert_same(context.ctx());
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

    /// Replace the option maps used for code generation.
    ///
    /// # Panics
    ///
    /// Panics if the options belong to a different context.
    #[must_use]
    #[track_caller]
    pub fn set_options(mut self, options: UnionMap) -> Self {
        self.ctx().assert_same(options.ctx());
        crate::cow::make_mut(&mut self.0).options = options;
        self
    }

    /// Replaces the inner iterators while retaining the outer iterator prefix.
    ///
    /// # Panics
    ///
    /// Panics if an iterator belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn set_iterators(mut self, iterators: impl IntoIterator<Item = Id>) -> Self {
        let iterators: Vec<_> = iterators.into_iter().collect();
        for id in &iterators {
            self.ctx().assert_same(id.ctx());
        }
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
    fn set_schedule_node(mut self, node: Option<ScheduleNode>) -> Self {
        if let Some(node) = &node {
            validate_ast_build_schedule(self.context(), node);
        }
        crate::cow::make_mut(&mut self.0).schedule_node = node;
        self
    }
}

#[cfg(test)]
#[track_caller]
fn validate_ast_build_schedule(context: &Set, node: &ScheduleNode) {
    context.ctx().assert_same(node.ctx());
    assert_eq!(
        node.kind(),
        ScheduleNodeKind::Band,
        "AST build schedule node must be a band"
    );
    assert_eq!(
        &context.space().clone().params(),
        node.schedule().parameter_space(),
        "AST build schedule node has incompatible parameters"
    );
}

#[track_caller]
fn default_iterators(context: &Set) -> Vec<Id> {
    assert!(
        context
            .basic_sets()
            .all(|basic| basic.local_space().divs_known()),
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

fn generated_iterator_id(space: &crate::Space, position: usize) -> Id {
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

fn parameter_has_name(space: &crate::Space, name: &str) -> bool {
    (0..space.n_param())
        .any(|position| space.dim_id(SpaceDim::Param, position).and_then(Id::name) == Some(name))
}

/// AST print configuration associated with a context.
#[derive(Clone, Debug)]
pub struct AstPrintOptions(Context);

impl AstPrintOptions {
    #[must_use]
    pub fn new(ctx: &Context) -> Self {
        Self(ctx.clone())
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::assert_panics;
    use crate::{
        BasicSet, LocalSpace, Map, MapSpace, MultiUnionPwAff, Schedule, SetSpace, Space,
        UnionPwAff, UnionSet,
    };

    fn set_space(space: Space) -> SetSpace {
        SetSpace::try_from_space(space).expect("set space")
    }

    fn option(ctx: &Context, name: &str) -> UnionMap {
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
                assert_eq!(integer, &value);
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

            let empty = AstBuild::from_context(context);
            let configured = empty.clone().set_options(options.clone());
            assert!(configured.options().plain_is_equal(&options));
            assert!(empty.options().is_empty());

            let replacement = option(&ctx, "unroll");
            let replaced = configured.clone().set_options(replacement.clone());
            assert!(replaced.options().plain_is_equal(&replacement));
            assert!(configured.options().plain_is_equal(&options));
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
            assert_eq!(build.iterators().len(), 2);
            assert_eq!(build.iterators()[0], named);
            assert_eq!(build.iterators()[1].name(), Some("c1_0"));

            let unnamed = AstBuild::from_context(Set::universe(set_space(ctx.set_space(0, 2))));
            assert_eq!(unnamed.iterators()[0].name(), Some("c0"));
            assert_eq!(unnamed.iterators()[1].name(), Some("c1"));

            let print = AstPrintOptions::new(&ctx);
            ctx.set_ast_print_outermost_block(false);
            ctx.set_ast_print_macro_once(true);
            assert!(print.ctx().same_context(&ctx));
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
            let replacement = option(&ctx, "unknown");
            let configured = configured.set_options(replacement.clone());
            assert!(configured.options().plain_is_equal(&replacement));
            assert!(preserved.options().plain_is_equal(&option(&ctx, "unroll")));
        });
    }

    #[test]
    fn ast_build_rejects_unknown_context_divisions() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1)).add_unknown();
            let context = Set::from_basic_set(BasicSet::from_local_space(local));
            assert_panics(|| {
                let _ = AstBuild::from_context(context);
            });
        });
    }

    #[test]
    fn for_node_retains_every_same_context_operand() {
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
            assert!(actual_init.ctx().same_context(&ctx));
            assert_eq!(actual_condition.map(AstExpr::kind), Some(condition.kind()));
            assert_eq!(actual_increment.map(AstExpr::kind), Some(increment.kind()));
            assert_eq!(actual_body.kind(), body.kind());
            assert!(!is_degenerate);
        });
    }
}
