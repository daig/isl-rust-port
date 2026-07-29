use crate::basic_map::BasicMapData;
use crate::formula::ParsedExpr;
use crate::native_relation::RelationData;
use crate::relation::{MapCore, TupleShape, input_var, output_var, set_var};
use crate::scanner::{
    ScanCall, ScanDomain, ScanPlan, ScanStatement, affine_expression as scan_affine_expression,
    local_expressions as scan_local_expressions, plan_scan,
};
use crate::tuple::{Dyn, TupleSpec};
use crate::{Context, Id, IntoVal, Schedule, Set, Space, SpaceDim, UnionMap, UnionSet, Val};
use rug::Integer;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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
    FloorDiv,
    PositiveDiv,
    PositiveMod,
    ZeroMod,
    Cond,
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AstExprKind {
    Op,
    Id,
    Int,
}

#[derive(Clone, PartialEq)]
enum AstExprData {
    Op(AstOp, Vec<AstExpr>),
    Id(Id),
    Int(Val),
}

#[derive(Clone)]
#[must_use]
pub struct AstExpr {
    ctx: Context,
    data: Rc<AstExprData>,
}

impl PartialEq for AstExpr {
    fn eq(&self, other: &Self) -> bool {
        self.data == other.data
    }
}

impl AstExpr {
    pub fn from_val(value: Val) -> Self {
        Self {
            ctx: value.ctx().clone(),
            data: Rc::new(AstExprData::Int(value)),
        }
    }

    pub fn from_id(id: Id) -> Self {
        Self {
            ctx: id.ctx().clone(),
            data: Rc::new(AstExprData::Id(id)),
        }
    }

    pub fn integer(ctx: &Context, value: impl IntoVal) -> Self {
        Self::from_val(value.into_val(ctx))
    }

    pub fn operation(op: AstOp, arguments: impl IntoIterator<Item = AstExpr>) -> Self {
        let arguments = arguments.into_iter().collect::<Vec<_>>();
        let ctx = arguments
            .first()
            .expect("AST operations require at least one argument")
            .ctx
            .clone();
        for argument in &arguments {
            ctx.assert_same(argument.ctx());
        }
        Self {
            ctx,
            data: Rc::new(AstExprData::Op(op, arguments)),
        }
    }

    pub fn call(function: AstExpr, arguments: impl IntoIterator<Item = AstExpr>) -> Self {
        Self::operation(AstOp::Call, std::iter::once(function).chain(arguments))
    }

    pub fn access(array: AstExpr, indices: impl IntoIterator<Item = AstExpr>) -> Self {
        Self::operation(AstOp::Access, std::iter::once(array).chain(indices))
    }

    pub fn address_of(expression: AstExpr) -> Self {
        Self::operation(AstOp::AddressOf, [expression])
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn kind(&self) -> AstExprKind {
        match self.data.as_ref() {
            AstExprData::Op(_, _) => AstExprKind::Op,
            AstExprData::Id(_) => AstExprKind::Id,
            AstExprData::Int(_) => AstExprKind::Int,
        }
    }

    pub fn op(&self) -> Option<AstOp> {
        match self.data.as_ref() {
            AstExprData::Op(op, _) => Some(*op),
            _ => None,
        }
    }

    pub fn argument_count(&self) -> usize {
        match self.data.as_ref() {
            AstExprData::Op(_, arguments) => arguments.len(),
            _ => 0,
        }
    }

    pub fn argument(&self, position: usize) -> Option<AstExpr> {
        match self.data.as_ref() {
            AstExprData::Op(_, arguments) => arguments.get(position).cloned(),
            _ => None,
        }
    }

    pub fn set_argument(mut self, position: usize, argument: AstExpr) -> Self {
        self.ctx.assert_same(argument.ctx());
        let AstExprData::Op(_, arguments) = Rc::make_mut(&mut self.data) else {
            panic!("only AST operation expressions have arguments");
        };
        *arguments
            .get_mut(position)
            .expect("AST expression argument out of bounds") = argument;
        self
    }

    pub fn id(&self) -> Option<Id> {
        match self.data.as_ref() {
            AstExprData::Id(id) => Some(id.clone()),
            _ => None,
        }
    }

    pub fn value(&self) -> Option<Val> {
        match self.data.as_ref() {
            AstExprData::Int(value) => Some(value.clone()),
            _ => None,
        }
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self == other
    }

    pub fn to_c_string(&self) -> String {
        format_ast_expr(self, 0)
    }
}

pub struct AstOpExprRef<'a>(&'a AstExpr);

impl AstOpExprRef<'_> {
    pub fn as_expr(&self) -> &AstExpr {
        self.0
    }

    pub fn op(&self) -> AstOp {
        self.0.op().unwrap()
    }

    pub fn n_args(&self) -> usize {
        self.0.argument_count()
    }

    pub fn arg(&self, position: usize) -> AstExpr {
        self.0
            .argument(position)
            .expect("AST argument out of bounds")
    }
}

pub struct AstIdExprRef<'a>(&'a AstExpr);

impl AstIdExprRef<'_> {
    pub fn as_expr(&self) -> &AstExpr {
        self.0
    }

    pub fn id(&self) -> Id {
        self.0.id().unwrap()
    }
}

pub struct AstIntExprRef<'a>(&'a AstExpr);

impl AstIntExprRef<'_> {
    pub fn as_expr(&self) -> &AstExpr {
        self.0
    }

    pub fn value(&self) -> Val {
        self.0.value().unwrap()
    }
}

pub enum AstExprView<'a> {
    Op(AstOpExprRef<'a>),
    Id(AstIdExprRef<'a>),
    Int(AstIntExprRef<'a>),
}

#[must_use]
pub struct AstOpExpr(AstExpr);

impl AstOpExpr {
    pub fn as_expr(&self) -> &AstExpr {
        &self.0
    }

    pub fn into_expr(self) -> AstExpr {
        self.0
    }

    pub fn set_arg(self, position: usize, argument: AstExpr) -> Self {
        Self(self.0.set_argument(position, argument))
    }
}

#[must_use]
pub struct AstIdExpr(AstExpr);

impl AstIdExpr {
    pub fn as_expr(&self) -> &AstExpr {
        &self.0
    }

    pub fn into_expr(self) -> AstExpr {
        self.0
    }
}

#[must_use]
pub struct AstIntExpr(AstExpr);

impl AstIntExpr {
    pub fn as_expr(&self) -> &AstExpr {
        &self.0
    }

    pub fn into_expr(self) -> AstExpr {
        self.0
    }
}

pub enum AstExprOwned {
    Op(AstOpExpr),
    Id(AstIdExpr),
    Int(AstIntExpr),
}

impl AstExpr {
    pub fn view(&self) -> AstExprView<'_> {
        match self.kind() {
            AstExprKind::Op => AstExprView::Op(AstOpExprRef(self)),
            AstExprKind::Id => AstExprView::Id(AstIdExprRef(self)),
            AstExprKind::Int => AstExprView::Int(AstIntExprRef(self)),
        }
    }

    pub fn into_kind(self) -> AstExprOwned {
        match self.kind() {
            AstExprKind::Op => AstExprOwned::Op(AstOpExpr(self)),
            AstExprKind::Id => AstExprOwned::Id(AstIdExpr(self)),
            AstExprKind::Int => AstExprOwned::Int(AstIntExpr(self)),
        }
    }

    pub fn as_op(&self) -> Option<AstOpExprRef<'_>> {
        (self.kind() == AstExprKind::Op).then_some(AstOpExprRef(self))
    }

    pub fn try_into_op(self) -> Result<AstOpExpr, crate::KindDowncastError<AstExpr, AstExprKind>> {
        let actual = self.kind();
        if actual == AstExprKind::Op {
            Ok(AstOpExpr(self))
        } else {
            Err(crate::KindDowncastError {
                value: self,
                expected: AstExprKind::Op,
                actual,
            })
        }
    }
}

impl Add for AstExpr {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        Self::operation(AstOp::Add, [self, rhs])
    }
}

impl Sub for AstExpr {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        Self::operation(AstOp::Sub, [self, rhs])
    }
}

impl Mul for AstExpr {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self::Output {
        Self::operation(AstOp::Mul, [self, rhs])
    }
}

impl Neg for AstExpr {
    type Output = Self;
    fn neg(self) -> Self::Output {
        Self::operation(AstOp::Minus, [self])
    }
}

impl fmt::Display for AstExpr {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.to_c_string())
    }
}

impl fmt::Debug for AstExpr {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("AstExpr")
            .field(&self.to_c_string())
            .finish()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AstNodeKind {
    For,
    If,
    Block,
    Mark,
    User,
}

#[derive(Clone, PartialEq)]
enum AstNodeData {
    For {
        iterator: AstExpr,
        init: AstExpr,
        condition: AstExpr,
        increment: AstExpr,
        body: AstNode,
    },
    If {
        condition: AstExpr,
        then_node: AstNode,
        else_node: Option<AstNode>,
    },
    Block(Vec<AstNode>),
    Mark {
        id: Id,
        node: AstNode,
    },
    User(AstExpr),
}

#[derive(Clone)]
#[must_use]
pub struct AstNode {
    ctx: Context,
    data: Rc<AstNodeData>,
    annotation: Option<Id>,
}

impl PartialEq for AstNode {
    fn eq(&self, other: &Self) -> bool {
        self.data == other.data && self.annotation == other.annotation
    }
}

impl AstNode {
    pub fn user(expression: AstExpr) -> Self {
        Self {
            ctx: expression.ctx().clone(),
            data: Rc::new(AstNodeData::User(expression)),
            annotation: None,
        }
    }

    pub fn block(children: impl IntoIterator<Item = AstNode>) -> Self {
        let children = children.into_iter().collect::<Vec<_>>();
        let ctx = children
            .first()
            .expect("AST blocks require at least one child")
            .ctx
            .clone();
        for child in &children {
            ctx.assert_same(child.ctx());
        }
        Self {
            ctx,
            data: Rc::new(AstNodeData::Block(children)),
            annotation: None,
        }
    }

    pub fn if_node(condition: AstExpr, then_node: AstNode, else_node: Option<AstNode>) -> Self {
        condition.ctx().assert_same(then_node.ctx());
        if let Some(otherwise) = &else_node {
            condition.ctx().assert_same(otherwise.ctx());
        }
        Self {
            ctx: condition.ctx().clone(),
            data: Rc::new(AstNodeData::If {
                condition,
                then_node,
                else_node,
            }),
            annotation: None,
        }
    }

    pub fn for_node(
        iterator: AstExpr,
        init: AstExpr,
        condition: AstExpr,
        increment: AstExpr,
        body: AstNode,
    ) -> Self {
        iterator.ctx().assert_same(init.ctx());
        iterator.ctx().assert_same(condition.ctx());
        iterator.ctx().assert_same(increment.ctx());
        iterator.ctx().assert_same(body.ctx());
        Self {
            ctx: iterator.ctx().clone(),
            data: Rc::new(AstNodeData::For {
                iterator,
                init,
                condition,
                increment,
                body,
            }),
            annotation: None,
        }
    }

    pub fn mark(id: Id, node: AstNode) -> Self {
        id.ctx().assert_same(node.ctx());
        Self {
            ctx: id.ctx().clone(),
            data: Rc::new(AstNodeData::Mark { id, node }),
            annotation: None,
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn kind(&self) -> AstNodeKind {
        match self.data.as_ref() {
            AstNodeData::For { .. } => AstNodeKind::For,
            AstNodeData::If { .. } => AstNodeKind::If,
            AstNodeData::Block(_) => AstNodeKind::Block,
            AstNodeData::Mark { .. } => AstNodeKind::Mark,
            AstNodeData::User(_) => AstNodeKind::User,
        }
    }

    pub fn with_annotation(mut self, annotation: Id) -> Self {
        self.ctx.assert_same(annotation.ctx());
        self.annotation = Some(annotation);
        self
    }

    pub fn annotation(&self) -> Option<Id> {
        self.annotation.clone()
    }

    pub fn iterator(&self) -> Option<AstExpr> {
        match self.data.as_ref() {
            AstNodeData::For { iterator, .. } => Some(iterator.clone()),
            _ => None,
        }
    }

    pub fn init(&self) -> Option<AstExpr> {
        match self.data.as_ref() {
            AstNodeData::For { init, .. } => Some(init.clone()),
            _ => None,
        }
    }

    pub fn condition(&self) -> Option<AstExpr> {
        match self.data.as_ref() {
            AstNodeData::For { condition, .. } | AstNodeData::If { condition, .. } => {
                Some(condition.clone())
            }
            _ => None,
        }
    }

    pub fn increment(&self) -> Option<AstExpr> {
        match self.data.as_ref() {
            AstNodeData::For { increment, .. } => Some(increment.clone()),
            _ => None,
        }
    }

    pub fn body(&self) -> Option<AstNode> {
        match self.data.as_ref() {
            AstNodeData::For { body, .. } => Some(body.clone()),
            AstNodeData::Mark { node, .. } => Some(node.clone()),
            _ => None,
        }
    }

    pub fn then_node(&self) -> Option<AstNode> {
        match self.data.as_ref() {
            AstNodeData::If { then_node, .. } => Some(then_node.clone()),
            _ => None,
        }
    }

    pub fn else_node(&self) -> Option<AstNode> {
        match self.data.as_ref() {
            AstNodeData::If { else_node, .. } => else_node.clone(),
            _ => None,
        }
    }

    pub fn children(&self) -> impl ExactSizeIterator<Item = &AstNode> {
        match self.data.as_ref() {
            AstNodeData::Block(children) => children.as_slice(),
            _ => &[],
        }
        .iter()
    }

    pub fn mark_id(&self) -> Option<Id> {
        match self.data.as_ref() {
            AstNodeData::Mark { id, .. } => Some(id.clone()),
            _ => None,
        }
    }

    pub fn user_expression(&self) -> Option<AstExpr> {
        match self.data.as_ref() {
            AstNodeData::User(expression) => Some(expression.clone()),
            _ => None,
        }
    }

    pub fn descendants(&self) -> impl Iterator<Item = AstNode> {
        let mut descendants = Vec::new();
        collect_ast_descendants(self, &mut descendants);
        descendants.into_iter()
    }

    pub fn map_descendants_bottom_up(self, mut transform: impl FnMut(AstNode) -> AstNode) -> Self {
        map_ast_bottom_up(self, &mut transform)
    }

    pub fn to_c_string(&self) -> String {
        let mut output = String::new();
        if let AstNodeData::Block(children) = self.data.as_ref() {
            for child in children {
                format_ast_node(child, 0, &mut output);
            }
        } else {
            format_ast_node(self, 0, &mut output);
        }
        output
    }
}

macro_rules! ast_node_refinement {
    ($owned:ident, $borrowed:ident) => {
        pub struct $borrowed<'a>(&'a AstNode);

        impl $borrowed<'_> {
            pub fn as_node(&self) -> &AstNode {
                self.0
            }
        }

        #[must_use]
        pub struct $owned(AstNode);

        impl $owned {
            pub fn as_node(&self) -> &AstNode {
                &self.0
            }

            pub fn into_node(self) -> AstNode {
                self.0
            }
        }
    };
}

ast_node_refinement!(ForNode, ForNodeRef);
ast_node_refinement!(IfNode, IfNodeRef);
ast_node_refinement!(BlockNode, BlockNodeRef);
ast_node_refinement!(MarkNode, MarkNodeRef);
ast_node_refinement!(UserNode, UserNodeRef);

impl ForNodeRef<'_> {
    pub fn iterator(&self) -> AstExpr {
        self.0.iterator().unwrap()
    }

    pub fn init(&self) -> AstExpr {
        self.0.init().unwrap()
    }

    pub fn condition(&self) -> AstExpr {
        self.0.condition().unwrap()
    }

    pub fn increment(&self) -> AstExpr {
        self.0.increment().unwrap()
    }

    pub fn body(&self) -> AstNode {
        self.0.body().unwrap()
    }
}

impl IfNodeRef<'_> {
    pub fn condition(&self) -> AstExpr {
        self.0.condition().unwrap()
    }

    pub fn then_node(&self) -> AstNode {
        self.0.then_node().unwrap()
    }

    pub fn else_node(&self) -> Option<AstNode> {
        self.0.else_node()
    }
}

impl BlockNodeRef<'_> {
    pub fn children(&self) -> impl ExactSizeIterator<Item = &AstNode> {
        self.0.children()
    }
}

impl MarkNodeRef<'_> {
    pub fn id(&self) -> Id {
        self.0.mark_id().unwrap()
    }

    pub fn node(&self) -> AstNode {
        self.0.body().unwrap()
    }
}

impl UserNodeRef<'_> {
    pub fn expression(&self) -> AstExpr {
        self.0.user_expression().unwrap()
    }
}

pub enum AstNodeView<'a> {
    For(ForNodeRef<'a>),
    If(IfNodeRef<'a>),
    Block(BlockNodeRef<'a>),
    Mark(MarkNodeRef<'a>),
    User(UserNodeRef<'a>),
}

pub enum AstNodeOwned {
    For(ForNode),
    If(IfNode),
    Block(BlockNode),
    Mark(MarkNode),
    User(UserNode),
}

impl AstNode {
    pub fn view(&self) -> AstNodeView<'_> {
        match self.kind() {
            AstNodeKind::For => AstNodeView::For(ForNodeRef(self)),
            AstNodeKind::If => AstNodeView::If(IfNodeRef(self)),
            AstNodeKind::Block => AstNodeView::Block(BlockNodeRef(self)),
            AstNodeKind::Mark => AstNodeView::Mark(MarkNodeRef(self)),
            AstNodeKind::User => AstNodeView::User(UserNodeRef(self)),
        }
    }

    pub fn into_kind(self) -> AstNodeOwned {
        match self.kind() {
            AstNodeKind::For => AstNodeOwned::For(ForNode(self)),
            AstNodeKind::If => AstNodeOwned::If(IfNode(self)),
            AstNodeKind::Block => AstNodeOwned::Block(BlockNode(self)),
            AstNodeKind::Mark => AstNodeOwned::Mark(MarkNode(self)),
            AstNodeKind::User => AstNodeOwned::User(UserNode(self)),
        }
    }

    pub fn as_for(&self) -> Option<ForNodeRef<'_>> {
        (self.kind() == AstNodeKind::For).then_some(ForNodeRef(self))
    }

    pub fn try_into_for(self) -> Result<ForNode, crate::KindDowncastError<AstNode, AstNodeKind>> {
        let actual = self.kind();
        if actual == AstNodeKind::For {
            Ok(ForNode(self))
        } else {
            Err(crate::KindDowncastError {
                value: self,
                expected: AstNodeKind::For,
                actual,
            })
        }
    }
}

impl fmt::Display for AstNode {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.to_c_string())
    }
}

impl fmt::Debug for AstNode {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("AstNode")
            .field(&self.to_c_string())
            .finish()
    }
}

#[derive(Clone)]
#[must_use]
pub struct AstBuild {
    ctx: Context,
    context: Option<Set<Dyn>>,
    options: Option<UnionMap<Dyn, Dyn>>,
    schedule_options: Option<UnionSet<Dyn>>,
    iterators: Vec<Id>,
}

impl AstBuild {
    pub fn new(ctx: &Context) -> Self {
        Self {
            ctx: ctx.clone(),
            context: None,
            options: None,
            schedule_options: None,
            iterators: Vec::new(),
        }
    }

    pub fn from_context(context: Set<Dyn>) -> Self {
        Self {
            ctx: context.ctx().clone(),
            context: Some(context),
            options: None,
            schedule_options: None,
            iterators: Vec::new(),
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn restrict(mut self, context: Set<Dyn>) -> Self {
        self.ctx.assert_same(context.ctx());
        self.context = Some(match self.context {
            Some(existing) => existing.intersect(context),
            None => context,
        });
        self
    }

    pub fn set_options(mut self, options: UnionMap<Dyn, Dyn>) -> Self {
        self.ctx.assert_same(options.ctx());
        self.options = Some(options);
        self
    }

    pub fn set_schedule_options(mut self, options: UnionSet<Dyn>) -> Self {
        self.ctx.assert_same(options.ctx());
        self.schedule_options = Some(options);
        self
    }

    pub fn set_iterators(mut self, iterators: impl IntoIterator<Item = Id>) -> Self {
        let iterators = iterators.into_iter().collect::<Vec<_>>();
        for iterator in &iterators {
            self.ctx.assert_same(iterator.ctx());
        }
        self.iterators = iterators;
        self
    }

    pub fn node_from_schedule<S: TupleSpec>(&self, schedule: Schedule<S>) -> AstNode {
        self.ctx.assert_same(schedule.ctx());
        self.node_from_schedule_map(schedule.get_map())
    }

    pub fn node_from_schedule_map<S: TupleSpec, T: TupleSpec>(
        &self,
        schedule: UnionMap<S, T>,
    ) -> AstNode {
        self.ctx.assert_same(schedule.ctx());
        build_schedule_map(self, &schedule)
            .expect("native AST scan requires a bounded affine schedule")
    }
    pub fn try_node_from_schedule<S: TupleSpec, E>(
        &self,
        schedule: Schedule<S>,
        mut at_each_domain: impl FnMut(AstNode, &AstBuild) -> Result<AstNode, E>,
    ) -> Result<AstNode, E> {
        let node = self.node_from_schedule(schedule);
        map_user_nodes(node, self, &mut at_each_domain)
    }
}

fn map_core_names(core: &MapCore) -> Vec<String> {
    core.params
        .iter()
        .cloned()
        .chain((0..core.domain.arity()).map(input_var))
        .chain((0..core.range.arity()).map(output_var))
        .collect()
}
fn expression_contains_output(expression: &ParsedExpr) -> bool {
    let mut variables = BTreeSet::new();
    expression.variables(&mut variables);
    variables
        .iter()
        .any(|variable| variable.starts_with("@out"))
}

fn build_schedule_map<S: TupleSpec, T: TupleSpec>(
    build: &AstBuild,
    schedule: &UnionMap<S, T>,
) -> Option<AstNode> {
    build_schedule_map_with_scanner(build, schedule)
}

fn build_schedule_map_with_scanner<S: TupleSpec, T: TupleSpec>(
    build: &AstBuild,
    schedule: &UnionMap<S, T>,
) -> Option<AstNode> {
    if schedule.cores.is_empty() {
        return Some(AstNode::block([]));
    }
    let selected = selected_schedule_positions(schedule);
    let statements = schedule
        .cores
        .iter()
        .enumerate()
        .map(|(order, core)| scanner_inputs(core, order, &selected))
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .flatten()
        .collect();
    let statements = split_at_separation_classes(build, schedule, &selected, statements);
    let context = scanner_context(build, schedule, &selected)?;
    let iterators = selected.iter().copied().map(set_var).collect::<Vec<_>>();
    let plan = plan_scan(&iterators, statements, context.clone())
        .unwrap_or_else(|error| panic!("native AST scan failed: {error}"));
    let replacements = selected
        .iter()
        .copied()
        .map(|position| (set_var(position), format!("c{position}")))
        .collect::<BTreeMap<_, _>>();
    Some(lower_scan_plan(build, &plan, &replacements, &context))
}

fn selected_schedule_positions<S: TupleSpec, T: TupleSpec>(
    schedule: &UnionMap<S, T>,
) -> Vec<usize> {
    let arity = schedule.cores.first().map_or(0, |core| core.range.arity());
    (0..arity).collect()
}
fn split_at_separation_classes<S: TupleSpec, T: TupleSpec>(
    build: &AstBuild,
    schedule: &UnionMap<S, T>,
    selected: &[usize],
    mut statements: Vec<ScanStatement>,
) -> Vec<ScanStatement> {
    let Some(schedule_core) = schedule.cores.first() else {
        return statements;
    };
    let Some(options) = &build.options else {
        return statements;
    };
    let names = schedule_core
        .params
        .iter()
        .cloned()
        .chain(selected.iter().copied().map(set_var))
        .collect::<Vec<_>>();
    for option in options
        .cores
        .iter()
        .filter(|core| matches!(core.range, TupleShape::Pair(_, _)))
    {
        if option.domain.arity() != selected.len() {
            continue;
        }
        let relation = option
            .relation
            .clone()
            .align_parameters(
                &option.params,
                &schedule_core.params,
                Space::map(
                    &build.ctx,
                    schedule_core.params.len(),
                    option.domain.arity(),
                    option.range.arity(),
                ),
            )
            .project_out(SpaceDim::Out, 0, option.range.arity())
            .reset_space(Space::set(
                &build.ctx,
                schedule_core.params.len(),
                selected.len(),
            ));
        let class = ScanDomain::new(relation, names.clone(), schedule_core.params.len());
        let mut split = Vec::new();
        for statement in statements {
            let inside = statement.domain.intersect(&class);
            let outside = statement.domain.subtract(&class);
            if !inside.is_empty() {
                split.push(ScanStatement {
                    domain: inside,
                    call: statement.call.clone(),
                });
            }
            if !outside.is_empty() {
                split.push(ScanStatement {
                    domain: outside,
                    call: statement.call,
                });
            }
        }
        statements = split;
    }
    statements
}

fn scanner_context<S: TupleSpec, T: TupleSpec>(
    build: &AstBuild,
    schedule: &UnionMap<S, T>,
    selected: &[usize],
) -> Option<ScanDomain> {
    let core = schedule.cores.first()?;
    let names = core
        .params
        .iter()
        .cloned()
        .chain(selected.iter().copied().map(set_var))
        .collect::<Vec<_>>();
    let Some(context) = build.context.as_ref().map(|context| context.core.as_ref()) else {
        return Some(ScanDomain::universe(&build.ctx, names, core.params.len()));
    };
    let context_arity = context.tuple.arity();
    let full_arity = core.range.arity();
    let aligned_space = Space::set(&build.ctx, core.params.len(), context_arity);
    let mut relation =
        context
            .relation
            .clone()
            .align_parameters(&context.params, &core.params, aligned_space);
    if context_arity == full_arity {
        for position in (0..full_arity).rev() {
            if !selected.contains(&position) {
                relation = relation.project_out(SpaceDim::Set, position, 1);
            }
        }
    } else if context_arity == 0 {
        relation = relation.insert_dims(SpaceDim::Set, 0, selected.len());
    } else if context_arity != selected.len() {
        return None;
    }
    let relation = relation.reset_space(Space::set(&build.ctx, core.params.len(), selected.len()));
    Some(ScanDomain::new(relation, names, core.params.len()))
}

fn scale_expr(coefficient: Integer, expression: ParsedExpr) -> ParsedExpr {
    if coefficient == 0 {
        ParsedExpr::integer(0)
    } else if coefficient == 1 {
        expression
    } else if coefficient == -1 {
        ParsedExpr::Neg(Box::new(expression)).simplify()
    } else {
        ParsedExpr::Mul(
            Box::new(ParsedExpr::Const(coefficient)),
            Box::new(expression),
        )
        .simplify()
    }
}

fn scanner_inputs(core: &MapCore, order: usize, selected: &[usize]) -> Option<Vec<ScanStatement>> {
    core.relation
        .parts()
        .iter()
        .map(|part| scanner_input(core, order, part, selected))
        .collect()
}

fn scanner_input(
    core: &MapCore,
    order: usize,
    part: &BasicMapData,
    selected: &[usize],
) -> Option<ScanStatement> {
    let visible_names = map_core_names(core);
    let input_names = (0..core.domain.arity()).map(input_var).collect::<Vec<_>>();
    let solutions = solve_schedule_inputs_native(part, &visible_names, &input_names)?;
    let output_replacements = selected
        .iter()
        .copied()
        .map(|position| (output_var(position), ParsedExpr::var(set_var(position))))
        .collect::<BTreeMap<_, _>>();
    let arguments = input_names
        .iter()
        .map(|name| {
            solutions
                .get(name)
                .map(|value| value.substitute(&output_replacements))
        })
        .collect::<Option<Vec<_>>>()?;
    if arguments.iter().any(expression_contains_output) {
        return None;
    }

    let mut relation = RelationData::from_basic(part.clone());
    if !input_names.is_empty() {
        relation = relation.project_out(SpaceDim::In, 0, input_names.len());
    }
    for position in (0..core.range.arity()).rev() {
        if !selected.contains(&position) {
            relation = relation.project_out(SpaceDim::Out, position, 1);
        }
    }
    let names = core
        .params
        .iter()
        .cloned()
        .chain(selected.iter().copied().map(set_var))
        .collect::<Vec<_>>();
    relation = relation.reset_space(Space::set(
        core.relation.space().ctx(),
        core.params.len(),
        selected.len(),
    ));
    Some(ScanStatement {
        domain: ScanDomain::new(relation, names, core.params.len()),
        call: ScanCall {
            statement: core.domain.tuple_name().unwrap_or("statement").to_owned(),
            order,
            arguments,
        },
    })
}

fn solve_schedule_inputs_native(
    part: &BasicMapData,
    visible_names: &[String],
    input_names: &[String],
) -> Option<BTreeMap<String, ParsedExpr>> {
    let locals = scan_local_expressions(part, visible_names)?;
    let mut variables = visible_names
        .iter()
        .cloned()
        .map(ParsedExpr::Var)
        .collect::<Vec<_>>();
    variables.extend(locals);
    let parameter_count = part.space().dim(SpaceDim::Param);
    let mut rows = Vec::<(Vec<Integer>, ParsedExpr)>::new();
    for equality in 0..part.equality_count() {
        let source = part.equalities().row(equality);
        let coefficients = (0..input_names.len())
            .map(|position| source[1 + parameter_count + position].clone())
            .collect::<Vec<_>>();
        if coefficients.iter().all(|coefficient| coefficient == &0) {
            continue;
        }
        let mut rest = source.to_vec();
        for position in 0..input_names.len() {
            rest[1 + parameter_count + position] = Integer::from(0);
        }
        let right =
            ParsedExpr::Neg(Box::new(scan_affine_expression(&rest, &variables)?)).simplify();
        if input_names.iter().any(|name| right.contains_variable(name)) {
            continue;
        }
        rows.push((coefficients, right));
    }
    solve_input_rows(rows, input_names)
}

fn solve_input_rows(
    mut rows: Vec<(Vec<Integer>, ParsedExpr)>,
    input_names: &[String],
) -> Option<BTreeMap<String, ParsedExpr>> {
    let mut pivot_rows = vec![None; input_names.len()];
    let mut rank = 0;
    for column in 0..input_names.len() {
        let pivot = (rank..rows.len()).find(|row| rows[*row].0[column] != 0)?;
        rows.swap(rank, pivot);
        let pivot_coefficient = rows[rank].0[column].clone();
        let pivot_right = rows[rank].1.clone();
        let pivot_values = rows[rank].0.clone();
        for row in rank + 1..rows.len() {
            let coefficient = rows[row].0[column].clone();
            if coefficient == 0 {
                continue;
            }
            for current in column..input_names.len() {
                rows[row].0[current] = pivot_coefficient.clone() * &rows[row].0[current]
                    - coefficient.clone() * &pivot_values[current];
            }
            rows[row].1 = ParsedExpr::Sub(
                Box::new(scale_expr(pivot_coefficient.clone(), rows[row].1.clone())),
                Box::new(scale_expr(coefficient, pivot_right.clone())),
            )
            .simplify();
        }
        pivot_rows[column] = Some(rank);
        rank += 1;
    }
    let mut solutions = BTreeMap::<String, ParsedExpr>::new();
    for column in (0..input_names.len()).rev() {
        let row = pivot_rows[column]?;
        let mut right = rows[row].1.clone();
        for later in column + 1..input_names.len() {
            let coefficient = rows[row].0[later].clone();
            if coefficient != 0 {
                right = ParsedExpr::Sub(
                    Box::new(right),
                    Box::new(scale_expr(
                        coefficient,
                        solutions.get(&input_names[later])?.clone(),
                    )),
                )
                .simplify();
            }
        }
        let coefficient = rows[row].0[column].clone();
        let value = if coefficient == 1 {
            right
        } else if coefficient == -1 {
            ParsedExpr::Neg(Box::new(right)).simplify()
        } else {
            ParsedExpr::ExactDiv(Box::new(right), Box::new(ParsedExpr::Const(coefficient)))
                .simplify()
        };
        solutions.insert(input_names[column].clone(), value);
    }
    Some(solutions)
}

fn lower_scan_block(
    build: &AstBuild,
    plans: &[ScanPlan],
    replacements: &BTreeMap<String, String>,
    facts: &ScanDomain,
) -> AstNode {
    if let Some(chain) = lower_exhaustive_guard_chain(build, plans, replacements, facts) {
        return chain;
    }
    let mut lowered = Vec::with_capacity(plans.len());
    let mut index = 0;
    while index < plans.len() {
        lowered.push(lower_scan_plan(build, &plans[index], replacements, facts));
        index += 1;
    }
    match lowered.len() {
        0 => AstNode {
            ctx: build.ctx.clone(),
            data: Rc::new(AstNodeData::Block(Vec::new())),
            annotation: None,
        },
        1 => lowered.pop().unwrap(),
        _ => AstNode::block(lowered),
    }
}

fn lower_exhaustive_guard_chain(
    build: &AstBuild,
    plans: &[ScanPlan],
    replacements: &BTreeMap<String, String>,
    facts: &ScanDomain,
) -> Option<AstNode> {
    if plans.len() < 2 {
        return None;
    }
    let guards = plans
        .iter()
        .map(|plan| match plan {
            ScanPlan::Guard(guard) => Some(guard),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let mut covered = guards[0].condition.clone();
    for guard in guards.iter().skip(1) {
        if !covered.intersect(&guard.condition).is_empty() {
            return None;
        }
        covered = covered.union(&guard.condition);
    }
    if !covered.equivalent(facts) {
        return None;
    }

    let mut remaining = facts.clone();
    let mut conditions = Vec::with_capacity(guards.len() - 1);
    let mut bodies = Vec::with_capacity(guards.len());
    for guard in guards {
        let guarded_facts = remaining.intersect(&guard.condition);
        let condition = guard.condition.gist(&remaining);
        let body = lower_scan_control_body(build, &guard.body, replacements, &guarded_facts);
        bodies.push(AstNode::block([body]));
        conditions.push(scan_domain_to_ast(&build.ctx, &condition, replacements));
        remaining = remaining.subtract(&guard.condition);
    }
    conditions.pop();
    let mut node = bodies.pop()?;
    while let (Some(condition), Some(body)) = (conditions.pop(), bodies.pop()) {
        node = AstNode::if_node(condition, body, Some(node));
    }
    Some(node)
}

fn lower_scan_control_body(
    build: &AstBuild,
    plan: &ScanPlan,
    replacements: &BTreeMap<String, String>,
    facts: &ScanDomain,
) -> AstNode {
    let body = lower_scan_plan(build, plan, replacements, facts);
    if body.kind() == AstNodeKind::User {
        body
    } else {
        AstNode::block([body])
    }
}

fn lower_scan_plan(
    build: &AstBuild,
    plan: &ScanPlan,
    replacements: &BTreeMap<String, String>,
    facts: &ScanDomain,
) -> AstNode {
    match plan {
        ScanPlan::Empty => lower_scan_block(build, &[], replacements, facts),
        ScanPlan::Block(plans) => lower_scan_block(build, plans, replacements, facts),
        ScanPlan::Call(call) => {
            let function = AstExpr::from_id(Id::new(&build.ctx, &call.statement));
            let arguments = call.arguments.iter().map(|argument| {
                expr_to_ast(&build.ctx, &argument.clone().simplify(), replacements)
            });
            AstNode::user(AstExpr::call(function, arguments))
        }
        ScanPlan::Guard(guard) => {
            let guarded_facts = facts.intersect(&guard.condition);
            AstNode::if_node(
                scan_domain_to_ast(&build.ctx, &guard.condition, replacements),
                lower_scan_control_body(build, &guard.body, replacements, &guarded_facts),
                None,
            )
        }
        ScanPlan::Loop(scan_loop) => {
            let iterator_name = replacements
                .get(&scan_loop.iterator)
                .map_or(scan_loop.iterator.as_str(), String::as_str);
            let iterator = AstExpr::from_id(Id::new(&build.ctx, iterator_name));
            let exclusive_upper = ParsedExpr::Add(
                Box::new(scan_loop.upper.clone()),
                Box::new(ParsedExpr::integer(1)),
            );
            let inclusive = expr_to_ast(
                &build.ctx,
                &scan_loop.upper.clone().simplify(),
                replacements,
            );
            let exclusive = expr_to_ast(&build.ctx, &exclusive_upper.simplify(), replacements);
            let (operation, upper) =
                if exclusive.to_c_string().len() < inclusive.to_c_string().len() {
                    (AstOp::Lt, exclusive)
                } else {
                    (AstOp::Le, inclusive)
                };
            let loop_facts = facts.clone();
            let body = lower_scan_plan(build, &scan_loop.body, replacements, &loop_facts);
            let body = if matches!(
                body.data.as_ref(),
                AstNodeData::If {
                    else_node: Some(_),
                    ..
                }
            ) {
                AstNode::block([body])
            } else {
                body
            };
            AstNode::for_node(
                iterator.clone(),
                expr_to_ast(
                    &build.ctx,
                    &scan_loop.lower.clone().simplify(),
                    replacements,
                ),
                AstExpr::operation(operation, [iterator, upper]),
                AstExpr::from_val(Val::from_integer(&build.ctx, scan_loop.stride.clone())),
                body,
            )
        }
    }
}

fn scan_domain_to_ast(
    ctx: &Context,
    domain: &ScanDomain,
    replacements: &BTreeMap<String, String>,
) -> AstExpr {
    if domain.names().is_empty() {
        return AstExpr::integer(ctx, (!domain.is_empty()) as i32);
    }
    let mut disjuncts = Vec::with_capacity(domain.relation().parts().len());
    for part in domain.relation().parts() {
        let locals = scan_local_expressions(part, domain.names()).unwrap_or_else(|| {
            panic!("native AST scan guard contains an unknown local division: {part:?}")
        });
        let mut variables = domain
            .names()
            .iter()
            .cloned()
            .map(ParsedExpr::Var)
            .collect::<Vec<_>>();
        variables.extend(locals);
        let mut conjuncts = Vec::with_capacity(part.equality_count() + part.inequality_count());
        for equality in 0..part.equality_count() {
            conjuncts.push(scan_row_to_ast(
                ctx,
                part.equalities().row(equality),
                domain.names(),
                &variables,
                replacements,
                AstOp::Eq,
            ));
        }
        for inequality in 0..part.inequality_count() {
            conjuncts.push(scan_row_to_ast(
                ctx,
                part.inequalities().row(inequality),
                domain.names(),
                &variables,
                replacements,
                AstOp::Ge,
            ));
        }
        disjuncts.push(match conjuncts.len() {
            0 => AstExpr::integer(ctx, 1),
            1 => conjuncts.pop().unwrap(),
            _ => AstExpr::operation(AstOp::And, conjuncts),
        });
    }
    match disjuncts.len() {
        0 => AstExpr::integer(ctx, 0),
        1 => disjuncts.pop().unwrap(),
        _ => AstExpr::operation(AstOp::Or, disjuncts),
    }
}

fn scan_row_to_ast(
    ctx: &Context,
    row: &[Integer],
    names: &[String],
    variables: &[ParsedExpr],
    replacements: &BTreeMap<String, String>,
    operation: AstOp,
) -> AstExpr {
    let selected = (0..names.len())
        .rev()
        .find(|position| row[1 + position] != 0);
    let Some(position) = selected else {
        let expression = scan_affine_expression(row, variables)
            .expect("native AST constraint row has invalid dimensions");
        return AstExpr::operation(
            operation,
            [
                expr_to_ast(ctx, &expression, replacements),
                AstExpr::integer(ctx, 0),
            ],
        );
    };

    let coefficient = row[1 + position].clone();
    let mut rest = row.to_vec();
    rest[1 + position] = Integer::from(0);
    let rest = scan_affine_expression(&rest, variables)
        .expect("native AST constraint row has invalid dimensions");
    let magnitude = coefficient.clone().abs();
    let variable = ParsedExpr::Var(names[position].clone());
    let left = expr_to_ast(ctx, &scale_expr(magnitude, variable), replacements);
    let (comparison, right) = if coefficient > 0 {
        let right = ParsedExpr::Neg(Box::new(rest)).simplify();
        (operation, expr_to_ast(ctx, &right, replacements))
    } else {
        let comparison = match operation {
            AstOp::Ge => AstOp::Le,
            AstOp::Le => AstOp::Ge,
            other => other,
        };
        (comparison, expr_to_ast(ctx, &rest, replacements))
    };
    AstExpr::operation(comparison, [left, right])
}

fn expr_to_ast(
    ctx: &Context,
    expression: &ParsedExpr,
    replacements: &BTreeMap<String, String>,
) -> AstExpr {
    match expression {
        ParsedExpr::Const(value) => AstExpr::from_val(Val::from_integer(ctx, value.clone())),
        ParsedExpr::Var(name) => AstExpr::from_id(Id::new(
            ctx,
            replacements.get(name).map_or(name.as_str(), String::as_str),
        )),
        ParsedExpr::Add(left, right) => {
            if let ParsedExpr::Const(value) = left.as_ref() {
                if value < &0 {
                    return AstExpr::operation(
                        AstOp::Sub,
                        [
                            expr_to_ast(ctx, right, replacements),
                            AstExpr::from_val(Val::from_integer(ctx, -value.clone())),
                        ],
                    );
                }
                return AstExpr::operation(
                    AstOp::Add,
                    [
                        expr_to_ast(ctx, right, replacements),
                        AstExpr::from_val(Val::from_integer(ctx, value.clone())),
                    ],
                );
            }
            AstExpr::operation(
                AstOp::Add,
                [
                    expr_to_ast(ctx, left, replacements),
                    expr_to_ast(ctx, right, replacements),
                ],
            )
        }
        ParsedExpr::Sub(left, right) => AstExpr::operation(
            AstOp::Sub,
            [
                expr_to_ast(ctx, left, replacements),
                expr_to_ast(ctx, right, replacements),
            ],
        ),
        ParsedExpr::Mul(left, right) => AstExpr::operation(
            AstOp::Mul,
            [
                expr_to_ast(ctx, left, replacements),
                expr_to_ast(ctx, right, replacements),
            ],
        ),
        ParsedExpr::ExactDiv(left, right) => AstExpr::operation(
            AstOp::Div,
            [
                expr_to_ast(ctx, left, replacements),
                expr_to_ast(ctx, right, replacements),
            ],
        ),
        ParsedExpr::FloorDiv(left, right) => AstExpr::operation(
            AstOp::FloorDiv,
            [
                expr_to_ast(ctx, left, replacements),
                expr_to_ast(ctx, right, replacements),
            ],
        ),
        ParsedExpr::Mod(left, right) => AstExpr::operation(
            AstOp::PositiveMod,
            [
                expr_to_ast(ctx, left, replacements),
                expr_to_ast(ctx, right, replacements),
            ],
        ),
        ParsedExpr::Min(values) => AstExpr::operation(
            AstOp::Min,
            values
                .iter()
                .map(|value| expr_to_ast(ctx, value, replacements)),
        ),
        ParsedExpr::Max(values) => AstExpr::operation(
            AstOp::Max,
            values
                .iter()
                .map(|value| expr_to_ast(ctx, value, replacements)),
        ),
        ParsedExpr::Neg(value) => {
            AstExpr::operation(AstOp::Minus, [expr_to_ast(ctx, value, replacements)])
        }
        ParsedExpr::NaN | ParsedExpr::Wildcard => AstExpr::integer(ctx, 0),
    }
}

fn format_ast_expr(expression: &AstExpr, parent_precedence: u8) -> String {
    let (text, precedence) = match expression.data.as_ref() {
        AstExprData::Id(id) => (id.name().to_owned(), 100),
        AstExprData::Int(value) => (value.to_string(), 100),
        AstExprData::Op(AstOp::Call, arguments) => {
            let function = format_ast_expr(&arguments[0], 100);
            let arguments = arguments[1..]
                .iter()
                .map(|argument| format_ast_expr(argument, 0))
                .collect::<Vec<_>>()
                .join(", ");
            (format!("{function}({arguments})"), 100)
        }
        AstExprData::Op(AstOp::Access, arguments) => {
            let array = format_ast_expr(&arguments[0], 100);
            let indices = arguments[1..]
                .iter()
                .map(|argument| format!("[{}]", format_ast_expr(argument, 0)))
                .collect::<String>();
            (format!("{array}{indices}"), 100)
        }
        AstExprData::Op(AstOp::Minus, arguments) => {
            (format!("-{}", format_ast_expr(&arguments[0], 80)), 80)
        }
        AstExprData::Op(AstOp::AddressOf, arguments) => {
            (format!("&{}", format_ast_expr(&arguments[0], 80)), 80)
        }
        AstExprData::Op(AstOp::Min | AstOp::Max, arguments) => {
            let name = if expression.op() == Some(AstOp::Min) {
                "min"
            } else {
                "max"
            };
            (
                format!(
                    "{name}({})",
                    arguments
                        .iter()
                        .map(|argument| format_ast_expr(argument, 0))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                100,
            )
        }
        AstExprData::Op(op @ (AstOp::Add | AstOp::Sub), arguments) => {
            let additive =
                |argument: &AstExpr| matches!(argument.op(), Some(AstOp::Add | AstOp::Sub));
            let left =
                format_ast_expr(&arguments[0], if additive(&arguments[0]) { 40 } else { 41 });
            let right_precedence = if *op == AstOp::Add && additive(&arguments[1]) {
                40
            } else {
                41
            };
            let right = format_ast_expr(&arguments[1], right_precedence);
            let operator = if *op == AstOp::Add { " + " } else { " - " };
            (format!("{left}{operator}{right}"), 40)
        }
        AstExprData::Op(op, arguments) => {
            let (operator, precedence) = match op {
                AstOp::Or | AstOp::OrElse => (" || ", 10),
                AstOp::And | AstOp::AndThen => (" && ", 20),
                AstOp::Eq => (" == ", 30),
                AstOp::Le => (" <= ", 30),
                AstOp::Lt => (" < ", 30),
                AstOp::Ge => (" >= ", 30),
                AstOp::Gt => (" > ", 30),
                AstOp::Add | AstOp::Sub => unreachable!(),
                AstOp::Mul => (" * ", 50),
                AstOp::Div | AstOp::FloorDiv | AstOp::PositiveDiv => (" / ", 50),
                AstOp::PositiveMod | AstOp::ZeroMod => (" % ", 40),
                _ => (", ", 5),
            };
            (
                arguments
                    .iter()
                    .map(|argument| format_ast_expr(argument, precedence + 1))
                    .collect::<Vec<_>>()
                    .join(operator),
                precedence,
            )
        }
    };
    if precedence < parent_precedence {
        format!("({text})")
    } else {
        text
    }
}

fn format_ast_node(node: &AstNode, indentation: usize, output: &mut String) {
    let prefix = "  ".repeat(indentation);
    match node.data.as_ref() {
        AstNodeData::User(expression) => {
            output.push_str(&format!("{prefix}{};\n", expression.to_c_string()));
        }
        AstNodeData::Block(children) => {
            output.push_str(&format!("{prefix}{{\n"));
            for child in children {
                format_ast_node(child, indentation + 1, output);
            }
            output.push_str(&format!("{prefix}}}\n"));
        }
        AstNodeData::For {
            iterator,
            init,
            condition,
            increment,
            body,
        } => {
            let header = format!(
                "{prefix}for (int {iterator} = {init}; {condition}; {iterator} += {increment})"
            );
            format_control_body(&header, body, indentation, output);
        }
        AstNodeData::If {
            condition,
            then_node,
            else_node,
        } => format_if_node(
            &prefix,
            condition,
            then_node,
            else_node.as_ref(),
            indentation,
            output,
        ),
        AstNodeData::Mark { id, node } => {
            output.push_str(&format!("{prefix}/* {} */\n", id.name()));
            format_ast_node(node, indentation, output);
        }
    }
}

fn format_if_node(
    prefix: &str,
    condition: &AstExpr,
    then_node: &AstNode,
    else_node: Option<&AstNode>,
    indentation: usize,
    output: &mut String,
) {
    let header = format!("{prefix}if ({condition})");
    format_control_body(&header, then_node, indentation, output);
    let Some(else_node) = else_node else {
        return;
    };
    let then_is_block = matches!(then_node.data.as_ref(), AstNodeData::Block(_));
    if then_is_block {
        debug_assert!(output.ends_with('\n'));
        output.pop();
    }
    if let AstNodeData::If {
        condition,
        then_node,
        else_node,
    } = else_node.data.as_ref()
    {
        let prefix = if then_is_block {
            " else ".to_owned()
        } else {
            format!("{}else ", "  ".repeat(indentation))
        };
        format_if_node(
            &prefix,
            condition,
            then_node,
            else_node.as_ref(),
            indentation,
            output,
        );
    } else {
        let header = if then_is_block {
            " else".to_owned()
        } else {
            format!("{}else", "  ".repeat(indentation))
        };
        format_control_body(&header, else_node, indentation, output);
    }
}

fn format_control_body(header: &str, body: &AstNode, indentation: usize, output: &mut String) {
    if let AstNodeData::Block(children) = body.data.as_ref() {
        output.push_str(header);
        output.push_str(" {\n");
        for child in children {
            format_ast_node(child, indentation + 1, output);
        }
        output.push_str(&format!("{}}}\n", "  ".repeat(indentation)));
    } else {
        output.push_str(header);
        output.push('\n');
        format_ast_node(body, indentation + 1, output);
    }
}

fn collect_ast_descendants(node: &AstNode, output: &mut Vec<AstNode>) {
    match node.data.as_ref() {
        AstNodeData::For { body, .. } | AstNodeData::Mark { node: body, .. } => {
            output.push(body.clone());
            collect_ast_descendants(body, output);
        }
        AstNodeData::If {
            then_node,
            else_node,
            ..
        } => {
            output.push(then_node.clone());
            collect_ast_descendants(then_node, output);
            if let Some(else_node) = else_node {
                output.push(else_node.clone());
                collect_ast_descendants(else_node, output);
            }
        }
        AstNodeData::Block(children) => {
            for child in children {
                output.push(child.clone());
                collect_ast_descendants(child, output);
            }
        }
        AstNodeData::User(_) => {}
    }
}

fn map_ast_bottom_up(node: AstNode, transform: &mut impl FnMut(AstNode) -> AstNode) -> AstNode {
    let data = match node.data.as_ref() {
        AstNodeData::For {
            iterator,
            init,
            condition,
            increment,
            body,
        } => AstNodeData::For {
            iterator: iterator.clone(),
            init: init.clone(),
            condition: condition.clone(),
            increment: increment.clone(),
            body: map_ast_bottom_up(body.clone(), transform),
        },
        AstNodeData::If {
            condition,
            then_node,
            else_node,
        } => AstNodeData::If {
            condition: condition.clone(),
            then_node: map_ast_bottom_up(then_node.clone(), transform),
            else_node: else_node
                .clone()
                .map(|node| map_ast_bottom_up(node, transform)),
        },
        AstNodeData::Block(children) => AstNodeData::Block(
            children
                .iter()
                .cloned()
                .map(|node| map_ast_bottom_up(node, transform))
                .collect(),
        ),
        AstNodeData::Mark { id, node } => AstNodeData::Mark {
            id: id.clone(),
            node: map_ast_bottom_up(node.clone(), transform),
        },
        AstNodeData::User(expression) => AstNodeData::User(expression.clone()),
    };
    transform(AstNode {
        data: Rc::new(data),
        ..node
    })
}

fn map_user_nodes<E>(
    node: AstNode,
    build: &AstBuild,
    transform: &mut impl FnMut(AstNode, &AstBuild) -> Result<AstNode, E>,
) -> Result<AstNode, E> {
    let data = match node.data.as_ref() {
        AstNodeData::For {
            iterator,
            init,
            condition,
            increment,
            body,
        } => AstNodeData::For {
            iterator: iterator.clone(),
            init: init.clone(),
            condition: condition.clone(),
            increment: increment.clone(),
            body: map_user_nodes(body.clone(), build, transform)?,
        },
        AstNodeData::If {
            condition,
            then_node,
            else_node,
        } => AstNodeData::If {
            condition: condition.clone(),
            then_node: map_user_nodes(then_node.clone(), build, transform)?,
            else_node: match else_node {
                Some(node) => Some(map_user_nodes(node.clone(), build, transform)?),
                None => None,
            },
        },
        AstNodeData::Block(children) => AstNodeData::Block(
            children
                .iter()
                .cloned()
                .map(|node| map_user_nodes(node, build, transform))
                .collect::<Result<Vec<_>, E>>()?,
        ),
        AstNodeData::Mark { id, node } => AstNodeData::Mark {
            id: id.clone(),
            node: map_user_nodes(node.clone(), build, transform)?,
        },
        AstNodeData::User(_) => return transform(node, build),
    };
    Ok(AstNode {
        data: Rc::new(data),
        ..node
    })
}
