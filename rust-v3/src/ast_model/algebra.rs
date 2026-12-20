use super::{AstExpr, AstExprView, AstNode, AstNodeView, AstOp};
use crate::{Context, Id, IslError, IslResult};
use std::collections::HashMap;
use std::rc::Rc;

macro_rules! binary_builders {
    ($($name:ident => $op:ident),* $(,)?) => {
        $(
            /// Builds a binary AST operation.
            ///
            /// # Panics
            ///
            /// Panics if the operands belong to different contexts.
            #[must_use]
            #[track_caller]
            pub fn $name(self, other: impl std::borrow::Borrow<Self>) -> Self {
            let other = other.borrow().clone();
                Self::operation(AstOp::$op, vec![self, other])
            }
        )*
    };
}

impl AstExpr {
    /// Builds a unary minus operation.
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn neg(self) -> Self {
        Self::operation(AstOp::Minus, vec![self])
    }

    binary_builders! {
        and => And, and_then => AndThen, or => Or, or_else => OrElse,
        le => Le, lt => Lt, ge => Ge, gt => Gt, eq => Eq,
        pdiv_q => PositiveDivQ, pdiv_r => PositiveDivR,
    }

    /// Builds an array access with this expression as its base.
    ///
    /// # Panics
    ///
    /// Panics if an index belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn access(self, indices: impl IntoIterator<Item = Self>) -> Self {
        Self::operation(
            AstOp::Access,
            std::iter::once(self).chain(indices).collect(),
        )
    }

    /// Builds a call with this expression as its callee.
    ///
    /// # Panics
    ///
    /// Panics if an argument belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn call(self, arguments: impl IntoIterator<Item = Self>) -> Self {
        Self::operation(
            AstOp::Call,
            std::iter::once(self).chain(arguments).collect(),
        )
    }

    /// Builds the address of an array access.
    ///
    /// # Errors
    ///
    /// Returns an error if this is not an access or the operation is interrupted.
    pub fn try_address_of(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        if self.op() != Some(AstOp::Access) {
            return Err(IslError::__Bridge(
                "can only take the address of an access".into(),
            ));
        }
        Ok(Self::operation(AstOp::AddressOf, vec![self]))
    }

    /// Builds the address of an array access.
    ///
    /// # Panics
    ///
    /// Panics if this is not an access or the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn address_of(self) -> Self {
        self.try_address_of().expect("AST address of")
    }

    /// Compares two expressions structurally.
    ///
    /// # Errors
    ///
    /// Returns an error if the comparison is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the expressions belong to different contexts.
    pub fn try_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        if Rc::ptr_eq(&self.0, &other.0) {
            return Ok(true);
        }
        match (self.view(), other.view()) {
            (AstExprView::Integer(left), AstExprView::Integer(right)) => Ok(left == right),
            (AstExprView::Identifier(left), AstExprView::Identifier(right)) => Ok(left == right),
            (
                AstExprView::Operation { op, arguments },
                AstExprView::Operation {
                    op: other_op,
                    arguments: other_arguments,
                },
            ) if op == other_op && arguments.len() == other_arguments.len() => {
                for (left, right) in arguments.iter().zip(other_arguments) {
                    if !left.try_is_equal(right)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// Compares two expressions structurally.
    ///
    /// # Panics
    ///
    /// Panics if the contexts differ or the comparison is interrupted.
    #[must_use]
    #[track_caller]
    pub fn is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.try_is_equal(other).expect("AST expression comparison")
    }

    /// Simultaneously replaces identifiers using the supplied mapping.
    /// A replacement expression is used as supplied.
    ///
    /// # Errors
    ///
    /// Returns an error if substitution is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any identifier or replacement belongs to a different context.
    pub fn try_substitute_ids(
        self,
        mapping: impl IntoIterator<Item = (Id, Self)>,
    ) -> IslResult<Self> {
        let entries: Vec<_> = mapping.into_iter().collect();
        for (id, expression) in &entries {
            self.ctx().assert_same(id.ctx());
            self.ctx().assert_same(expression.ctx());
        }
        let mut mapping = HashMap::with_capacity(entries.len());
        for (id, expression) in &entries {
            self.ctx().check_tick()?;
            mapping.insert(Rc::as_ptr(&id.0), expression);
        }
        self.substitute(&mapping)
    }

    fn substitute(self, mapping: &HashMap<*const crate::id::IdInner, &Self>) -> IslResult<Self> {
        self.ctx().check_tick()?;
        match self.view() {
            AstExprView::Identifier(id) => Ok(mapping
                .get(&Rc::as_ptr(&id.0))
                .map_or(self, |value| (*value).clone())),
            AstExprView::Operation { op, arguments } => {
                let arguments = arguments
                    .iter()
                    .cloned()
                    .map(|argument| argument.substitute(mapping))
                    .collect::<IslResult<_>>()?;
                Ok(Self::operation(op, arguments))
            }
            AstExprView::Integer(_) => Ok(self),
        }
    }

    /// Simultaneously replaces identifiers using the supplied mapping.
    ///
    /// # Panics
    ///
    /// Panics if the contexts differ or substitution is interrupted.
    #[must_use]
    #[track_caller]
    pub fn substitute_ids(self, mapping: impl IntoIterator<Item = (Id, Self)>) -> Self {
        self.try_substitute_ids(mapping)
            .expect("AST identifier substitution")
    }

    /// Visits the macro-requiring operators in min, max, floor division order.
    ///
    /// # Errors
    ///
    /// Returns an error if traversal is interrupted or the callback fails.
    pub fn try_foreach_ast_op(&self, f: impl FnMut(AstOp) -> IslResult<()>) -> IslResult<()> {
        let mut macros = MacroOps::default();
        macros.visit_expr(self)?;
        macros.emit(self.ctx(), f)
    }

    /// Visits the macro-requiring operators in min, max, floor division order.
    ///
    /// # Panics
    ///
    /// Panics if traversal is interrupted.
    #[track_caller]
    pub fn foreach_ast_op(&self, mut f: impl FnMut(AstOp)) {
        self.try_foreach_ast_op(|op| {
            f(op);
            Ok(())
        })
        .expect("AST operator traversal");
    }
}

#[allow(clippy::should_implement_trait)]
impl AstExpr {
    binary_builders! { add => Add, sub => Sub, mul => Mul, div => Div }
}

#[derive(Default)]
struct MacroOps([bool; 3]);

impl MacroOps {
    const ORDER: [AstOp; 3] = [AstOp::Min, AstOp::Max, AstOp::FloorDivQ];

    fn visit_expr(&mut self, expression: &AstExpr) -> IslResult<()> {
        expression.ctx().check_tick()?;
        if self.0.iter().all(|present| *present) {
            return Ok(());
        }
        if let AstExprView::Operation { op, arguments } = expression.view() {
            if let Some(index) = Self::ORDER.iter().position(|kind| *kind == op) {
                self.0[index] = true;
            }
            for argument in arguments {
                self.visit_expr(argument)?;
            }
        }
        Ok(())
    }

    fn emit(self, ctx: &Context, mut f: impl FnMut(AstOp) -> IslResult<()>) -> IslResult<()> {
        for (op, present) in Self::ORDER.into_iter().zip(self.0) {
            if present {
                ctx.check_tick()?;
                f(op)?;
                ctx.check_tick()?;
            }
        }
        Ok(())
    }
}

impl AstNode {
    /// Returns the loop condition, synthesizing it for a degenerate loop.
    ///
    /// # Errors
    ///
    /// Returns an error for a non-loop node or if the operation is interrupted.
    pub fn try_for_condition(&self) -> IslResult<AstExpr> {
        self.ctx().check_tick()?;
        match self.view() {
            AstNodeView::For {
                condition: Some(condition),
                ..
            } => Ok(condition.clone()),
            AstNodeView::For { iterator, init, .. } => {
                Ok(AstExpr::identifier(iterator.clone()).le(init.clone()))
            }
            _ => Err(IslError::__Bridge("expected an AST for node".into())),
        }
    }

    /// Returns the loop condition, synthesizing it for a degenerate loop.
    ///
    /// # Panics
    ///
    /// Panics for a non-loop node or if the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn for_condition(&self) -> AstExpr {
        self.try_for_condition().expect("AST for condition")
    }

    /// Returns the loop increment, which is one for a degenerate loop.
    ///
    /// # Errors
    ///
    /// Returns an error for a non-loop node or if the operation is interrupted.
    pub fn try_for_increment(&self) -> IslResult<AstExpr> {
        self.ctx().check_tick()?;
        match self.view() {
            AstNodeView::For {
                increment: Some(increment),
                ..
            } => Ok(increment.clone()),
            AstNodeView::For { .. } => Ok(AstExpr::integer(self.ctx().val(1))),
            _ => Err(IslError::__Bridge("expected an AST for node".into())),
        }
    }

    /// Returns the loop increment, which is one for a degenerate loop.
    ///
    /// # Panics
    ///
    /// Panics for a non-loop node or if the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn for_increment(&self) -> AstExpr {
        self.try_for_increment().expect("AST for increment")
    }

    /// Visits this node and its descendants in preorder. Returning false skips a subtree.
    ///
    /// # Errors
    ///
    /// Returns an error if traversal is interrupted or the callback fails.
    pub fn try_foreach_descendant_top_down(
        &self,
        mut f: impl FnMut(&Self) -> IslResult<bool>,
    ) -> IslResult<()> {
        self.visit_preorder(&mut f)
    }

    fn visit_preorder(&self, f: &mut impl FnMut(&Self) -> IslResult<bool>) -> IslResult<()> {
        self.ctx().check_tick()?;
        let descend = f(self)?;
        self.ctx().check_tick()?;
        if !descend {
            return Ok(());
        }
        match self.view() {
            AstNodeView::For { body, .. } | AstNodeView::Mark { node: body, .. } => {
                body.visit_preorder(f)?;
            }
            AstNodeView::If {
                then_node,
                else_node,
                ..
            } => {
                then_node.visit_preorder(f)?;
                if let Some(node) = else_node {
                    node.visit_preorder(f)?;
                }
            }
            AstNodeView::Block { children } => {
                for child in children {
                    child.visit_preorder(f)?;
                }
            }
            AstNodeView::User { .. } => {}
        }
        Ok(())
    }

    /// Visits this node and its descendants in preorder. Returning false skips a subtree.
    ///
    /// # Panics
    ///
    /// Panics if traversal is interrupted.
    #[track_caller]
    pub fn foreach_descendant_top_down(&self, mut f: impl FnMut(&Self) -> bool) {
        self.try_foreach_descendant_top_down(|node| Ok(f(node)))
            .expect("AST preorder traversal");
    }

    /// Rewrites this node and its descendants in postorder.
    ///
    /// # Errors
    ///
    /// Returns an error if traversal is interrupted or the callback fails.
    ///
    /// # Panics
    ///
    /// Panics if the callback returns a node belonging to a different context.
    pub fn try_map_descendant_bottom_up(
        self,
        mut f: impl FnMut(Self) -> IslResult<Self>,
    ) -> IslResult<Self> {
        self.map_postorder(&mut f)
    }

    fn map_postorder(mut self, f: &mut impl FnMut(Self) -> IslResult<Self>) -> IslResult<Self> {
        use super::AstNodeData;
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        match &mut crate::cow::make_mut(&mut self.0).data {
            AstNodeData::For { body, .. } | AstNodeData::Mark { node: body, .. } => {
                *body = body.clone().map_postorder(f)?;
            }
            AstNodeData::If {
                then_node,
                else_node,
                ..
            } => {
                *then_node = then_node.clone().map_postorder(f)?;
                if let Some(node) = else_node {
                    *node = node.clone().map_postorder(f)?;
                }
            }
            AstNodeData::Block { children, .. } => {
                for child in children {
                    *child = child.clone().map_postorder(f)?;
                }
            }
            AstNodeData::User(_) => {}
        }
        let mapped = f(self)?;
        ctx.assert_same(mapped.ctx());
        ctx.check_tick()?;
        Ok(mapped)
    }

    /// Rewrites this node and its descendants in postorder.
    ///
    /// # Panics
    ///
    /// Panics if traversal is interrupted or the callback returns a foreign node.
    #[must_use]
    #[track_caller]
    pub fn map_descendant_bottom_up(self, mut f: impl FnMut(Self) -> Self) -> Self {
        self.try_map_descendant_bottom_up(|node| Ok(f(node)))
            .expect("AST postorder traversal")
    }

    /// Visits the macro-requiring operators in min, max, floor division order.
    ///
    /// # Errors
    ///
    /// Returns an error if traversal is interrupted or the callback fails.
    pub fn try_foreach_ast_op(&self, f: impl FnMut(AstOp) -> IslResult<()>) -> IslResult<()> {
        let mut macros = MacroOps::default();
        self.try_foreach_descendant_top_down(|node| {
            match node.view() {
                AstNodeView::For {
                    init,
                    condition,
                    increment,
                    ..
                } => {
                    for expression in std::iter::once(init).chain(condition).chain(increment) {
                        macros.visit_expr(expression)?;
                    }
                }
                AstNodeView::If { guard, .. } | AstNodeView::User { expr: guard } => {
                    macros.visit_expr(guard)?;
                }
                _ => {}
            }
            Ok(!macros.0.iter().all(|present| *present))
        })?;
        macros.emit(self.ctx(), f)
    }

    /// Visits the macro-requiring operators in min, max, floor division order.
    ///
    /// # Panics
    ///
    /// Panics if traversal is interrupted.
    #[track_caller]
    pub fn foreach_ast_op(&self, mut f: impl FnMut(AstOp)) {
        self.try_foreach_ast_op(|op| {
            f(op);
            Ok(())
        })
        .expect("AST operator traversal");
    }
}
