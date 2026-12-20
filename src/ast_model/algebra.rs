use super::{AstExpr, AstExprView, AstNode, AstNodeView, AstOp};
use crate::{Context, Id, LimitResult};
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
    /// # Panics
    ///
    /// Panics if this is not an access.
    #[must_use]
    #[track_caller]
    pub fn address_of(self) -> Self {
        self.ctx().record_op();
        assert!(
            self.op() == Some(AstOp::Access),
            "can only take the address of an access"
        );
        Self::operation(AstOp::AddressOf, vec![self])
    }

    /// # Panics
    /// Panics if the expressions belong to different contexts.
    #[must_use]
    #[track_caller]
    pub fn is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        self.ctx().record_op();
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        match (self.view(), other.view()) {
            (AstExprView::Integer(a), AstExprView::Integer(b)) => a == b,
            (AstExprView::Identifier(a), AstExprView::Identifier(b)) => a == b,
            (
                AstExprView::Operation { op, arguments },
                AstExprView::Operation {
                    op: rhs,
                    arguments: others,
                },
            ) => {
                op == rhs
                    && arguments.len() == others.len()
                    && arguments.iter().zip(others).all(|(a, b)| a.is_equal(b))
            }
            _ => false,
        }
    }

    /// Simultaneously replace identifiers without rewriting their replacements.
    /// # Panics
    /// Panics if the contexts differ.
    #[must_use]
    #[track_caller]
    pub fn substitute_ids(self, mapping: impl IntoIterator<Item = (Id, Self)>) -> Self {
        let entries: Vec<_> = mapping.into_iter().collect();
        let mut mapping = HashMap::with_capacity(entries.len());
        for (id, expression) in &entries {
            self.ctx().assert_same(id.ctx());
            self.ctx().assert_same(expression.ctx());
            self.ctx().record_op();
            mapping.insert(Rc::as_ptr(&id.0), expression);
        }
        self.substitute(&mapping)
    }

    fn substitute(self, mapping: &HashMap<*const crate::id::IdInner, &Self>) -> Self {
        self.ctx().record_op();
        match self.view() {
            AstExprView::Identifier(id) => mapping
                .get(&Rc::as_ptr(&id.0))
                .map_or(self, |value| (*value).clone()),
            AstExprView::Operation { op, arguments } => Self::operation(
                op,
                arguments
                    .iter()
                    .cloned()
                    .map(|a| a.substitute(mapping))
                    .collect(),
            ),
            AstExprView::Integer(_) => self,
        }
    }

    /// Visits the macro-requiring operators in min, max, floor division order.
    ///
    /// # Errors
    ///
    /// Returns an error if traversal is interrupted or the callback fails.
    pub(crate) fn visit_macro_ops(
        &self,
        f: impl FnMut(AstOp) -> LimitResult<()>,
    ) -> LimitResult<()> {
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
    pub(crate) fn collect_macro_ops(&self, mut f: impl FnMut(AstOp)) {
        self.visit_macro_ops(|op| {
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

    fn visit_expr(&mut self, expression: &AstExpr) -> LimitResult<()> {
        expression.ctx().record_op();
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

    fn emit(self, ctx: &Context, mut f: impl FnMut(AstOp) -> LimitResult<()>) -> LimitResult<()> {
        for (op, present) in Self::ORDER.into_iter().zip(self.0) {
            if present {
                ctx.record_op();
                f(op)?;
                ctx.record_op();
            }
        }
        Ok(())
    }
}

impl AstNode {
    /// Returns the loop condition, synthesizing it for a degenerate loop.
    ///
    /// # Panics
    ///
    /// Panics for a non-loop node.
    #[must_use]
    #[track_caller]
    pub fn for_condition(&self) -> AstExpr {
        self.ctx().record_op();
        match self.view() {
            AstNodeView::For {
                condition: Some(condition),
                ..
            } => condition.clone(),
            AstNodeView::For { iterator, init, .. } => {
                AstExpr::identifier(iterator.clone()).le(init.clone())
            }
            _ => panic!("expected an AST for node"),
        }
    }

    /// Returns the loop increment, which is one for a degenerate loop.
    ///
    /// # Panics
    ///
    /// Panics for a non-loop node.
    #[must_use]
    #[track_caller]
    pub fn for_increment(&self) -> AstExpr {
        self.ctx().record_op();
        match self.view() {
            AstNodeView::For {
                increment: Some(increment),
                ..
            } => increment.clone(),
            AstNodeView::For { .. } => AstExpr::integer(self.ctx().val(1)),
            _ => panic!("expected an AST for node"),
        }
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
    #[track_caller]
    pub fn map_descendant_bottom_up(
        self,
        mut f: impl FnMut(Self) -> LimitResult<Self>,
    ) -> LimitResult<Self> {
        self.map_postorder(&mut f)
    }

    fn map_postorder(mut self, f: &mut impl FnMut(Self) -> LimitResult<Self>) -> LimitResult<Self> {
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

    /// Visits the macro-requiring operators in min, max, floor division order.
    ///
    /// # Errors
    ///
    /// Returns an error if traversal is interrupted or the callback fails.
    pub(crate) fn visit_macro_ops(
        &self,
        f: impl FnMut(AstOp) -> LimitResult<()>,
    ) -> LimitResult<()> {
        let mut macros = MacroOps::default();
        let _ = self.try_walk_top_down::<(), crate::LimitError>(|node| {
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
            Ok(if macros.0.iter().all(|present| *present) {
                std::ops::ControlFlow::Break(())
            } else {
                std::ops::ControlFlow::Continue(crate::Walk::Descend)
            })
        })?;
        macros.emit(self.ctx(), f)
    }

    /// Visits the macro-requiring operators in min, max, floor division order.
    ///
    /// # Panics
    ///
    /// Panics if traversal is interrupted.
    #[track_caller]
    pub(crate) fn collect_macro_ops(&self, mut f: impl FnMut(AstOp)) {
        self.visit_macro_ops(|op| {
            f(op);
            Ok(())
        })
        .expect("AST operator traversal");
    }
}
