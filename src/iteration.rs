use crate::{
    Aff, AstExpr, AstNode, AstNodeView, AstOp, BasicMap, BasicSet, Flow, Id, LimitError, Map,
    MultiAff, MultiId, MultiPwAff, MultiUnionPwAff, MultiVal, PwAff, PwMultiAff, Schedule,
    ScheduleNode, Set, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet, Val,
};
#[cfg(feature = "polynomial")]
use crate::{
    PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, UnionPwQPolynomial,
    UnionPwQPolynomialFold,
};
use std::ops::ControlFlow;

macro_rules! shared {
    ($($handle:ty => $method:ident : $item:ty),+ $(,)?) => {
        $(
            #[allow(clippy::into_iter_without_iter, reason = "Named iterators describe the collection elements")]
            impl<'a> IntoIterator for &'a $handle {
                type Item = $item;
                type IntoIter = Box<dyn ExactSizeIterator<Item = Self::Item> + 'a>;

                fn into_iter(self) -> Self::IntoIter {
                    Box::new(self.$method())
                }
            }
        )+
    };
}

shared!(
    Set => basic_sets: BasicSet,
    Map => basic_maps: BasicMap,
    MultiAff => iter: &'a Aff,
    MultiId => iter: Id,
    MultiVal => iter: Val,
    MultiPwAff => iter: PwAff,
    MultiUnionPwAff => iter: UnionPwAff,
    PwAff => pieces: (Set, Aff),
    PwMultiAff => pieces: (Set, MultiAff),
    UnionSet => entries: Set,
    UnionMap => entries: Map,
    UnionPwAff => entries: PwAff,
    UnionPwMultiAff => entries: PwMultiAff,
);

#[cfg(feature = "polynomial")]
shared!(
    QPolynomialFold => iter: QPolynomial,
    PwQPolynomial => pieces: (Set, QPolynomial),
    PwQPolynomialFold => pieces: (Set, QPolynomialFold),
    UnionPwQPolynomial => entries: PwQPolynomial,
    UnionPwQPolynomialFold => entries: PwQPolynomialFold,
);

impl<'a, T> IntoIterator for &'a Flow<T> {
    type Item = (Map, bool, &'a T);
    type IntoIter = Box<dyn Iterator<Item = Self::Item> + 'a>;
    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}

impl ScheduleNode {
    /// Ancestors in root-to-parent order.
    pub fn ancestors(&self) -> impl DoubleEndedIterator<Item = Self> + '_ {
        (1..=self.depth()).rev().map(|i| self.clone().ancestor(i))
    }
}

macro_rules! ops {
    ($handle:ty) => {
        impl $handle {
            /// Macro operators in min, max, floor division order.
            pub fn ops(&self) -> impl Iterator<Item = AstOp> + use<> {
                let mut ops = Vec::with_capacity(3);
                self.ctx()
                    .structural(|| self.collect_macro_ops(|op| ops.push(op)));
                ops.into_iter()
            }
        }
    };
}
ops!(AstNode);
ops!(AstExpr);

/// How to continue a preorder traversal after visiting a node.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Walk {
    Descend,
    SkipChildren,
}

macro_rules! walk {
    ($tree:ty,$node:ty,$this:ident,$callback:ident,$tick:ident,$body:block) => {
        impl $tree {
            /// Visit in preorder, pruning children or breaking with a value.
            /// # Errors
            /// Propagates traversal and callback errors.
            pub fn try_walk_top_down<B, E: From<LimitError>>(
                &self,
                $callback: impl FnMut(&$node) -> Result<ControlFlow<B, Walk>, E>,
            ) -> Result<ControlFlow<B>, E> {
                self.walk_with($callback, |ctx| ctx.check_tick().map_err(E::from))
            }
            fn walk_with<B, E>(
                &self,
                mut $callback: impl FnMut(&$node) -> Result<ControlFlow<B, Walk>, E>,
                $tick: impl Fn(&crate::Context) -> Result<(), E>,
            ) -> Result<ControlFlow<B>, E> {
                let $this = self;
                $body
            }
            /// Visit in preorder, pruning children or breaking with a value.
            pub fn walk_top_down<B>(
                &self,
                mut f: impl FnMut(&$node) -> ControlFlow<B, Walk>,
            ) -> ControlFlow<B> {
                match self.walk_with(
                    |n| Ok::<_, std::convert::Infallible>(f(n)),
                    |ctx| {
                        ctx.record_op();
                        Ok(())
                    },
                ) {
                    Ok(flow) => flow,
                    Err(never) => match never {},
                }
            }
        }
    };
}
walk!(Schedule, ScheduleNode, tree, f, tick, {
    tree.root().walk_with(&mut f, tick)
});
walk!(ScheduleNode, ScheduleNode, root, f, tick, {
    let mut node = root.clone();
    loop {
        tick(root.ctx())?;
        match f(&node)? {
            ControlFlow::Break(b) => return Ok(ControlFlow::Break(b)),
            ControlFlow::Continue(Walk::Descend) if node.child_count() != 0 => {
                node = node.child(0);
                continue;
            }
            ControlFlow::Continue(_) => {}
        }
        while node.depth() > root.depth() && !node.has_next_sibling() {
            tick(root.ctx())?;
            node = node.parent();
        }
        if node.depth() == root.depth() {
            return Ok(ControlFlow::Continue(()));
        }
        node = node.next_sibling();
    }
});
walk!(AstNode, AstNode, root, f, tick, {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        tick(node.ctx())?;
        match f(node)? {
            ControlFlow::Break(b) => return Ok(ControlFlow::Break(b)),
            ControlFlow::Continue(Walk::SkipChildren) => continue,
            ControlFlow::Continue(Walk::Descend) => {}
        }
        match node.view() {
            AstNodeView::For { body, .. } | AstNodeView::Mark { node: body, .. } => {
                stack.push(body);
            }
            AstNodeView::If {
                then_node,
                else_node,
                ..
            } => {
                stack.extend(else_node);
                stack.push(then_node);
            }
            AstNodeView::Block { children } => stack.extend(children.iter().rev()),
            AstNodeView::User { .. } => {}
        }
    }
    Ok(ControlFlow::Continue(()))
});
