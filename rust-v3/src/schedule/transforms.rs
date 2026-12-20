use super::{
    CursorSubtree, Schedule, ScheduleNode, ScheduleNodeKind, ScheduleTree, ScheduleTreeKind,
};
use crate::relation::check_named_alignment;
use crate::{
    IslError, IslResult, MultiUnionPwAff, Set, SetSpace, Space, UnionMap, UnionPwMultiAff, UnionSet,
};
use std::rc::Rc;

type Subtree = Option<Rc<ScheduleTree>>;
use ScheduleNodeKind as Kind;
use ScheduleTreeKind as Tree;

macro_rules! transform {
    ($name:ident, $fallible:ident $(, $arg:ident: $ty:ty)*) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        #[must_use]
        #[track_caller]
        pub fn $name(self $(, $arg: $ty)*) -> Self {
            self.$fallible($($arg),*).expect("schedule transformation failed")
        }
    };
}

pub(super) fn invalid(message: &str) -> IslError {
    IslError::Invalid(message.into())
}

fn filter_tree(filter: UnionSet, child: Subtree) -> Rc<ScheduleTree> {
    ScheduleTree::new(Tree::Filter { filter, child })
}

fn insert_filter_tree(filter: UnionSet, child: Subtree) -> IslResult<Rc<ScheduleTree>> {
    if let Some(tree) = &child
        && let Tree::Filter {
            filter: current,
            child,
        } = &tree.kind
    {
        return Ok(filter_tree(
            current.clone().try_intersect(filter)?,
            child.clone(),
        ));
    }
    Ok(filter_tree(filter, child))
}

fn branched_tree(children: Vec<Rc<ScheduleTree>>, sequence: bool) -> Rc<ScheduleTree> {
    ScheduleTree::new(if sequence {
        Tree::Sequence(children)
    } else {
        Tree::Set(children)
    })
}

impl Schedule {
    transform!(insert_context, try_insert_context, context: impl std::borrow::Borrow<Set>);
    transform!(insert_guard, try_insert_guard, guard: impl std::borrow::Borrow<Set>);
    transform!(insert_partial_schedule, try_insert_partial_schedule, partial: impl std::borrow::Borrow<MultiUnionPwAff>);
    transform!(sequence, try_sequence, other: impl std::borrow::Borrow<Self>);
    transform!(set, try_set, other: impl std::borrow::Borrow<Self>);
    transform!(intersect_domain, try_intersect_domain, domain: impl std::borrow::Borrow<UnionSet>);
    transform!(gist_domain_params, try_gist_domain_params, context: impl std::borrow::Borrow<Set>);
    transform!(align_params, try_align_params, model: impl std::borrow::Borrow<Space>);
    transform!(pullback_union_pw_multi_aff, try_pullback_union_pw_multi_aff, mapping: impl std::borrow::Borrow<UnionPwMultiAff>);
    transform!(expand, try_expand, contraction: impl std::borrow::Borrow<UnionPwMultiAff>, expansion: impl std::borrow::Borrow<Self>);

    /// Insert a context below the root.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_insert_context(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        Ok(self
            .root()
            .first_child()
            .try_insert_context(context)?
            .schedule()
            .clone())
    }

    /// Insert a guard below the root.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_insert_guard(self, guard: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let guard = guard.borrow().clone();
        self.ctx().assert_same(guard.ctx());
        Ok(self
            .root()
            .first_child()
            .try_insert_guard(guard)?
            .schedule()
            .clone())
    }

    /// Insert an integral band below the domain.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_insert_partial_schedule(
        self,
        partial: impl std::borrow::Borrow<MultiUnionPwAff>,
    ) -> IslResult<Self> {
        let partial = partial.borrow().clone();
        self.ctx().assert_same(partial.ctx());
        let root = self.try_domain_root()?;
        Ok(root
            .first_child()
            .try_insert_partial_schedule(partial)?
            .schedule()
            .clone())
    }

    /// Execute this schedule followed by the other schedule.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_sequence(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        self.try_pair(other.borrow().clone(), true)
    }

    /// Combine two schedules without assigning an order between their domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_set(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        self.try_pair(other.borrow().clone(), false)
    }

    fn try_pair(self, other: Self, sequence: bool) -> IslResult<Self> {
        self.ctx().assert_same(other.ctx());
        let ctx = self.ctx().clone();
        let a = self.try_into_domain_root()?;
        let b = other.try_into_domain_root()?;
        if !a.domain_set().try_is_disjoint(b.domain_set())? {
            return Err(invalid("schedule domains not disjoint"));
        }
        let domain = a.domain_set().clone().try_union(b.domain_set().clone())?;
        let mut children = Vec::new();
        for node in [a, b] {
            ctx.check_tick()?;
            let filter = node.domain_set().clone().try_gist(domain.clone())?;
            let child = node.first_child().current_subtree();
            let same_kind = match child.as_deref().map(|tree| &tree.kind) {
                Some(Tree::Sequence(children)) if sequence => Some(children),
                Some(Tree::Set(children)) if !sequence => Some(children),
                _ => None,
            };
            if let Some(nested) = same_kind {
                for tree in nested {
                    ctx.check_tick()?;
                    let Tree::Filter {
                        filter: inner,
                        child,
                    } = &tree.kind
                    else {
                        unreachable!("children of a sequence or set are filters");
                    };
                    children.push(filter_tree(
                        inner.clone().try_intersect(filter.clone())?,
                        child.clone(),
                    ));
                }
            } else {
                children.push(insert_filter_tree(filter, child)?);
            }
        }
        let child = Some(branched_tree(children, sequence));
        Ok(Self::from_root(ScheduleTree::new(Tree::Domain {
            domain,
            child,
        })))
    }

    /// Intersect the root domain and simplify the affected subtree.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_intersect_domain(
        self,
        domain: impl std::borrow::Borrow<UnionSet>,
    ) -> IslResult<Self> {
        let domain = domain.borrow().clone();
        self.ctx().assert_same(domain.ctx());
        let root = self.try_domain_root()?;
        if root.domain_set().try_is_subset(&domain)? {
            return Ok(self);
        }
        let domain = root.domain_set().clone().try_intersect(domain)?;
        let child = gist_tree(
            root.first_child().current_subtree(),
            &domain,
            &domain,
            false,
        )?;
        Ok(Self::from_root(ScheduleTree::new(Tree::Domain {
            domain,
            child,
        })))
    }

    /// Simplify the root domain relative to the parameter context.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_gist_domain_params(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        let root = self.try_domain_root()?;
        let domain = root.domain_set().clone().try_gist_params(context)?;
        let child = root.first_child().current_subtree();
        Ok(Self::from_root(ScheduleTree::new(Tree::Domain {
            domain,
            child,
        })))
    }

    /// Align parameters in all schedule tree payloads.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_align_params(self, model: impl std::borrow::Borrow<Space>) -> IslResult<Self> {
        let model = model.borrow().clone();
        self.ctx().assert_same(model.ctx());
        let model = model.params();
        self.try_map_schedule_node_bottom_up(move |node| node.try_align_params(model.clone()))
    }

    /// Substitute the iteration mapping in the bands, domains, filters and extensions.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_pullback_union_pw_multi_aff(
        self,
        mapping: impl std::borrow::Borrow<UnionPwMultiAff>,
    ) -> IslResult<Self> {
        let mapping = mapping.borrow().clone();
        self.ctx().assert_same(mapping.ctx());
        self.try_map_schedule_node_bottom_up(move |node| {
            node.try_pullback_union_pw_multi_aff(mapping.clone())
        })
    }

    /// Attach the expansion schedule at the leaves where its contraction applies.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_expand(
        self,
        contraction: impl std::borrow::Borrow<UnionPwMultiAff>,
        expansion: impl std::borrow::Borrow<Self>,
    ) -> IslResult<Self> {
        let contraction = contraction.borrow().clone();
        let expansion = expansion.borrow().clone();
        self.ctx().assert_same(contraction.ctx());
        self.ctx().assert_same(expansion.ctx());
        Ok(self
            .root()
            .try_expand(contraction, expansion)?
            .schedule()
            .clone())
    }

    pub(super) fn try_domain_root(&self) -> IslResult<ScheduleNode> {
        self.clone().try_into_domain_root()
    }

    fn try_into_domain_root(self) -> IslResult<ScheduleNode> {
        self.ctx().check_tick()?;
        let root = self.into_root();
        if root.kind() != Kind::Domain {
            return Err(invalid("root node not a domain node"));
        }
        Ok(root)
    }
}

impl ScheduleNode {
    transform!(cut, try_cut);
    transform!(delete, try_delete);
    transform!(sequence_splice_child, try_sequence_splice_child, position: usize);
    transform!(sequence_splice_children, try_sequence_splice_children);
    transform!(order_before, try_order_before, filter: impl std::borrow::Borrow<UnionSet>);
    transform!(order_after, try_order_after, filter: impl std::borrow::Borrow<UnionSet>);
    transform!(graft_before, try_graft_before, graft: impl std::borrow::Borrow<Self>);
    transform!(graft_after, try_graft_after, graft: impl std::borrow::Borrow<Self>);
    transform!(align_params, try_align_params, model: impl std::borrow::Borrow<Space>);
    transform!(pullback_union_pw_multi_aff, try_pullback_union_pw_multi_aff, mapping: impl std::borrow::Borrow<UnionPwMultiAff>);
    transform!(expand, try_expand, contraction: impl std::borrow::Borrow<UnionPwMultiAff>, expansion: impl std::borrow::Borrow<Schedule>);

    /// Insert a context immediately above the current node.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_insert_context(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        let space = context.space().clone();
        self.try_insert_payload(&space, |child| Tree::Context { context, child })
    }

    /// Insert a guard immediately above the current node.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_insert_guard(self, guard: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let guard = guard.borrow().clone();
        self.ctx().assert_same(guard.ctx());
        let space = guard.space().clone();
        self.try_insert_payload(&space, |child| Tree::Guard { guard, child })
    }

    /// Insert a filter immediately above the current node, merging with a current filter node.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position, incompatible parameters or an
    /// interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_insert_filter(self, filter: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
        let filter = filter.borrow().clone();
        self.ctx().assert_same(filter.ctx());
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        check_named_alignment(self.schedule().parameter_space(), filter.parameter_space())?;
        let tree = insert_filter_tree(filter, self.current_subtree())?;
        self.try_replace_tree(Some(tree))
    }

    /// Insert a sequence node with the given child filters above the current subtree,
    /// simplifying each branch copy of the subtree with respect to its filter.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position, an empty filter list, incompatible
    /// parameters or an interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_insert_sequence(
        self,
        filters: impl IntoIterator<Item = UnionSet>,
    ) -> IslResult<Self> {
        self.try_insert_filter_children(filters, true)
    }

    /// Insert a set node with the given child filters above the current subtree,
    /// simplifying each branch copy of the subtree with respect to its filter.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position, an empty filter list, incompatible
    /// parameters or an interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_insert_set(self, filters: impl IntoIterator<Item = UnionSet>) -> IslResult<Self> {
        self.try_insert_filter_children(filters, false)
    }

    fn try_insert_filter_children(
        self,
        filters: impl IntoIterator<Item = UnionSet>,
        sequence: bool,
    ) -> IslResult<Self> {
        let filters = filters.into_iter().collect::<Vec<_>>();
        for filter in &filters {
            self.ctx().assert_same(filter.ctx());
        }
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        if filters.is_empty() {
            return Err(invalid(
                "schedule sequence and set nodes must have at least one filter child",
            ));
        }
        for filter in &filters {
            check_named_alignment(self.schedule().parameter_space(), filter.parameter_space())?;
        }
        let child = self.current_subtree();
        let mut children = Vec::with_capacity(filters.len());
        for filter in filters {
            self.ctx().check_tick()?;
            let gisted = gist_tree(child.clone(), &filter, &filter, false)?;
            children.push(insert_filter_tree(filter, gisted)?);
        }
        self.try_replace_tree(Some(branched_tree(children, sequence)))
    }

    fn try_insert_payload(
        self,
        space: &Space,
        make: impl FnOnce(Subtree) -> Tree,
    ) -> IslResult<Self> {
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        check_named_alignment(self.schedule().parameter_space(), space)?;
        let tree = ScheduleTree::new(make(self.current_subtree()));
        self.try_replace_tree(Some(tree))
    }

    pub(super) fn try_replace_tree(self, tree: Subtree) -> IslResult<Self> {
        self.try_replace_subtree(tree.map_or(CursorSubtree::ImplicitLeaf, CursorSubtree::Explicit))
    }

    /// Remove the current subtree, leaving a leaf at its position.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    pub fn try_cut(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        if self.kind() == Kind::Leaf {
            return Ok(self);
        }
        self.try_replace_tree(None)
    }

    /// Remove this node and move its sole child to this position.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    pub fn try_delete(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        if self.child_count() != 1 || matches!(self.kind(), Kind::Sequence | Kind::Set) {
            return Err(invalid("can only delete a unary node"));
        }
        if self.kind() == Kind::Band && self.is_subtree_anchored() {
            return Err(invalid("cannot delete band node with anchored subtree"));
        }
        let child = self.child_at(0).current_subtree();
        self.try_replace_tree(child)
    }

    /// Replace the specified filter of a sequence by its nested sequence's children.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    pub fn try_sequence_splice_child(self, position: usize) -> IslResult<Self> {
        self.ctx().check_tick()?;
        if self.kind() != Kind::Sequence || position >= self.child_count() {
            return Err(invalid("expected a sequence and a valid child position"));
        }
        let filter = self.child_at(position);
        let nested = filter.child_at(0);
        if nested.kind() != Kind::Sequence {
            return Err(invalid("not a sequence node"));
        }
        let mut replacement = Vec::with_capacity(nested.child_count());
        for i in 0..nested.child_count() {
            self.ctx().check_tick()?;
            let child = nested.child_at(i);
            let domain = child
                .filter_set()
                .clone()
                .try_intersect(filter.filter_set().clone())?;
            replacement.push(filter_tree(domain, child.first_child().current_subtree()));
        }
        self.try_splice(position, replacement)
    }

    /// Splice each immediate nested sequence into the current sequence.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid tree position or an interrupted computation.
    pub fn try_sequence_splice_children(mut self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        if self.kind() != Kind::Sequence {
            return Err(invalid("not a sequence node"));
        }
        for i in (0..self.child_count()).rev() {
            self.ctx().check_tick()?;
            if self.child_at(i).first_child().kind() == Kind::Sequence {
                self = self.try_sequence_splice_child(i)?;
            }
        }
        Ok(self)
    }

    fn try_splice(self, position: usize, replacement: Vec<Rc<ScheduleTree>>) -> IslResult<Self> {
        let tree = self.current_subtree().expect("explicit sequence");
        let Tree::Sequence(children) = &tree.kind else {
            return Err(invalid("not a sequence node"));
        };
        let mut children = children.clone();
        children.splice(position..=position, replacement);
        self.try_replace_tree(Some(branched_tree(children, true)))
    }

    /// Order the selected instances before the remaining instances.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_order_before(self, filter: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
        self.try_order(filter.borrow().clone(), true)
    }

    /// Order the selected instances after the remaining instances.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_order_after(self, filter: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
        self.try_order(filter.borrow().clone(), false)
    }

    fn try_order(self, filter: UnionSet, before: bool) -> IslResult<Self> {
        self.ctx().assert_same(filter.ctx());
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        let domain = self.try_domain()?;
        let mut selected = filter.try_gist(domain.clone())?;
        let mut rest = domain
            .clone()
            .try_subtract(selected.clone())?
            .try_gist(domain)?;
        if selected.try_is_empty()? || rest.try_is_empty()? {
            return Ok(self);
        }
        let mut node = self;
        if node.has_sequence_filter() {
            node = node.parent();
            let parent = node.filter_set();
            rest = rest.try_intersect(parent.clone())?;
            selected = selected.try_intersect(parent.clone())?;
        }
        let tree = node.current_subtree();
        let original =
            insert_filter_tree(rest.clone(), gist_tree(tree.clone(), &rest, &rest, false)?)?;
        let other = insert_filter_tree(
            selected.clone(),
            gist_tree(tree, &selected, &selected, false)?,
        )?;
        let (children, retained) = if before {
            (vec![other, original], 1)
        } else {
            (vec![original, other], 0)
        };
        node.try_graft_or_splice(children, retained)
    }

    fn has_sequence_filter(&self) -> bool {
        self.depth() >= 2
            && self.parent_kind() == Kind::Filter
            && self
                .0
                .path
                .as_deref()
                .and_then(|frame| frame.parent.as_deref())
                .is_some_and(|frame| frame.parent_tree.kind() == Kind::Sequence)
    }

    fn try_graft_or_splice(
        self,
        children: Vec<Rc<ScheduleTree>>,
        retained: usize,
    ) -> IslResult<Self> {
        if self.has_parent() && self.parent_kind() == Kind::Sequence {
            let i = self.child_position();
            return Ok(self
                .parent()
                .try_splice(i, children)?
                .grandchild(i + retained, 0));
        }
        Ok(self
            .try_replace_tree(Some(branched_tree(children, true)))?
            .grandchild(retained, 0))
    }

    /// Graft a domain or extension tree before this node's instances.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_graft_before(self, graft: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        self.try_graft(graft.borrow().clone(), true)
    }

    /// Graft a domain or extension tree after this node's instances.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_graft_after(self, graft: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        self.try_graft(graft.borrow().clone(), false)
    }

    fn try_graft(self, graft: Self, before: bool) -> IslResult<Self> {
        self.ctx().assert_same(graft.ctx());
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        let extension = match graft.kind() {
            Kind::Domain => {
                if graft.is_subtree_anchored() {
                    return Err(IslError::Unsupported(
                        "cannot graft anchored tree with domain root".into(),
                    ));
                }
                let domain = graft.domain_set();
                let space = SetSpace::set_from_params(domain.parameter_space().clone())
                    .add_set_dims(self.try_schedule_depth()?);
                UnionMap::try_from_domain_and_range(
                    UnionSet::from_set(Set::universe(space)),
                    domain.clone(),
                )?
            }
            Kind::Extension => graft.extension_map().clone(),
            _ => return Err(invalid("expecting domain or extension as root of graft")),
        };
        let new_domain = extension.clone().try_range()?;
        let universe = self.try_universe_domain()?;
        let new_filter = disjoint_filter(new_domain.clone(), &universe)?;
        let other = insert_filter_tree(new_filter, graft.first_child().current_subtree())?;
        let mut node = self;
        if node.depth() >= 3 && node.has_sequence_filter() {
            let parent = node.clone().ancestor(3);
            if parent.kind() == Kind::Extension {
                let ext = parent.extension_map();
                let existing = parent
                    .try_universe_domain()?
                    .try_union(ext.clone().try_universe()?.try_range()?)?;
                if new_domain.try_is_disjoint(&existing)? {
                    let child = parent.child_at(0).current_subtree();
                    let extension = ext.clone().try_union(extension)?;
                    let index = node.clone().parent().child_position();
                    node = parent
                        .try_replace_tree(Some(ScheduleTree::new(Tree::Extension {
                            extension,
                            child,
                        })))?
                        .grandchild(0, index);
                    let original = node.current_subtree().expect("extension sequence filter");
                    let (children, retained) = if before {
                        (vec![other, original], 1)
                    } else {
                        (vec![original, other], 0)
                    };
                    return node.try_graft_or_splice(children, retained);
                }
            }
        }
        let original_filter = disjoint_filter(node.try_domain()?, &new_domain)?;
        let original = insert_filter_tree(original_filter, node.current_subtree())?;
        let (children, retained) = if before {
            (vec![other, original], 1)
        } else {
            (vec![original, other], 0)
        };
        let child = Some(branched_tree(children, true));
        Ok(node
            .try_replace_tree(Some(ScheduleTree::new(Tree::Extension {
                extension,
                child,
            })))?
            .first_child()
            .grandchild(retained, 0))
    }

    /// Align the parameters of the current node's payload.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_align_params(self, model: impl std::borrow::Borrow<Space>) -> IslResult<Self> {
        let model = model.borrow().clone();
        self.ctx().assert_same(model.ctx());
        let model = model.params();
        self.try_edit_payload(|kind| {
            macro_rules! align {
                ($value:ident, $space:ident, $op:ident) => {{
                    check_named_alignment($value.$space(), &model)?;
                    *$value = $value.clone().$op(&model);
                }};
            }
            match kind {
                Tree::Band { state, .. } => {
                    check_named_alignment(state.partial_schedule.space(), &model)?;
                    state.partial_schedule = state.partial_schedule.clone().align_params(&model);
                    check_named_alignment(state.ast_build_options.parameter_space(), &model)?;
                    state.ast_build_options = state.ast_build_options.clone().align_params(&model);
                }
                Tree::Context { context, .. } | Tree::Guard { guard: context, .. } => {
                    align!(context, space, align_params_to);
                }
                Tree::Domain { domain, .. } | Tree::Filter { filter: domain, .. } => {
                    align!(domain, parameter_space, align_params);
                }
                Tree::Expansion {
                    contraction,
                    expansion,
                    ..
                } => {
                    align!(contraction, parameter_space, align_params);
                    align!(expansion, parameter_space, align_params);
                }
                Tree::Extension { extension, .. } => {
                    align!(extension, parameter_space, align_params);
                }
                _ => return Ok(false),
            }
            Ok(true)
        })
    }

    /// Substitute the iteration mapping in the current node's payload.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_pullback_union_pw_multi_aff(
        self,
        mapping: impl std::borrow::Borrow<UnionPwMultiAff>,
    ) -> IslResult<Self> {
        let mapping = mapping.borrow().clone();
        self.ctx().assert_same(mapping.ctx());
        self.try_edit_payload(|kind| {
            match kind {
                Tree::Band { state, .. } => {
                    state.partial_schedule = state
                        .partial_schedule
                        .clone()
                        .try_pullback_union_pw_multi_aff(mapping)?;
                }
                Tree::Domain { domain, .. } | Tree::Filter { filter: domain, .. } => {
                    *domain = domain.clone().try_preimage_union_pw_multi_aff(mapping)?;
                }
                Tree::Expansion { .. } => {
                    return Err(IslError::Unsupported(
                        "cannot pullback expansion node".into(),
                    ));
                }
                Tree::Extension { extension, .. } => {
                    *extension = extension
                        .clone()
                        .try_preimage_range_union_pw_multi_aff(mapping)?;
                }
                _ => return Ok(false),
            }
            Ok(true)
        })
    }

    pub(super) fn try_edit_payload(
        self,
        edit: impl FnOnce(&mut Tree) -> IslResult<bool>,
    ) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let Some(tree) = self.current_subtree() else {
            return Ok(self);
        };
        let mut kind = tree.kind.clone();
        if edit(&mut kind)? {
            self.try_replace_tree(Some(ScheduleTree::new(kind)))
        } else {
            Ok(self)
        }
    }

    /// Attach an expansion schedule at the leaves of this subtree.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_expand(
        self,
        contraction: impl std::borrow::Borrow<UnionPwMultiAff>,
        expansion: impl std::borrow::Borrow<Schedule>,
    ) -> IslResult<Self> {
        let contraction = contraction.borrow().clone();
        let expansion = expansion.borrow().clone();
        self.ctx().assert_same(contraction.ctx());
        self.ctx().assert_same(expansion.ctx());
        let root = expansion.try_into_domain_root()?;
        let expansion = UnionMap::try_from_union_pw_multi_aff(contraction.clone())?
            .try_reverse()?
            .try_intersect_range(root.domain_set().clone())?;
        let expanded_domain = expansion.clone().try_domain()?;
        let tree = ScheduleTree::new(Tree::Expansion {
            contraction,
            expansion,
            child: root.first_child().current_subtree(),
        });
        self.try_map_descendant_bottom_up(|node| {
            if node.kind() != Kind::Leaf {
                return Ok(node);
            }
            let domain = node.try_domain()?;
            let remainder = domain.clone().try_subtract(expanded_domain.clone())?;
            let tree = if remainder.try_is_empty()? {
                tree.clone()
            } else {
                branched_tree(
                    vec![
                        filter_tree(expanded_domain.clone(), Some(tree.clone())),
                        filter_tree(remainder, None),
                    ],
                    false,
                )
            };
            node.try_replace_tree(gist_tree(Some(tree), &domain, &domain, false)?)
        })
    }
}

fn disjoint_filter(domain: UnionSet, other: &UnionSet) -> IslResult<UnionSet> {
    if !domain.try_is_disjoint(other)? {
        return Err(invalid(
            "extension domain should be disjoint from current domain",
        ));
    }
    let universe = domain.clone().try_universe()?;
    if universe.try_is_disjoint(other)? {
        Ok(universe)
    } else {
        Ok(domain)
    }
}

fn gist_tree(
    tree: Subtree,
    outer: &UnionSet,
    context: &UnionSet,
    expanded: bool,
) -> IslResult<Subtree> {
    context.ctx().check_tick()?;
    let Some(tree) = tree else { return Ok(None) };
    let mut kind = tree.kind.clone();
    match &mut kind {
        Tree::Band { state, .. } if !state.partial_schedule.is_empty() => {
            state.partial_schedule = state.partial_schedule.clone().try_gist(context.clone())?;
        }
        Tree::Expansion {
            contraction,
            expansion,
            child,
        } => {
            let inner = context.clone().try_apply(expansion.clone())?;
            *contraction = contraction.clone().try_gist(inner.clone())?;
            *expansion = expansion.clone().try_gist_domain(context.clone())?;
            *child = gist_tree(child.clone(), outer, &inner, true)?;
            if expansion.try_is_identity()? {
                return Ok(child.clone());
            }
            return Ok(Some(ScheduleTree::new(kind)));
        }
        Tree::Extension { extension, child } => {
            let inner = context.clone().try_union(extension.clone().try_range()?)?;
            *child = gist_tree(child.clone(), outer, &inner, expanded)?;
            return Ok(Some(ScheduleTree::new(kind)));
        }
        Tree::Filter { filter, child } => {
            if !expanded && filter.try_is_subset(outer)? {
                return Ok(Some(tree));
            }
            *filter = filter.clone().try_gist(context.clone())?;
            let inner = filter.clone().try_intersect(context.clone())?;
            *child = if inner.try_is_empty()? {
                None
            } else {
                gist_tree(child.clone(), outer, &inner, expanded)?
            };
            return Ok(Some(ScheduleTree::new(kind)));
        }
        Tree::Sequence(children) | Tree::Set(children) => {
            let mut retained = Vec::with_capacity(children.len());
            for child in children {
                context.ctx().check_tick()?;
                let child =
                    gist_tree(Some(child.clone()), outer, context, expanded)?.expect("filter");
                let Tree::Filter { filter, .. } = &child.kind else {
                    unreachable!("gisting a filter preserves its root");
                };
                if !filter.try_is_empty()? {
                    retained.push(child);
                }
            }
            if retained.len() == 1 {
                return Ok(retained[0]
                    .kind
                    .unary_child()
                    .expect("filter child")
                    .clone());
            }
            if retained.is_empty() {
                return Ok(Some(filter_tree(
                    UnionSet::empty(outer.parameter_space().clone()),
                    None,
                )));
            }
            return Ok(Some(branched_tree(retained, tree.kind() == Kind::Sequence)));
        }
        _ => {}
    }
    if let Some(child) = kind.unary_child() {
        let gisted = gist_tree(child.clone(), outer, context, expanded)?;
        let payload_unchanged = match &kind {
            Tree::Context { .. } | Tree::Guard { .. } | Tree::Mark { .. } => true,
            Tree::Band { state, .. } => state.partial_schedule.is_empty(),
            _ => false,
        };
        let child_unchanged = match (child, &gisted) {
            (None, None) => true,
            (Some(old), Some(new)) => Rc::ptr_eq(old, new),
            _ => false,
        };
        if payload_unchanged && child_unchanged {
            return Ok(Some(tree));
        }
        kind = super::replace_child(&kind, 0, gisted);
    }
    Ok(Some(ScheduleTree::new(kind)))
}
