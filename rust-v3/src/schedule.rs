use crate::aff::parameters_match;
use crate::{
    Context, Dyn, Id, KindDowncastError, MultiUnionPwAff, Set, SetSpace, Space, SpaceDim,
    SpaceTuple, TupleSpec, UnionMap, UnionPwMultiAff, UnionSet,
};
use core::fmt;
use std::rc::Rc;

#[cfg(test)]
use std::cell::Cell;

#[cfg(test)]
thread_local! {
    static CURRENT_SUBTREE_READS: Cell<usize> = const { Cell::new(0) };
    static CURSOR_PATH_STEPS: Cell<usize> = const { Cell::new(0) };
}

#[inline]
fn record_current_subtree_read() {
    #[cfg(test)]
    CURRENT_SUBTREE_READS.with(|reads| reads.set(reads.get() + 1));
}

#[inline]
fn record_cursor_path_step() {
    #[cfg(test)]
    CURSOR_PATH_STEPS.with(|steps| steps.set(steps.get() + 1));
}

/// Loop-generation policy attached to one schedule-band member.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum AstLoopType {
    #[default]
    Default,
    Atomic,
    Unroll,
    Separate,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ScheduleNodeKind {
    Band,
    Context,
    Domain,
    Expansion,
    Extension,
    Filter,
    Leaf,
    Guard,
    Mark,
    Sequence,
    Set,
}

#[derive(Clone, Debug)]
struct BandState<'id> {
    partial_schedule: MultiUnionPwAff<'id, Dyn>,
    coincident: Vec<bool>,
    permutable: bool,
    anchored: bool,
    ast_build_options: UnionSet<'id, Dyn>,
    loop_types: Vec<AstLoopType>,
    isolate_loop_types: Vec<AstLoopType>,
}

impl<'id> BandState<'id> {
    #[track_caller]
    fn new(
        partial_schedule: MultiUnionPwAff<'id, Dyn>,
        coincident: Vec<bool>,
        permutable: bool,
        anchored: bool,
        ast_build_options: UnionSet<'id, Dyn>,
        loop_types: Vec<AstLoopType>,
        isolate_loop_types: Vec<AstLoopType>,
    ) -> Self {
        let members = partial_schedule.len();
        assert_eq!(coincident.len(), members, "band coincidence arity mismatch");
        assert_eq!(loop_types.len(), members, "band loop-type arity mismatch");
        assert_eq!(
            isolate_loop_types.len(),
            members,
            "band isolate-loop-type arity mismatch"
        );
        Self {
            partial_schedule,
            coincident,
            permutable,
            anchored,
            ast_build_options,
            loop_types,
            isolate_loop_types,
        }
    }
}

#[derive(Clone, Debug)]
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "expansion and extension producers are excluded; validated test fixtures cover their stored states"
    )
)]
enum ScheduleTreeKind<'id> {
    Band {
        state: BandState<'id>,
        child: Option<Rc<ScheduleTree<'id>>>,
    },
    Context {
        context: Set<'id, Dyn>,
        child: Option<Rc<ScheduleTree<'id>>>,
    },
    Domain {
        domain: UnionSet<'id, Dyn>,
        child: Option<Rc<ScheduleTree<'id>>>,
    },
    Expansion {
        contraction: UnionPwMultiAff<'id>,
        expansion: UnionMap<'id, Dyn, Dyn>,
        child: Option<Rc<ScheduleTree<'id>>>,
    },
    Extension {
        extension: UnionMap<'id, Dyn, Dyn>,
        child: Option<Rc<ScheduleTree<'id>>>,
    },
    Filter {
        filter: UnionSet<'id, Dyn>,
        child: Option<Rc<ScheduleTree<'id>>>,
    },
    Leaf,
    Guard {
        guard: Set<'id, Dyn>,
        child: Option<Rc<ScheduleTree<'id>>>,
    },
    Mark {
        mark: Id<'id>,
        child: Option<Rc<ScheduleTree<'id>>>,
    },
    Sequence(Vec<Rc<ScheduleTree<'id>>>),
    Set(Vec<Rc<ScheduleTree<'id>>>),
}

impl<'id> ScheduleTreeKind<'id> {
    fn kind(&self) -> ScheduleNodeKind {
        match self {
            Self::Band { .. } => ScheduleNodeKind::Band,
            Self::Context { .. } => ScheduleNodeKind::Context,
            Self::Domain { .. } => ScheduleNodeKind::Domain,
            Self::Expansion { .. } => ScheduleNodeKind::Expansion,
            Self::Extension { .. } => ScheduleNodeKind::Extension,
            Self::Filter { .. } => ScheduleNodeKind::Filter,
            Self::Leaf => ScheduleNodeKind::Leaf,
            Self::Guard { .. } => ScheduleNodeKind::Guard,
            Self::Mark { .. } => ScheduleNodeKind::Mark,
            Self::Sequence(_) => ScheduleNodeKind::Sequence,
            Self::Set(_) => ScheduleNodeKind::Set,
        }
    }

    fn child_count(&self) -> usize {
        match self {
            Self::Leaf => 0,
            Self::Sequence(children) | Self::Set(children) => children.len(),
            Self::Band { .. }
            | Self::Context { .. }
            | Self::Domain { .. }
            | Self::Expansion { .. }
            | Self::Extension { .. }
            | Self::Filter { .. }
            | Self::Guard { .. }
            | Self::Mark { .. } => 1,
        }
    }

    fn unary_child(&self) -> Option<&Option<Rc<ScheduleTree<'id>>>> {
        match self {
            Self::Band { child, .. }
            | Self::Context { child, .. }
            | Self::Domain { child, .. }
            | Self::Expansion { child, .. }
            | Self::Extension { child, .. }
            | Self::Filter { child, .. }
            | Self::Guard { child, .. }
            | Self::Mark { child, .. } => Some(child),
            Self::Leaf | Self::Sequence(_) | Self::Set(_) => None,
        }
    }

    fn self_anchored(&self) -> bool {
        match self {
            Self::Band { state, .. } => state.anchored,
            Self::Context { .. } | Self::Extension { .. } | Self::Guard { .. } => true,
            _ => false,
        }
    }
}

#[derive(Clone, Debug)]
struct ScheduleTree<'id> {
    kind: ScheduleTreeKind<'id>,
    anchored: bool,
}

impl<'id> ScheduleTree<'id> {
    #[track_caller]
    fn new(kind: ScheduleTreeKind<'id>) -> Rc<Self> {
        match &kind {
            ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => {
                assert!(!children.is_empty(), "sequence/set nodes require children");
            }
            _ => {}
        }
        let anchored = kind.self_anchored() || children_of(&kind).any(|child| child.anchored);
        crate::cow::new(Self { kind, anchored })
    }
}

fn children_of<'a, 'id>(
    kind: &'a ScheduleTreeKind<'id>,
) -> impl Iterator<Item = &'a Rc<ScheduleTree<'id>>> {
    let unary = kind.unary_child().and_then(Option::as_ref);
    let multiple = match kind {
        ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => {
            Some(children.as_slice())
        }
        _ => None,
    };
    unary.into_iter().chain(multiple.into_iter().flatten())
}

struct ScheduleCore<'id, S> {
    domain: UnionSet<'id, S>,
    root: Rc<ScheduleTree<'id>>,
}

impl<'id, S> Clone for ScheduleCore<'id, S> {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            root: Rc::clone(&self.root),
        }
    }
}

/// A persistent schedule tree over a statically described statement domain.
pub struct Schedule<'id, S = Dyn>(Rc<ScheduleCore<'id, S>>);

impl<'id, S> Clone for Schedule<'id, S> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id, S: TupleSpec> Schedule<'id, S> {
    #[must_use]
    pub fn from_domain(domain: UnionSet<'id, S>) -> Self {
        let tree_domain = domain.clone().erase();
        Self(crate::cow::new(ScheduleCore {
            domain,
            root: ScheduleTree::new(ScheduleTreeKind::Domain {
                domain: tree_domain,
                child: None,
            }),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.domain.ctx()
    }

    #[must_use]
    pub fn domain(&self) -> &UnionSet<'id, S> {
        &self.0.domain
    }

    pub fn root(&self) -> ScheduleNode<'id, S> {
        ScheduleNode(crate::cow::new(CursorState {
            schedule: self.clone(),
            current: CursorSubtree::Explicit(Rc::clone(&self.0.root)),
            path: None,
        }))
    }

    fn with_root(&self, root: Rc<ScheduleTree<'id>>) -> Self {
        Self(crate::cow::new(ScheduleCore {
            domain: self.0.domain.clone(),
            root,
        }))
    }
}

impl<S> fmt::Debug for Schedule<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Schedule")
            .field("domain", &self.0.domain)
            .field("root_kind", &self.0.root.kind.kind())
            .finish()
    }
}

#[derive(Clone)]
enum CursorSubtree<'id> {
    Explicit(Rc<ScheduleTree<'id>>),
    ImplicitLeaf,
}

impl<'id> CursorSubtree<'id> {
    fn resolved(&self) -> ResolvedNode<'_, 'id> {
        match self {
            Self::Explicit(tree) => ResolvedNode::Explicit(tree),
            Self::ImplicitLeaf => ResolvedNode::ImplicitLeaf,
        }
    }

    fn explicit(&self) -> Option<Rc<ScheduleTree<'id>>> {
        match self {
            Self::Explicit(tree) => Some(Rc::clone(tree)),
            Self::ImplicitLeaf => None,
        }
    }
}

struct CursorFrame<'id> {
    parent: Option<Rc<CursorFrame<'id>>>,
    parent_tree: Rc<ScheduleTree<'id>>,
    index: usize,
    depth: usize,
}

impl<'id> Clone for CursorFrame<'id> {
    fn clone(&self) -> Self {
        Self {
            parent: self.parent.clone(),
            parent_tree: Rc::clone(&self.parent_tree),
            index: self.index,
            depth: self.depth,
        }
    }
}

struct CursorState<'id, S> {
    schedule: Schedule<'id, S>,
    current: CursorSubtree<'id>,
    path: Option<Rc<CursorFrame<'id>>>,
}

impl<'id, S> Clone for CursorState<'id, S> {
    fn clone(&self) -> Self {
        Self {
            schedule: self.schedule.clone(),
            current: self.current.clone(),
            path: self.path.clone(),
        }
    }
}

/// An O(1)-clone cursor retaining its schedule, exact zipper, and resolved current subtree.
#[must_use]
pub struct ScheduleNode<'id, S = Dyn>(Rc<CursorState<'id, S>>);

impl<'id, S> Clone for ScheduleNode<'id, S> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id, S: TupleSpec> ScheduleNode<'id, S> {
    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.schedule.ctx()
    }

    #[must_use]
    pub fn schedule(&self) -> &Schedule<'id, S> {
        &self.0.schedule
    }

    #[must_use]
    pub fn kind(&self) -> ScheduleNodeKind {
        self.resolved().kind()
    }

    #[must_use]
    pub fn depth(&self) -> usize {
        self.0.path.as_ref().map_or(0, |frame| frame.depth)
    }

    #[must_use]
    pub fn is_subtree_anchored(&self) -> bool {
        match self.resolved() {
            ResolvedNode::Explicit(tree) => tree.anchored,
            ResolvedNode::ImplicitLeaf => false,
        }
    }

    #[must_use]
    pub fn child_count(&self) -> usize {
        self.resolved().child_count()
    }

    #[must_use]
    pub fn has_parent(&self) -> bool {
        self.0.path.is_some()
    }

    #[must_use]
    pub fn has_previous_sibling(&self) -> bool {
        self.0.path.as_ref().is_some_and(|frame| frame.index > 0)
    }

    #[must_use]
    pub fn has_next_sibling(&self) -> bool {
        self.0
            .path
            .as_ref()
            .is_some_and(|frame| frame.index + 1 < frame.parent_tree.kind.child_count())
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this cursor points at the root.
    pub fn child_position(&self) -> usize {
        self.0
            .path
            .as_ref()
            .map(|frame| frame.index)
            .expect("schedule root has no child position")
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this cursor points at the root.
    pub fn parent_kind(&self) -> ScheduleNodeKind {
        self.0
            .path
            .as_ref()
            .map(|frame| frame.parent_tree.kind.kind())
            .expect("schedule root has no parent")
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if this cursor points at the root.
    pub fn parent(mut self) -> Self {
        assert!(self.has_parent(), "schedule root has no parent");
        record_cursor_path_step();
        let state = crate::cow::make_mut(&mut self.0);
        let frame = state.path.take().expect("checked parent");
        let (path, parent_tree) = match Rc::try_unwrap(frame) {
            Ok(frame) => (frame.parent, frame.parent_tree),
            Err(frame) => (frame.parent.clone(), Rc::clone(&frame.parent_tree)),
        };
        state.path = path;
        state.current = CursorSubtree::Explicit(parent_tree);
        self
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if `generation` exceeds this cursor's depth.
    pub fn ancestor(mut self, generation: usize) -> Self {
        assert!(
            generation <= self.depth(),
            "schedule ancestor generation out of bounds"
        );
        for _ in 0..generation {
            self = self.parent();
        }
        self
    }

    pub fn root(self) -> Self {
        let depth = self.depth();
        self.ancestor(depth)
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if this cursor has fewer than two ancestors.
    pub fn grandparent(self) -> Self {
        self.ancestor(2)
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if `index` is outside this node's children.
    pub fn child(mut self, index: usize) -> Self {
        let parent_tree = match &self.0.current {
            CursorSubtree::Explicit(tree) => Rc::clone(tree),
            CursorSubtree::ImplicitLeaf => panic!("schedule child out of bounds"),
        };
        record_cursor_path_step();
        let child = cursor_child(&parent_tree, index);
        let state = crate::cow::make_mut(&mut self.0);
        let parent = state.path.take();
        let depth = parent.as_ref().map_or(1, |frame| frame.depth + 1);
        state.path = Some(crate::cow::new(CursorFrame {
            parent,
            parent_tree,
            index,
            depth,
        }));
        state.current = child;
        self
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if `index` is outside this node's children.
    pub fn child_at(&self, index: usize) -> Self {
        self.clone().child(index)
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if this node has no children.
    pub fn first_child(self) -> Self {
        self.child(0)
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if either child position is invalid.
    pub fn grandchild(self, first: usize, second: usize) -> Self {
        self.child(first).child(second)
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if this cursor has no previous sibling.
    pub fn previous_sibling(mut self) -> Self {
        assert!(
            self.has_previous_sibling(),
            "schedule node has no previous sibling"
        );
        let frame = self.0.path.as_ref().expect("checked sibling");
        let index = frame.index - 1;
        record_cursor_path_step();
        let current = cursor_child(&frame.parent_tree, index);
        let state = crate::cow::make_mut(&mut self.0);
        crate::cow::make_mut(state.path.as_mut().expect("checked sibling")).index = index;
        state.current = current;
        self
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if this cursor has no next sibling.
    pub fn next_sibling(mut self) -> Self {
        assert!(self.has_next_sibling(), "schedule node has no next sibling");
        let frame = self.0.path.as_ref().expect("checked sibling");
        let index = frame.index + 1;
        record_cursor_path_step();
        let current = cursor_child(&frame.parent_tree, index);
        let state = crate::cow::make_mut(&mut self.0);
        crate::cow::make_mut(state.path.as_mut().expect("checked sibling")).index = index;
        state.current = current;
        self
    }

    #[track_caller]
    pub fn replace_with(self, replacement: &Self) -> Self {
        self.replace_current_subtree(replacement.0.current.clone())
    }

    #[must_use]
    pub fn same_position<T: TupleSpec>(&self, other: &ScheduleNode<'id, T>) -> bool {
        if Rc::as_ptr(&self.0.schedule.0).cast::<()>()
            != Rc::as_ptr(&other.0.schedule.0).cast::<()>()
            || self.depth() != other.depth()
        {
            return false;
        }

        let mut left = self.0.path.as_deref();
        let mut right = other.0.path.as_deref();
        loop {
            match (left, right) {
                (None, None) => return true,
                (Some(left_frame), Some(right_frame)) if left_frame.index == right_frame.index => {
                    record_cursor_path_step();
                    left = left_frame.parent.as_deref();
                    right = right_frame.parent.as_deref();
                }
                _ => return false,
            }
        }
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter spaces differ.
    pub fn insert_partial_schedule(
        self,
        partial_schedule: MultiUnionPwAff<'id, Dyn>,
    ) -> BandNode<'id, S> {
        assert!(
            parameters_match(
                self.0.schedule.domain().parameter_space(),
                partial_schedule.space(),
            ),
            "partial schedule has a different parameter space"
        );
        let members = partial_schedule.len();
        let ast_build_options = UnionSet::empty(partial_schedule.space().parameter_space());
        let state = BandState::new(
            partial_schedule,
            vec![false; members],
            false,
            false,
            ast_build_options,
            vec![AstLoopType::Default; members],
            vec![AstLoopType::Default; members],
        );
        BandNode(self.insert_unary(|child| ScheduleTreeKind::Band { state, child }))
    }

    #[track_caller]
    pub fn insert_context(self, context: Set<'id, Dyn>) -> ContextNode<'id, S> {
        self.validate_parameter_payload(context.space(), "context");
        ContextNode(self.insert_unary(|child| ScheduleTreeKind::Context { context, child }))
    }

    #[track_caller]
    pub fn insert_filter(self, filter: UnionSet<'id, Dyn>) -> FilterNode<'id, S> {
        self.validate_parameter_payload(filter.parameter_space(), "filter");
        FilterNode(self.insert_unary(|child| ScheduleTreeKind::Filter { filter, child }))
    }

    #[track_caller]
    pub fn insert_guard(self, guard: Set<'id, Dyn>) -> GuardNode<'id, S> {
        self.validate_parameter_payload(guard.space(), "guard");
        GuardNode(self.insert_unary(|child| ScheduleTreeKind::Guard { guard, child }))
    }

    #[track_caller]
    pub fn insert_mark(self, mark: Id<'id>) -> MarkNode<'id, S> {
        MarkNode(self.insert_unary(|child| ScheduleTreeKind::Mark { mark, child }))
    }

    #[track_caller]
    pub fn insert_sequence(
        self,
        filters: impl IntoIterator<Item = UnionSet<'id, Dyn>>,
    ) -> SequenceNode<'id, S> {
        SequenceNode(self.insert_filter_children(filters, true))
    }

    #[track_caller]
    pub fn insert_set(
        self,
        filters: impl IntoIterator<Item = UnionSet<'id, Dyn>>,
    ) -> SetNode<'id, S> {
        SetNode(self.insert_filter_children(filters, false))
    }

    fn validate_parameter_payload(&self, payload_space: &Space<'id>, name: &str) {
        assert!(
            parameters_match(self.0.schedule.domain().parameter_space(), payload_space),
            "schedule {name} has a different parameter space"
        );
    }

    fn insert_unary(
        self,
        make_kind: impl FnOnce(Option<Rc<ScheduleTree<'id>>>) -> ScheduleTreeKind<'id>,
    ) -> Self {
        let child = self.current_subtree();
        self.replace_current(ScheduleTree::new(make_kind(child)))
    }

    fn insert_filter_children(
        self,
        filters: impl IntoIterator<Item = UnionSet<'id, Dyn>>,
        sequence: bool,
    ) -> Self {
        let child = self.current_subtree();
        let children = filters
            .into_iter()
            .map(|filter| {
                self.validate_parameter_payload(filter.parameter_space(), "filter");
                ScheduleTree::new(ScheduleTreeKind::Filter {
                    filter,
                    child: child.clone(),
                })
            })
            .collect::<Vec<_>>();
        let kind = if sequence {
            ScheduleTreeKind::Sequence(children)
        } else {
            ScheduleTreeKind::Set(children)
        };
        self.replace_current(ScheduleTree::new(kind))
    }

    fn current_subtree(&self) -> Option<Rc<ScheduleTree<'id>>> {
        self.0.current.explicit()
    }

    fn replace_current(self, replacement: Rc<ScheduleTree<'id>>) -> Self {
        self.replace_current_subtree(CursorSubtree::Explicit(replacement))
    }

    fn replace_current_subtree(mut self, replacement: CursorSubtree<'id>) -> Self {
        let mut ancestors = Vec::with_capacity(self.depth());
        let mut path = self.0.path.as_deref();
        while let Some(frame) = path {
            record_cursor_path_step();
            ancestors.push((Rc::clone(&frame.parent_tree), frame.index));
            path = frame.parent.as_deref();
        }

        let requires_explicit_leaf = ancestors.first().is_none_or(|(parent, _)| {
            matches!(
                parent.kind,
                ScheduleTreeKind::Sequence(_) | ScheduleTreeKind::Set(_)
            )
        });
        let replacement =
            if requires_explicit_leaf && matches!(replacement, CursorSubtree::ImplicitLeaf) {
                CursorSubtree::Explicit(ScheduleTree::new(ScheduleTreeKind::Leaf))
            } else {
                replacement
            };

        let mut child = replacement.explicit();
        let mut rebuilt = Vec::with_capacity(ancestors.len());
        for (parent, index) in ancestors {
            record_cursor_path_step();
            let parent = ScheduleTree::new(replace_child(&parent.kind, index, child));
            child = Some(Rc::clone(&parent));
            rebuilt.push((parent, index));
        }
        let root = child.unwrap_or_else(|| ScheduleTree::new(ScheduleTreeKind::Leaf));
        let schedule = self.0.schedule.with_root(Rc::clone(&root));

        let mut path = None;
        for (depth, (parent_tree, index)) in rebuilt.into_iter().rev().enumerate() {
            path = Some(crate::cow::new(CursorFrame {
                parent: path,
                parent_tree,
                index,
                depth: depth + 1,
            }));
        }

        let state = crate::cow::make_mut(&mut self.0);
        state.schedule = schedule;
        state.current = replacement;
        state.path = path;
        self
    }

    fn update_band_state(self, update: impl FnOnce(&mut BandState<'id>)) -> Self {
        let (mut state, child) = match self.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Band { state, child },
                ..
            }) => (state.clone(), child.clone()),
            _ => unreachable!("checked band refinement"),
        };
        update(&mut state);
        self.replace_current(ScheduleTree::new(ScheduleTreeKind::Band { state, child }))
    }

    #[cfg(test)]
    fn insert_expansion_fixture(
        self,
        contraction: UnionPwMultiAff<'id>,
        expansion: UnionMap<'id, Dyn, Dyn>,
    ) -> ExpansionNode<'id, S> {
        self.validate_parameter_payload(contraction.parameter_space(), "contraction");
        self.validate_parameter_payload(expansion.parameter_space(), "expansion");
        ExpansionNode(self.insert_unary(|child| ScheduleTreeKind::Expansion {
            contraction,
            expansion,
            child,
        }))
    }

    #[cfg(test)]
    fn insert_extension_fixture(self, extension: UnionMap<'id, Dyn, Dyn>) -> ExtensionNode<'id, S> {
        self.validate_parameter_payload(extension.parameter_space(), "extension");
        ExtensionNode(self.insert_unary(|child| ScheduleTreeKind::Extension { extension, child }))
    }

    #[must_use]
    pub fn view(&self) -> ScheduleNodeView<'id, '_, S> {
        match self.kind() {
            ScheduleNodeKind::Band => ScheduleNodeView::Band(BandNodeRef { node: self }),
            ScheduleNodeKind::Context => ScheduleNodeView::Context(ContextNodeRef { node: self }),
            ScheduleNodeKind::Domain => ScheduleNodeView::Domain(DomainNodeRef { node: self }),
            ScheduleNodeKind::Expansion => {
                ScheduleNodeView::Expansion(ExpansionNodeRef { node: self })
            }
            ScheduleNodeKind::Extension => {
                ScheduleNodeView::Extension(ExtensionNodeRef { node: self })
            }
            ScheduleNodeKind::Filter => ScheduleNodeView::Filter(FilterNodeRef { node: self }),
            ScheduleNodeKind::Leaf => ScheduleNodeView::Leaf(LeafNodeRef { node: self }),
            ScheduleNodeKind::Guard => ScheduleNodeView::Guard(GuardNodeRef { node: self }),
            ScheduleNodeKind::Mark => ScheduleNodeView::Mark(MarkNodeRef { node: self }),
            ScheduleNodeKind::Sequence => {
                ScheduleNodeView::Sequence(SequenceNodeRef { node: self })
            }
            ScheduleNodeKind::Set => ScheduleNodeView::Set(SetNodeRef { node: self }),
        }
    }

    #[must_use]
    pub fn into_owned(self) -> ScheduleNodeOwned<'id, S> {
        match self.kind() {
            ScheduleNodeKind::Band => ScheduleNodeOwned::Band(BandNode(self)),
            ScheduleNodeKind::Context => ScheduleNodeOwned::Context(ContextNode(self)),
            ScheduleNodeKind::Domain => ScheduleNodeOwned::Domain(DomainNode(self)),
            ScheduleNodeKind::Expansion => ScheduleNodeOwned::Expansion(ExpansionNode(self)),
            ScheduleNodeKind::Extension => ScheduleNodeOwned::Extension(ExtensionNode(self)),
            ScheduleNodeKind::Filter => ScheduleNodeOwned::Filter(FilterNode(self)),
            ScheduleNodeKind::Leaf => ScheduleNodeOwned::Leaf(LeafNode(self)),
            ScheduleNodeKind::Guard => ScheduleNodeOwned::Guard(GuardNode(self)),
            ScheduleNodeKind::Mark => ScheduleNodeOwned::Mark(MarkNode(self)),
            ScheduleNodeKind::Sequence => ScheduleNodeOwned::Sequence(SequenceNode(self)),
            ScheduleNodeKind::Set => ScheduleNodeOwned::Set(SetNode(self)),
        }
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a band.
    pub fn try_into_band(
        self,
    ) -> Result<BandNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Band, BandNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a context.
    pub fn try_into_context(
        self,
    ) -> Result<ContextNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Context, ContextNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a domain.
    pub fn try_into_domain(
        self,
    ) -> Result<DomainNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Domain, DomainNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not an expansion.
    pub fn try_into_expansion(
        self,
    ) -> Result<ExpansionNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Expansion, ExpansionNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not an extension.
    pub fn try_into_extension(
        self,
    ) -> Result<ExtensionNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Extension, ExtensionNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a filter.
    pub fn try_into_filter(
        self,
    ) -> Result<FilterNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Filter, FilterNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a leaf.
    pub fn try_into_leaf(
        self,
    ) -> Result<LeafNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Leaf, LeafNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a guard.
    pub fn try_into_guard(
        self,
    ) -> Result<GuardNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Guard, GuardNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a mark.
    pub fn try_into_mark(
        self,
    ) -> Result<MarkNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Mark, MarkNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a sequence.
    pub fn try_into_sequence(
        self,
    ) -> Result<SequenceNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Sequence, SequenceNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a set.
    pub fn try_into_set(
        self,
    ) -> Result<SetNode<'id, S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Set, SetNode)
    }

    fn try_owned<T>(
        self,
        expected: ScheduleNodeKind,
        wrap: impl FnOnce(Self) -> T,
    ) -> Result<T, KindDowncastError<Self, ScheduleNodeKind>> {
        let actual = self.kind();
        if actual == expected {
            Ok(wrap(self))
        } else {
            Err(KindDowncastError::new(self, expected, actual))
        }
    }

    fn resolved(&self) -> ResolvedNode<'_, 'id> {
        record_current_subtree_read();
        self.0.current.resolved()
    }
}

impl<S> fmt::Debug for ScheduleNode<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScheduleNode")
            .field(
                "depth",
                &self.0.path.as_ref().map_or(0, |frame| frame.depth),
            )
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Copy)]
enum ResolvedNode<'a, 'id> {
    Explicit(&'a ScheduleTree<'id>),
    ImplicitLeaf,
}

impl ResolvedNode<'_, '_> {
    fn kind(self) -> ScheduleNodeKind {
        match self {
            Self::Explicit(tree) => tree.kind.kind(),
            Self::ImplicitLeaf => ScheduleNodeKind::Leaf,
        }
    }

    fn child_count(self) -> usize {
        match self {
            Self::Explicit(tree) => tree.kind.child_count(),
            Self::ImplicitLeaf => 0,
        }
    }
}

fn cursor_child<'id>(tree: &Rc<ScheduleTree<'id>>, index: usize) -> CursorSubtree<'id> {
    assert!(
        index < tree.kind.child_count(),
        "schedule child out of bounds"
    );
    match &tree.kind {
        ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => {
            CursorSubtree::Explicit(Rc::clone(&children[index]))
        }
        kind => match kind.unary_child().expect("leaf has no children").as_ref() {
            Some(child) => CursorSubtree::Explicit(Rc::clone(child)),
            None => CursorSubtree::ImplicitLeaf,
        },
    }
}

fn replace_child<'id>(
    kind: &ScheduleTreeKind<'id>,
    index: usize,
    replacement: Option<Rc<ScheduleTree<'id>>>,
) -> ScheduleTreeKind<'id> {
    macro_rules! unary {
        ($variant:ident, $($field:ident),+ $(,)?) => {{
            assert_eq!(index, 0, "unary schedule child out of bounds");
            ScheduleTreeKind::$variant {
                $($field: $field.clone(),)+
                child: replacement,
            }
        }};
    }
    match kind {
        ScheduleTreeKind::Band { state, .. } => unary!(Band, state),
        ScheduleTreeKind::Context { context, .. } => unary!(Context, context),
        ScheduleTreeKind::Domain { domain, .. } => unary!(Domain, domain),
        ScheduleTreeKind::Expansion {
            contraction,
            expansion,
            ..
        } => unary!(Expansion, contraction, expansion),
        ScheduleTreeKind::Extension { extension, .. } => unary!(Extension, extension),
        ScheduleTreeKind::Filter { filter, .. } => unary!(Filter, filter),
        ScheduleTreeKind::Guard { guard, .. } => unary!(Guard, guard),
        ScheduleTreeKind::Mark { mark, .. } => unary!(Mark, mark),
        ScheduleTreeKind::Sequence(children) => {
            let mut children = children.clone();
            children[index] =
                replacement.unwrap_or_else(|| ScheduleTree::new(ScheduleTreeKind::Leaf));
            ScheduleTreeKind::Sequence(children)
        }
        ScheduleTreeKind::Set(children) => {
            let mut children = children.clone();
            children[index] =
                replacement.unwrap_or_else(|| ScheduleTree::new(ScheduleTreeKind::Leaf));
            ScheduleTreeKind::Set(children)
        }
        ScheduleTreeKind::Leaf => panic!("leaf has no children"),
    }
}

macro_rules! node_ref {
    ($name:ident) => {
        pub struct $name<'id, 'a, S = Dyn> {
            node: &'a ScheduleNode<'id, S>,
        }

        impl<'id, 'a, S> $name<'id, 'a, S> {
            pub fn as_node(&self) -> &ScheduleNode<'id, S> {
                self.node
            }
        }
    };
}

node_ref!(BandNodeRef);
node_ref!(ContextNodeRef);
node_ref!(DomainNodeRef);
node_ref!(ExpansionNodeRef);
node_ref!(ExtensionNodeRef);
node_ref!(FilterNodeRef);
node_ref!(LeafNodeRef);
node_ref!(GuardNodeRef);
node_ref!(MarkNodeRef);
node_ref!(SequenceNodeRef);
node_ref!(SetNodeRef);

impl<'id, S: TupleSpec> BandNodeRef<'id, '_, S> {
    fn state(&self) -> &BandState<'id> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Band { state, .. },
                ..
            }) => state,
            _ => unreachable!("checked band refinement"),
        }
    }

    #[must_use]
    pub fn partial_schedule(&self) -> MultiUnionPwAff<'id, Dyn, Dyn> {
        self.state().partial_schedule.clone()
    }

    #[must_use]
    pub fn space(&self) -> Space<'id> {
        self.state().partial_schedule.space().clone()
    }

    #[must_use]
    pub fn n_members(&self) -> usize {
        self.state().partial_schedule.len()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the band members.
    pub fn member_coincident(&self, position: usize) -> bool {
        *self
            .state()
            .coincident
            .get(position)
            .expect("band member out of bounds")
    }

    #[must_use]
    pub fn is_permutable(&self) -> bool {
        self.state().permutable
    }

    #[must_use]
    pub fn ast_build_options(&self) -> UnionSet<'id, Dyn> {
        self.state().ast_build_options.clone()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the band members.
    pub fn member_ast_loop_type(&self, position: usize) -> AstLoopType {
        *self
            .state()
            .loop_types
            .get(position)
            .expect("band member out of bounds")
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the band members.
    pub fn member_isolate_ast_loop_type(&self, position: usize) -> AstLoopType {
        *self
            .state()
            .isolate_loop_types
            .get(position)
            .expect("band member out of bounds")
    }
}

impl<'id, S: TupleSpec> ContextNodeRef<'id, '_, S> {
    #[must_use]
    pub fn context(&self) -> &Set<'id, Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Context { context, .. },
                ..
            }) => context,
            _ => unreachable!("checked context refinement"),
        }
    }
}

impl<'id, S: TupleSpec> DomainNodeRef<'id, '_, S> {
    #[must_use]
    pub fn domain(&self) -> &UnionSet<'id, Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Domain { domain, .. },
                ..
            }) => domain,
            _ => unreachable!("checked domain refinement"),
        }
    }
}

impl<'id, S: TupleSpec> ExpansionNodeRef<'id, '_, S> {
    #[must_use]
    pub fn contraction(&self) -> &UnionPwMultiAff<'id> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Expansion { contraction, .. },
                ..
            }) => contraction,
            _ => unreachable!("checked expansion refinement"),
        }
    }

    #[must_use]
    pub fn expansion(&self) -> &UnionMap<'id, Dyn, Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Expansion { expansion, .. },
                ..
            }) => expansion,
            _ => unreachable!("checked expansion refinement"),
        }
    }
}

impl<'id, S: TupleSpec> ExtensionNodeRef<'id, '_, S> {
    #[must_use]
    pub fn extension(&self) -> &UnionMap<'id, Dyn, Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Extension { extension, .. },
                ..
            }) => extension,
            _ => unreachable!("checked extension refinement"),
        }
    }
}

impl<'id, S: TupleSpec> FilterNodeRef<'id, '_, S> {
    #[must_use]
    pub fn filter(&self) -> &UnionSet<'id, Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Filter { filter, .. },
                ..
            }) => filter,
            _ => unreachable!("checked filter refinement"),
        }
    }
}

impl<'id, S: TupleSpec> GuardNodeRef<'id, '_, S> {
    #[must_use]
    pub fn guard(&self) -> &Set<'id, Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Guard { guard, .. },
                ..
            }) => guard,
            _ => unreachable!("checked guard refinement"),
        }
    }
}

impl<'id, S: TupleSpec> MarkNodeRef<'id, '_, S> {
    #[must_use]
    pub fn mark(&self) -> &Id<'id> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Mark { mark, .. },
                ..
            }) => mark,
            _ => unreachable!("checked mark refinement"),
        }
    }
}

pub enum ScheduleNodeView<'id, 'a, S = Dyn> {
    Band(BandNodeRef<'id, 'a, S>),
    Context(ContextNodeRef<'id, 'a, S>),
    Domain(DomainNodeRef<'id, 'a, S>),
    Expansion(ExpansionNodeRef<'id, 'a, S>),
    Extension(ExtensionNodeRef<'id, 'a, S>),
    Filter(FilterNodeRef<'id, 'a, S>),
    Leaf(LeafNodeRef<'id, 'a, S>),
    Guard(GuardNodeRef<'id, 'a, S>),
    Mark(MarkNodeRef<'id, 'a, S>),
    Sequence(SequenceNodeRef<'id, 'a, S>),
    Set(SetNodeRef<'id, 'a, S>),
}

macro_rules! node_owned {
    ($name:ident) => {
        #[must_use]
        pub struct $name<'id, S = Dyn>(ScheduleNode<'id, S>);

        impl<'id, S> $name<'id, S> {
            pub fn as_node(&self) -> &ScheduleNode<'id, S> {
                &self.0
            }

            pub fn into_node(self) -> ScheduleNode<'id, S> {
                self.0
            }
        }

        impl<'id, S> Clone for $name<'id, S> {
            fn clone(&self) -> Self {
                Self(self.0.clone())
            }
        }
    };
}

node_owned!(BandNode);
node_owned!(ContextNode);
node_owned!(DomainNode);
node_owned!(ExpansionNode);
node_owned!(ExtensionNode);
node_owned!(FilterNode);
node_owned!(LeafNode);
node_owned!(GuardNode);
node_owned!(MarkNode);
node_owned!(SequenceNode);
node_owned!(SetNode);

impl<'id, S: TupleSpec> BandNode<'id, S> {
    fn state(&self) -> &BandState<'id> {
        match self.0.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Band { state, .. },
                ..
            }) => state,
            _ => unreachable!("checked band refinement"),
        }
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the band members.
    pub fn set_member_coincident(self, position: usize, coincident: bool) -> Self {
        assert!(
            position < self.state().partial_schedule.len(),
            "band member out of bounds"
        );
        Self(
            self.0
                .update_band_state(|state| state.coincident[position] = coincident),
        )
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the band members.
    pub fn set_member_ast_loop_type(self, position: usize, loop_type: AstLoopType) -> Self {
        assert!(
            position < self.state().partial_schedule.len(),
            "band member out of bounds"
        );
        Self(
            self.0
                .update_band_state(|state| state.loop_types[position] = loop_type),
        )
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the band members.
    pub fn set_member_isolate_ast_loop_type(self, position: usize, loop_type: AstLoopType) -> Self {
        assert!(
            position < self.state().partial_schedule.len(),
            "band member out of bounds"
        );
        Self(
            self.0
                .update_band_state(|state| state.isolate_loop_types[position] = loop_type),
        )
    }

    pub fn set_permutable(self, permutable: bool) -> Self {
        Self(
            self.0
                .update_band_state(|state| state.permutable = permutable),
        )
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if `options` has a different parameter space.
    pub fn set_ast_build_options(self, options: UnionSet<'id, Dyn>) -> Self {
        assert!(
            parameters_match(
                self.state().partial_schedule.space(),
                options.parameter_space()
            ),
            "AST build options have a different parameter space"
        );
        let anchored = options.entries().any(|option| {
            let space = option.space();
            space.nested(SpaceTuple::Set).is_some()
                && space.tuple_id(SpaceTuple::Set).and_then(Id::name) == Some("isolate")
        });
        Self(self.0.update_band_state(|state| {
            state.ast_build_options = options;
            state.anchored = anchored;
        }))
    }
}

pub enum ScheduleNodeOwned<'id, S = Dyn> {
    Band(BandNode<'id, S>),
    Context(ContextNode<'id, S>),
    Domain(DomainNode<'id, S>),
    Expansion(ExpansionNode<'id, S>),
    Extension(ExtensionNode<'id, S>),
    Filter(FilterNode<'id, S>),
    Leaf(LeafNode<'id, S>),
    Guard(GuardNode<'id, S>),
    Mark(MarkNode<'id, S>),
    Sequence(SequenceNode<'id, S>),
    Set(SetNode<'id, S>),
}

/// Logical state of a [`ScheduleConstraints`] handle.
///
/// Pass to [`ScheduleConstraints::new`]. Prefer [`ScheduleConstraintsData::on_domain`] plus
/// struct-update syntax for sparse construction.
#[derive(Debug)]
pub struct ScheduleConstraintsData<'id, S = Dyn> {
    pub domain: UnionSet<'id, S>,
    pub context: Set<'id, Dyn>,
    pub validity: UnionMap<'id, S, S>,
    pub proximity: UnionMap<'id, S, S>,
    pub coincidence: UnionMap<'id, S, S>,
    pub condition: UnionMap<'id, S, S>,
    pub conditional_validity: UnionMap<'id, S, S>,
}

impl<'id, S> Clone for ScheduleConstraintsData<'id, S> {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            context: self.context.clone(),
            validity: self.validity.clone(),
            proximity: self.proximity.clone(),
            coincidence: self.coincidence.clone(),
            condition: self.condition.clone(),
            conditional_validity: self.conditional_validity.clone(),
        }
    }
}

impl<'id, S: TupleSpec> ScheduleConstraintsData<'id, S> {
    /// Default bag for a required domain: universe parameter context and empty relations.
    ///
    /// # Panics
    ///
    /// Panics if the domain's parameter metadata cannot form a parameter context.
    #[must_use]
    pub fn on_domain(domain: UnionSet<'id, S>) -> Self {
        let parameters = domain.parameter_space().clone();
        let context = Set::universe(
            SetSpace::<Dyn>::try_from_space(parameter_context_space(&parameters))
                .expect("dynamic context space"),
        );
        Self {
            domain,
            context,
            validity: UnionMap::empty(parameters.clone()),
            proximity: UnionMap::empty(parameters.clone()),
            coincidence: UnionMap::empty(parameters.clone()),
            condition: UnionMap::empty(parameters.clone()),
            conditional_validity: UnionMap::empty(parameters),
        }
    }
}

/// Persistent, always-valid input state for future schedule synthesis.
pub struct ScheduleConstraints<'id, S = Dyn>(Rc<ScheduleConstraintsData<'id, S>>);

impl<'id, S> Clone for ScheduleConstraints<'id, S> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id, S: TupleSpec> ScheduleConstraints<'id, S> {
    /// Builds schedule constraints from their full logical state.
    ///
    /// # Panics
    ///
    /// Panics if `context` or any relation is incompatible with `domain`'s parameter space.
    #[must_use]
    #[track_caller]
    pub fn new(data: ScheduleConstraintsData<'id, S>) -> Self {
        let parameters = data.domain.parameter_space();
        validate_constraint_context(parameters, &data.context);
        validate_constraint_relation(parameters, &data.validity);
        validate_constraint_relation(parameters, &data.proximity);
        validate_constraint_relation(parameters, &data.coincidence);
        validate_constraint_relation(parameters, &data.condition);
        validate_constraint_relation(parameters, &data.conditional_validity);
        Self(crate::cow::new(data))
    }

    /// Minimal constructor: required domain, universe parameter context, empty relations.
    ///
    /// # Panics
    ///
    /// Panics if the domain's parameter metadata cannot form a parameter context.
    #[must_use]
    pub fn on_domain(domain: UnionSet<'id, S>) -> Self {
        Self::new(ScheduleConstraintsData::on_domain(domain))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.domain.ctx()
    }

    #[must_use]
    pub fn domain(&self) -> &UnionSet<'id, S> {
        &self.0.domain
    }

    #[must_use]
    pub fn context(&self) -> &Set<'id, Dyn> {
        &self.0.context
    }

    #[must_use]
    pub fn validity(&self) -> &UnionMap<'id, S, S> {
        &self.0.validity
    }

    #[must_use]
    pub fn proximity(&self) -> &UnionMap<'id, S, S> {
        &self.0.proximity
    }

    #[must_use]
    pub fn coincidence(&self) -> &UnionMap<'id, S, S> {
        &self.0.coincidence
    }

    #[must_use]
    pub fn condition(&self) -> &UnionMap<'id, S, S> {
        &self.0.condition
    }

    #[must_use]
    pub fn conditional_validity(&self) -> &UnionMap<'id, S, S> {
        &self.0.conditional_validity
    }

    #[must_use]
    #[track_caller]
    pub fn set_context(mut self, context: Set<'id, Dyn>) -> Self {
        validate_constraint_context(self.0.domain.parameter_space(), &context);
        crate::cow::make_mut(&mut self.0).context = context;
        self
    }

    #[must_use]
    pub fn set_validity(mut self, validity: UnionMap<'id, S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &validity);
        crate::cow::make_mut(&mut self.0).validity = validity;
        self
    }

    #[must_use]
    pub fn set_proximity(mut self, proximity: UnionMap<'id, S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &proximity);
        crate::cow::make_mut(&mut self.0).proximity = proximity;
        self
    }

    #[must_use]
    pub fn set_coincidence(mut self, coincidence: UnionMap<'id, S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &coincidence);
        crate::cow::make_mut(&mut self.0).coincidence = coincidence;
        self
    }

    #[must_use]
    pub fn set_condition(mut self, condition: UnionMap<'id, S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &condition);
        crate::cow::make_mut(&mut self.0).condition = condition;
        self
    }

    #[must_use]
    pub fn set_conditional_validity(mut self, conditional_validity: UnionMap<'id, S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &conditional_validity);
        crate::cow::make_mut(&mut self.0).conditional_validity = conditional_validity;
        self
    }
}

impl<S> fmt::Debug for ScheduleConstraints<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScheduleConstraints")
            .field("domain", &self.0.domain)
            .field("context", &self.0.context)
            .finish_non_exhaustive()
    }
}

fn parameter_context_space<'id>(parameters: &Space<'id>) -> Space<'id> {
    let mut context = parameters.ctx().set_space(parameters.n_param(), 0);
    for position in 0..parameters.n_param() {
        if let Some(id) = parameters.dim_id(SpaceDim::Param, position) {
            context = context.set_dim_id(SpaceDim::Param, position, id);
        }
    }
    context
}

fn validate_constraint_context<'id, S: TupleSpec>(parameters: &Space<'id>, context: &Set<'id, S>) {
    assert!(
        parameters_match(parameters, context.space()),
        "schedule context has a different parameter space"
    );
    assert_eq!(
        context.space().tuple_dim(SpaceTuple::Set),
        Some(0),
        "schedule context must have zero set dimensions"
    );
}

fn validate_constraint_relation<'id, S: TupleSpec>(
    parameters: &Space<'id>,
    relation: &UnionMap<'id, S, S>,
) {
    assert_eq!(
        parameters,
        relation.parameter_space(),
        "schedule relation has a different parameter space"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::UnionPwAff;
    use crate::cow::{outer_allocations, reset_outer_allocations};

    fn reset_cursor_costs() {
        CURRENT_SUBTREE_READS.with(|reads| reads.set(0));
        CURSOR_PATH_STEPS.with(|steps| steps.set(0));
    }

    fn cursor_costs() -> (usize, usize) {
        (
            CURRENT_SUBTREE_READS.with(Cell::get),
            CURSOR_PATH_STEPS.with(Cell::get),
        )
    }

    fn parameters<'id>(ctx: &Context<'id>) -> Space<'id> {
        ctx.params_space(0)
    }

    fn schedule<'id>(ctx: &Context<'id>) -> Schedule<'id, Dyn> {
        Schedule::from_domain(UnionSet::empty(parameters(ctx)))
    }

    fn zero_set<'id>(ctx: &Context<'id>) -> Set<'id, Dyn> {
        Set::universe(
            SetSpace::try_from_space(ctx.set_space(0, 0)).expect("zero-dimensional set space"),
        )
    }

    fn partial_schedule<'id>(ctx: &Context<'id>) -> MultiUnionPwAff<'id, Dyn> {
        let params = parameters(ctx);
        let range = SetSpace::try_from_space(ctx.set_space(0, 1)).expect("band range space");
        MultiUnionPwAff::new(range, vec![UnionPwAff::empty(params)], None)
    }

    fn leaf<'id>(schedule: &Schedule<'id, Dyn>) -> ScheduleNode<'id, Dyn> {
        schedule.root().child(0)
    }

    fn schedule_kind_matrix<'id>(
        ctx: &Context<'id>,
        base: &Schedule<'id, Dyn>,
        params: &Space<'id>,
    ) -> Vec<ScheduleNode<'id, Dyn>> {
        vec![
            leaf(base)
                .insert_partial_schedule(partial_schedule(ctx))
                .into_node(),
            leaf(base).insert_context(zero_set(ctx)).into_node(),
            base.root(),
            leaf(base)
                .insert_expansion_fixture(
                    UnionPwMultiAff::empty(params.clone()),
                    UnionMap::empty(params.clone()),
                )
                .into_node(),
            leaf(base)
                .insert_extension_fixture(UnionMap::empty(params.clone()))
                .into_node(),
            leaf(base)
                .insert_filter(UnionSet::empty(params.clone()))
                .into_node(),
            leaf(base),
            leaf(base).insert_guard(zero_set(ctx)).into_node(),
            leaf(base).insert_mark(ctx.id("matrix_mark")).into_node(),
            leaf(base)
                .insert_sequence([
                    UnionSet::empty(params.clone()),
                    UnionSet::empty(params.clone()),
                ])
                .into_node(),
            leaf(base)
                .insert_set([
                    UnionSet::empty(params.clone()),
                    UnionSet::empty(params.clone()),
                ])
                .into_node(),
        ]
    }

    #[test]
    fn all_schedule_node_variants_retain_their_payloads() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let params = parameters(&ctx);

            assert!(matches!(base.root().view(), ScheduleNodeView::Domain(_)));
            assert!(matches!(leaf(&base).view(), ScheduleNodeView::Leaf(_)));

            let band = leaf(&base)
                .insert_partial_schedule(partial_schedule(&ctx))
                .into_node();
            match band.view() {
                ScheduleNodeView::Band(band) => {
                    assert_eq!(band.partial_schedule().len(), 1);
                    assert_eq!(band.n_members(), 1);
                    assert!(!band.member_coincident(0));
                    assert!(!band.is_permutable());
                    assert!(!band.as_node().is_subtree_anchored());
                    assert_eq!(band.member_ast_loop_type(0), AstLoopType::Default);
                    assert_eq!(band.member_isolate_ast_loop_type(0), AstLoopType::Default);
                    assert!(band.ast_build_options().is_empty());
                }
                _ => panic!("expected band"),
            }

            let context = leaf(&base).insert_context(zero_set(&ctx)).into_node();
            assert!(matches!(context.view(), ScheduleNodeView::Context(_)));
            assert!(context.is_subtree_anchored());

            let contraction = UnionPwMultiAff::empty(params.clone());
            let expansion = UnionMap::empty(params.clone());
            let expansion_node = leaf(&base)
                .insert_expansion_fixture(contraction, expansion)
                .into_node();
            match expansion_node.view() {
                ScheduleNodeView::Expansion(node) => {
                    assert!(node.contraction().is_empty());
                    assert!(node.expansion().is_empty());
                }
                _ => panic!("expected expansion"),
            }

            let extension = UnionMap::empty(params.clone());
            let extension_node = leaf(&base).insert_extension_fixture(extension).into_node();
            assert!(matches!(
                extension_node.view(),
                ScheduleNodeView::Extension(_)
            ));
            assert!(extension_node.is_subtree_anchored());

            let filter = leaf(&base)
                .insert_filter(UnionSet::empty(params.clone()))
                .into_node();
            assert!(matches!(filter.view(), ScheduleNodeView::Filter(_)));

            let guard = leaf(&base).insert_guard(zero_set(&ctx)).into_node();
            assert!(matches!(guard.view(), ScheduleNodeView::Guard(_)));
            assert!(guard.is_subtree_anchored());

            let mark_id = ctx.id("mark");
            let mark = leaf(&base).insert_mark(mark_id.clone()).into_node();
            match mark.view() {
                ScheduleNodeView::Mark(node) => assert_eq!(node.mark(), &mark_id),
                _ => panic!("expected mark"),
            }

            let sequence = leaf(&base)
                .insert_sequence([
                    UnionSet::empty(params.clone()),
                    UnionSet::empty(params.clone()),
                ])
                .into_node();
            assert_eq!(sequence.child_count(), 2);
            assert!(matches!(sequence.view(), ScheduleNodeView::Sequence(_)));
            assert!(matches!(
                sequence.child(0).view(),
                ScheduleNodeView::Filter(_)
            ));

            let set = leaf(&base)
                .insert_set([UnionSet::empty(params.clone()), UnionSet::empty(params)])
                .into_node();
            assert_eq!(set.child_count(), 2);
            assert!(matches!(set.view(), ScheduleNodeView::Set(_)));
        });
    }

    #[test]
    fn schedule_kind_matrix_covers_views_owned_downcasts_failures_and_cow() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let params = parameters(&ctx);
            let nodes = schedule_kind_matrix(&ctx, &base, &params);
            assert_eq!(nodes.len(), 11);

            for node in &nodes {
                let borrowed_kind = match node.view() {
                    ScheduleNodeView::Band(value) => value.as_node().kind(),
                    ScheduleNodeView::Context(value) => value.as_node().kind(),
                    ScheduleNodeView::Domain(value) => value.as_node().kind(),
                    ScheduleNodeView::Expansion(value) => value.as_node().kind(),
                    ScheduleNodeView::Extension(value) => value.as_node().kind(),
                    ScheduleNodeView::Filter(value) => value.as_node().kind(),
                    ScheduleNodeView::Leaf(value) => value.as_node().kind(),
                    ScheduleNodeView::Guard(value) => value.as_node().kind(),
                    ScheduleNodeView::Mark(value) => value.as_node().kind(),
                    ScheduleNodeView::Sequence(value) => value.as_node().kind(),
                    ScheduleNodeView::Set(value) => value.as_node().kind(),
                };
                assert_eq!(borrowed_kind, node.kind());

                let owned_kind = match node.clone().into_owned() {
                    ScheduleNodeOwned::Band(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Context(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Domain(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Expansion(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Extension(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Filter(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Leaf(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Guard(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Mark(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Sequence(value) => value.as_node().kind(),
                    ScheduleNodeOwned::Set(value) => value.as_node().kind(),
                };
                assert_eq!(owned_kind, node.kind());

                match node.kind() {
                    ScheduleNodeKind::Band => assert!(node.clone().try_into_band().is_ok()),
                    ScheduleNodeKind::Context => assert!(node.clone().try_into_context().is_ok()),
                    ScheduleNodeKind::Domain => assert!(node.clone().try_into_domain().is_ok()),
                    ScheduleNodeKind::Expansion => {
                        assert!(node.clone().try_into_expansion().is_ok());
                    }
                    ScheduleNodeKind::Extension => {
                        assert!(node.clone().try_into_extension().is_ok());
                    }
                    ScheduleNodeKind::Filter => assert!(node.clone().try_into_filter().is_ok()),
                    ScheduleNodeKind::Leaf => assert!(node.clone().try_into_leaf().is_ok()),
                    ScheduleNodeKind::Guard => assert!(node.clone().try_into_guard().is_ok()),
                    ScheduleNodeKind::Mark => assert!(node.clone().try_into_mark().is_ok()),
                    ScheduleNodeKind::Sequence => assert!(node.clone().try_into_sequence().is_ok()),
                    ScheduleNodeKind::Set => assert!(node.clone().try_into_set().is_ok()),
                }

                let failure = if node.kind() == ScheduleNodeKind::Band {
                    match node.clone().try_into_leaf() {
                        Ok(_) => panic!("band unexpectedly downcast as leaf"),
                        Err(failure) => failure,
                    }
                } else {
                    match node.clone().try_into_band() {
                        Ok(_) => panic!("non-band unexpectedly downcast as band"),
                        Err(failure) => failure,
                    }
                };
                assert_eq!(*failure.actual(), node.kind());
                assert!(failure.into_value().same_position(node));

                let original = node.clone();
                let changed = node
                    .clone()
                    .insert_mark(ctx.id(format!("cow_{:?}", node.kind())))
                    .into_node();
                assert_eq!(original.kind(), node.kind());
                assert_eq!(changed.kind(), ScheduleNodeKind::Mark);
                assert_eq!(changed.child(0).kind(), node.kind());
            }

            let band = leaf(&base).insert_partial_schedule(partial_schedule(&ctx));
            for loop_type in [
                AstLoopType::Default,
                AstLoopType::Atomic,
                AstLoopType::Unroll,
                AstLoopType::Separate,
            ] {
                let changed = band
                    .clone()
                    .set_member_ast_loop_type(0, loop_type)
                    .set_member_isolate_ast_loop_type(0, loop_type);
                let ScheduleNodeView::Band(view) = changed.as_node().view() else {
                    unreachable!();
                };
                assert_eq!(view.member_ast_loop_type(0), loop_type);
                assert_eq!(view.member_isolate_ast_loop_type(0), loop_type);
            }
        });
    }

    #[test]
    fn band_semantic_state_setters_are_persistent_and_bounds_checked() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let original = leaf(&base).insert_partial_schedule(partial_schedule(&ctx));
            let zero_range =
                SetSpace::try_from_space(ctx.set_space(0, 0)).expect("zero-member band range");
            let zero_partial = MultiUnionPwAff::new(
                zero_range,
                Vec::new(),
                Some(UnionSet::empty(parameters(&ctx))),
            );
            let zero_band = leaf(&base).insert_partial_schedule(zero_partial);
            let ScheduleNodeView::Band(zero_state) = zero_band.as_node().view() else {
                panic!("expected zero-member band");
            };
            assert_eq!(zero_state.n_members(), 0);
            let changed = original
                .clone()
                .set_member_coincident(0, true)
                .set_member_ast_loop_type(0, AstLoopType::Unroll)
                .set_member_isolate_ast_loop_type(0, AstLoopType::Atomic)
                .set_permutable(true);

            let ScheduleNodeView::Band(original_state) = original.as_node().view() else {
                panic!("expected original band");
            };
            assert!(!original_state.member_coincident(0));
            assert!(!original_state.is_permutable());
            assert_eq!(original_state.member_ast_loop_type(0), AstLoopType::Default);
            assert_eq!(
                original_state.member_isolate_ast_loop_type(0),
                AstLoopType::Default
            );

            let ScheduleNodeView::Band(changed_state) = changed.as_node().view() else {
                panic!("expected changed band");
            };
            assert!(changed_state.member_coincident(0));
            assert!(changed_state.is_permutable());
            assert_eq!(changed_state.member_ast_loop_type(0), AstLoopType::Unroll);
            assert_eq!(
                changed_state.member_isolate_ast_loop_type(0),
                AstLoopType::Atomic
            );

            let isolate = Set::universe(
                SetSpace::<Dyn>::try_from_space(
                    ctx.map_space(0, 0, 1)
                        .wrap()
                        .set_tuple_name(SpaceTuple::Set, "isolate"),
                )
                .expect("wrapped isolate option space"),
            );
            let options = UnionSet::empty(parameters(&ctx)).add_set(isolate);
            let anchored = changed.clone().set_ast_build_options(options);
            assert!(anchored.as_node().is_subtree_anchored());
            let ScheduleNodeView::Band(anchored_state) = anchored.as_node().view() else {
                panic!("expected anchored band");
            };
            assert_eq!(anchored_state.ast_build_options().len(), 1);
            assert!(!changed.as_node().is_subtree_anchored());

            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = changed.clone().set_member_coincident(1, true);
                }))
                .is_err()
            );
            let ScheduleNodeView::Band(still_changed) = changed.as_node().view() else {
                panic!("expected preserved band");
            };
            assert!(still_changed.member_coincident(0));
        });
    }

    #[test]
    fn persistent_surgery_preserves_shared_subtrees_and_exact_positions() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let marked = leaf(&base).insert_mark(ctx.id("shared")).into_node();
            let old_marked = marked.clone();
            let cloned_cursor = marked.clone();
            assert!(Rc::ptr_eq(&marked.0, &cloned_cursor.0));

            let params = parameters(&ctx);
            let sequence = marked
                .insert_sequence([UnionSet::empty(params.clone()), UnionSet::empty(params)])
                .into_node();
            let first_filter = sequence.child_at(0);
            let second_filter = sequence.child_at(1);
            assert!(!first_filter.has_previous_sibling());
            assert!(
                first_filter
                    .clone()
                    .next_sibling()
                    .same_position(&second_filter)
            );
            assert!(
                second_filter
                    .clone()
                    .previous_sibling()
                    .same_position(&first_filter)
            );
            assert!(!second_filter.has_next_sibling());
            assert!(first_filter.clone().parent().same_position(&sequence));
            let left = first_filter.child_at(0);
            let right = second_filter.child_at(0);
            assert_eq!(left.kind(), ScheduleNodeKind::Mark);
            assert_eq!(right.kind(), ScheduleNodeKind::Mark);
            assert!(!left.same_position(&right));

            let CursorSubtree::Explicit(left_tree) = &left.0.current else {
                panic!("expected explicit shared mark")
            };
            let CursorSubtree::Explicit(right_tree) = &right.0.current else {
                panic!("expected explicit shared mark")
            };
            assert!(Rc::ptr_eq(left_tree, right_tree));

            assert_eq!(old_marked.kind(), ScheduleNodeKind::Mark);
            assert_eq!(old_marked.child_at(0).kind(), ScheduleNodeKind::Leaf);
            assert_eq!(sequence.kind(), ScheduleNodeKind::Sequence);
            assert!(!old_marked.same_position(&sequence));
        });
    }

    #[test]
    fn invalid_structure_and_failed_downcast_preserve_invariants() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let anchored = leaf(&base).insert_context(zero_set(&ctx)).into_node();
            assert!(anchored.is_subtree_anchored());
            assert!(anchored.schedule().root().is_subtree_anchored());
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = leaf(&base).insert_sequence([]);
                }))
                .is_err()
            );

            let mismatched_parameters = ctx.params_space(1);
            let mismatched_range =
                SetSpace::try_from_space(ctx.set_space(1, 1)).expect("band range");
            let mismatched_partial = MultiUnionPwAff::new(
                mismatched_range,
                vec![UnionPwAff::empty(mismatched_parameters)],
                None,
            );
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = leaf(&base).insert_partial_schedule(mismatched_partial);
                }))
                .is_err()
            );

            let original = leaf(&base);
            let Err(failure) = original.clone().try_into_band() else {
                panic!("leaf unexpectedly refined as band")
            };
            assert_eq!(*failure.expected(), ScheduleNodeKind::Band);
            assert_eq!(*failure.actual(), ScheduleNodeKind::Leaf);
            assert!(failure.into_value().same_position(&original));
        });
    }

    #[test]
    fn schedule_constraints_defaults_and_cow_setters_remain_valid() {
        Context::with(|ctx| {
            let domain = UnionSet::<Dyn>::empty(parameters(&ctx));
            let defaults = ScheduleConstraints::on_domain(domain);
            assert!(
                defaults
                    .context()
                    .basic_sets()
                    .next()
                    .expect("default universe context")
                    .is_universe()
            );
            assert!(defaults.validity().is_empty());
            assert!(defaults.proximity().is_empty());
            assert!(defaults.coincidence().is_empty());
            assert!(defaults.condition().is_empty());
            assert!(defaults.conditional_validity().is_empty());

            let via_new = ScheduleConstraints::new(ScheduleConstraintsData {
                context: defaults.context().clone(),
                ..ScheduleConstraintsData::on_domain(UnionSet::<Dyn>::empty(parameters(&ctx)))
            });
            assert!(via_new.validity().is_empty());
            assert!(
                via_new
                    .context()
                    .basic_sets()
                    .next()
                    .expect("universe context")
                    .is_universe()
            );

            let original = defaults.clone();
            let relation = UnionMap::<Dyn, Dyn>::empty(parameters(&ctx));
            let changed = defaults.set_validity(relation);
            assert!(original.validity().is_empty());
            assert!(changed.validity().is_empty());
            assert!(!Rc::ptr_eq(&original.0, &changed.0));

            let preserved = changed.clone();
            let mismatched = UnionMap::<Dyn, Dyn>::empty(ctx.params_space(1));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = changed.set_proximity(mismatched);
                }))
                .is_err()
            );
            assert!(preserved.proximity().is_empty());

            let non_parameter_context =
                Set::universe(SetSpace::try_from_space(ctx.set_space(0, 1)).expect("set space"));
            let still_preserved = preserved.clone();
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = preserved.set_context(non_parameter_context);
                }))
                .is_err()
            );
            assert!(
                still_preserved
                    .context()
                    .basic_sets()
                    .next()
                    .expect("preserved universe context")
                    .is_universe()
            );
        });
    }

    #[test]
    fn deep_cursor_queries_read_the_retained_subtree_in_constant_work() {
        const DEPTH: usize = 128;

        Context::with(|ctx| {
            let base = schedule(&ctx);
            let mut cursor = leaf(&base);
            for index in 0..DEPTH {
                cursor = cursor
                    .insert_mark(ctx.id(format!("depth-{index}")))
                    .into_node();
            }
            for _ in 0..DEPTH {
                cursor = cursor.child(0);
            }
            assert_eq!(cursor.depth(), DEPTH + 1);

            reset_outer_allocations();
            reset_cursor_costs();
            assert_eq!(cursor.kind(), ScheduleNodeKind::Leaf);
            assert_eq!(cursor.child_count(), 0);
            assert!(!cursor.is_subtree_anchored());
            assert!(matches!(cursor.view(), ScheduleNodeView::Leaf(_)));
            assert_eq!(cursor_costs(), (4, 0));
            assert_eq!(outer_allocations(), 0);

            reset_outer_allocations();
            let cloned = cursor.clone();
            assert!(Rc::ptr_eq(&cursor.0, &cloned.0));
            assert_eq!(outer_allocations(), 0);

            reset_cursor_costs();
            let changed = cloned.insert_mark(ctx.id("deep-replacement")).into_node();
            assert_eq!(cursor_costs().1, 2 * cursor.depth());
            assert_eq!(cursor.kind(), ScheduleNodeKind::Leaf);
            assert_eq!(changed.kind(), ScheduleNodeKind::Mark);
            assert_eq!(changed.depth(), cursor.depth());
        });
    }

    #[test]
    fn consuming_navigation_reuses_unique_cursor_and_zipper_storage() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let params = parameters(&ctx);
            let unique = leaf(&base)
                .insert_mark(ctx.id("unique-child"))
                .into_node()
                .insert_sequence([
                    UnionSet::empty(params.clone()),
                    UnionSet::empty(params.clone()),
                ])
                .into_node();

            reset_outer_allocations();
            let child = unique.child(0);
            assert_eq!(
                outer_allocations(),
                1,
                "only the new zipper frame allocates"
            );

            reset_outer_allocations();
            let parent = child.parent();
            assert_eq!(parent.kind(), ScheduleNodeKind::Sequence);
            assert_eq!(outer_allocations(), 0);

            let shared = leaf(&base)
                .insert_mark(ctx.id("shared-child"))
                .into_node()
                .insert_sequence([UnionSet::empty(params.clone()), UnionSet::empty(params)])
                .into_node();
            let preserved = shared.clone();
            reset_outer_allocations();
            let first = shared.child(0);
            assert_eq!(
                outer_allocations(),
                2,
                "shared descent forks the cursor and appends one zipper frame"
            );
            assert_eq!(preserved.kind(), ScheduleNodeKind::Sequence);

            reset_outer_allocations();
            let second = first.next_sibling();
            assert_eq!(second.child_position(), 1);
            assert_eq!(outer_allocations(), 0);

            let first = preserved.child_at(0);
            let retained_first = first.clone();
            reset_outer_allocations();
            let second = first.next_sibling();
            assert_eq!(
                outer_allocations(),
                2,
                "shared sibling movement forks only cursor and current zipper frame"
            );
            assert_eq!(retained_first.child_position(), 0);
            assert_eq!(second.child_position(), 1);
        });
    }

    #[test]
    fn cursor_and_tree_ownership_have_no_parent_cycle() {
        Context::with(|ctx| {
            let schedule = schedule(&ctx);
            let node = schedule.root().child(0);
            let CursorSubtree::ImplicitLeaf = node.0.current else {
                panic!("expected implicit leaf")
            };
            let root = node
                .0
                .path
                .as_ref()
                .map(|frame| Rc::downgrade(&frame.parent_tree))
                .expect("leaf parent");
            drop(node);
            drop(schedule);
            assert!(root.upgrade().is_none());
        });
    }
}
