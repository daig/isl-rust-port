use crate::aff::parameters_match;
use crate::{
    Context, Dyn, Id, KindDowncastError, MultiUnionPwAff, Set, SetSpace, Space, SpaceDim,
    SpaceTuple, TupleSpec, UnionMap, UnionPwMultiAff, UnionSet,
};
use core::fmt;
use std::rc::Rc;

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
struct BandState {
    partial_schedule: MultiUnionPwAff<Dyn>,
    coincident: Vec<bool>,
    permutable: bool,
    anchored: bool,
    ast_build_options: UnionSet<Dyn>,
    loop_types: Vec<AstLoopType>,
    isolate_loop_types: Vec<AstLoopType>,
}

impl BandState {
    #[track_caller]
    fn new(
        partial_schedule: MultiUnionPwAff<Dyn>,
        coincident: Vec<bool>,
        permutable: bool,
        anchored: bool,
        ast_build_options: UnionSet<Dyn>,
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
        partial_schedule.ctx().assert_same(ast_build_options.ctx());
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
enum ScheduleTreeKind {
    Band {
        state: BandState,
        child: Option<Rc<ScheduleTree>>,
    },
    Context {
        context: Set<Dyn>,
        child: Option<Rc<ScheduleTree>>,
    },
    Domain {
        domain: UnionSet<Dyn>,
        child: Option<Rc<ScheduleTree>>,
    },
    Expansion {
        contraction: UnionPwMultiAff,
        expansion: UnionMap<Dyn, Dyn>,
        child: Option<Rc<ScheduleTree>>,
    },
    Extension {
        extension: UnionMap<Dyn, Dyn>,
        child: Option<Rc<ScheduleTree>>,
    },
    Filter {
        filter: UnionSet<Dyn>,
        child: Option<Rc<ScheduleTree>>,
    },
    Leaf,
    Guard {
        guard: Set<Dyn>,
        child: Option<Rc<ScheduleTree>>,
    },
    Mark {
        mark: Id,
        child: Option<Rc<ScheduleTree>>,
    },
    Sequence(Vec<Rc<ScheduleTree>>),
    Set(Vec<Rc<ScheduleTree>>),
}

impl ScheduleTreeKind {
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

    fn unary_child(&self) -> Option<&Option<Rc<ScheduleTree>>> {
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
struct ScheduleTree {
    kind: ScheduleTreeKind,
    anchored: bool,
}

impl ScheduleTree {
    #[track_caller]
    fn new(kind: ScheduleTreeKind) -> Rc<Self> {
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

fn children_of(kind: &ScheduleTreeKind) -> impl Iterator<Item = &Rc<ScheduleTree>> {
    let unary = kind.unary_child().and_then(Option::as_ref);
    let multiple = match kind {
        ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => {
            Some(children.as_slice())
        }
        _ => None,
    };
    unary.into_iter().chain(multiple.into_iter().flatten())
}

struct ScheduleCore<S> {
    domain: UnionSet<S>,
    root: Rc<ScheduleTree>,
}

impl<S> Clone for ScheduleCore<S> {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            root: Rc::clone(&self.root),
        }
    }
}

/// A persistent schedule tree over a statically described statement domain.
pub struct Schedule<S = Dyn>(Rc<ScheduleCore<S>>);

impl<S> Clone for Schedule<S> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<S: TupleSpec> Schedule<S> {
    #[must_use]
    pub fn from_domain(domain: UnionSet<S>) -> Self {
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
    pub fn ctx(&self) -> &Context {
        self.0.domain.ctx()
    }

    #[must_use]
    pub fn domain(&self) -> &UnionSet<S> {
        &self.0.domain
    }

    #[must_use]
    pub fn root(&self) -> ScheduleNode<S> {
        ScheduleNode {
            schedule: self.clone(),
            path: crate::cow::new(CursorPath::Root),
        }
    }

    fn with_root(&self, root: Rc<ScheduleTree>) -> Self {
        Self(crate::cow::new(ScheduleCore {
            domain: self.0.domain.clone(),
            root,
        }))
    }
}

impl<S> fmt::Debug for Schedule<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Schedule")
            .field("domain", &self.0.domain)
            .field("root_kind", &self.0.root.kind.kind())
            .finish()
    }
}

#[derive(Debug)]
enum CursorPath {
    Root,
    Child {
        parent: Rc<CursorPath>,
        index: usize,
        depth: usize,
    },
}

impl CursorPath {
    fn depth(&self) -> usize {
        match self {
            Self::Root => 0,
            Self::Child { depth, .. } => *depth,
        }
    }

    fn parent(&self) -> Option<Rc<Self>> {
        match self {
            Self::Root => None,
            Self::Child { parent, .. } => Some(Rc::clone(parent)),
        }
    }

    fn index(&self) -> Option<usize> {
        match self {
            Self::Root => None,
            Self::Child { index, .. } => Some(*index),
        }
    }

    fn indices(&self) -> Vec<usize> {
        let mut result = Vec::with_capacity(self.depth());
        let mut current = self;
        while let Self::Child { parent, index, .. } = current {
            result.push(*index);
            current = parent;
        }
        result.reverse();
        result
    }
}

/// An O(1)-clone cursor whose persistent path distinguishes equal/reused subtrees.
pub struct ScheduleNode<S = Dyn> {
    schedule: Schedule<S>,
    path: Rc<CursorPath>,
}

impl<S> Clone for ScheduleNode<S> {
    fn clone(&self) -> Self {
        Self {
            schedule: self.schedule.clone(),
            path: Rc::clone(&self.path),
        }
    }
}

impl<S: TupleSpec> ScheduleNode<S> {
    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.schedule.ctx()
    }

    #[must_use]
    pub fn schedule(&self) -> &Schedule<S> {
        &self.schedule
    }

    #[must_use]
    pub fn kind(&self) -> ScheduleNodeKind {
        self.resolved().kind()
    }

    #[must_use]
    pub fn depth(&self) -> usize {
        self.path.depth()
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
    pub fn parent(&self) -> Option<Self> {
        Some(Self {
            schedule: self.schedule.clone(),
            path: self.path.parent()?,
        })
    }

    #[must_use]
    pub fn sibling_position(&self) -> Option<usize> {
        self.path.index()
    }

    #[must_use]
    pub fn sibling_count(&self) -> usize {
        self.parent().map_or(1, |parent| parent.child_count())
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `index` is outside this node's children.
    pub fn child(&self, index: usize) -> Self {
        assert!(index < self.child_count(), "schedule child out of bounds");
        Self {
            schedule: self.schedule.clone(),
            path: crate::cow::new(CursorPath::Child {
                parent: Rc::clone(&self.path),
                index,
                depth: self.depth() + 1,
            }),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the stored schedule path is internally inconsistent.
    pub fn previous_sibling(&self) -> Option<Self> {
        let position = self.sibling_position()?;
        (position > 0).then(|| self.parent().expect("non-root").child(position - 1))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the stored schedule path is internally inconsistent.
    pub fn next_sibling(&self) -> Option<Self> {
        let position = self.sibling_position()?;
        (position + 1 < self.sibling_count())
            .then(|| self.parent().expect("non-root").child(position + 1))
    }

    #[must_use]
    #[track_caller]
    pub fn replace_with(self, replacement: &Self) -> Self {
        self.ctx().assert_same(replacement.ctx());
        let replacement_tree =
            subtree_at(&replacement.schedule.0.root, &replacement.path.indices());
        let indices = self.path.indices();
        let root = replace_at(&self.schedule.0.root, &indices, replacement_tree);
        Self {
            schedule: self.schedule.with_root(root),
            path: self.path,
        }
    }

    #[must_use]
    pub fn same_position<T: TupleSpec>(&self, other: &ScheduleNode<T>) -> bool {
        Rc::as_ptr(&self.schedule.0).cast::<()>() == Rc::as_ptr(&other.schedule.0).cast::<()>()
            && self.path.indices() == other.path.indices()
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if contexts or parameter spaces differ.
    pub fn insert_partial_schedule(self, partial_schedule: MultiUnionPwAff<Dyn>) -> BandNode<S> {
        self.ctx().assert_same(partial_schedule.ctx());
        assert!(
            parameters_match(
                self.schedule.domain().parameter_space(),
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
    pub fn insert_context(self, context: Set<Dyn>) -> ContextNode<S> {
        self.validate_parameter_payload(context.space(), "context");
        ContextNode(self.insert_unary(|child| ScheduleTreeKind::Context { context, child }))
    }

    #[track_caller]
    pub fn insert_filter(self, filter: UnionSet<Dyn>) -> FilterNode<S> {
        self.validate_parameter_payload(filter.parameter_space(), "filter");
        FilterNode(self.insert_unary(|child| ScheduleTreeKind::Filter { filter, child }))
    }

    #[track_caller]
    pub fn insert_guard(self, guard: Set<Dyn>) -> GuardNode<S> {
        self.validate_parameter_payload(guard.space(), "guard");
        GuardNode(self.insert_unary(|child| ScheduleTreeKind::Guard { guard, child }))
    }

    #[track_caller]
    pub fn insert_mark(self, mark: Id) -> MarkNode<S> {
        self.ctx().assert_same(mark.ctx());
        MarkNode(self.insert_unary(|child| ScheduleTreeKind::Mark { mark, child }))
    }

    #[track_caller]
    pub fn insert_sequence(
        self,
        filters: impl IntoIterator<Item = UnionSet<Dyn>>,
    ) -> SequenceNode<S> {
        SequenceNode(self.insert_filter_children(filters, true))
    }

    #[track_caller]
    pub fn insert_set(self, filters: impl IntoIterator<Item = UnionSet<Dyn>>) -> SetNode<S> {
        SetNode(self.insert_filter_children(filters, false))
    }

    fn validate_parameter_payload(&self, payload_space: &Space, name: &str) {
        self.ctx().assert_same(payload_space.ctx());
        assert!(
            parameters_match(self.schedule.domain().parameter_space(), payload_space),
            "schedule {name} has a different parameter space"
        );
    }

    fn insert_unary(
        self,
        make_kind: impl FnOnce(Option<Rc<ScheduleTree>>) -> ScheduleTreeKind,
    ) -> Self {
        let child = self.current_subtree();
        self.replace_current(ScheduleTree::new(make_kind(child)))
    }

    fn insert_filter_children(
        self,
        filters: impl IntoIterator<Item = UnionSet<Dyn>>,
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

    fn current_subtree(&self) -> Option<Rc<ScheduleTree>> {
        subtree_at(&self.schedule.0.root, &self.path.indices())
    }

    fn replace_current(self, replacement: Rc<ScheduleTree>) -> Self {
        let indices = self.path.indices();
        let root = replace_at(&self.schedule.0.root, &indices, Some(replacement));
        Self {
            schedule: self.schedule.with_root(root),
            path: self.path,
        }
    }

    fn update_band_state(self, update: impl FnOnce(&mut BandState)) -> Self {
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
        contraction: UnionPwMultiAff,
        expansion: UnionMap<Dyn, Dyn>,
    ) -> ExpansionNode<S> {
        self.validate_parameter_payload(contraction.parameter_space(), "contraction");
        self.validate_parameter_payload(expansion.parameter_space(), "expansion");
        ExpansionNode(self.insert_unary(|child| ScheduleTreeKind::Expansion {
            contraction,
            expansion,
            child,
        }))
    }

    #[cfg(test)]
    fn insert_extension_fixture(self, extension: UnionMap<Dyn, Dyn>) -> ExtensionNode<S> {
        self.validate_parameter_payload(extension.parameter_space(), "extension");
        ExtensionNode(self.insert_unary(|child| ScheduleTreeKind::Extension { extension, child }))
    }

    #[must_use]
    pub fn view(&self) -> ScheduleNodeView<'_, S> {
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
    pub fn into_owned(self) -> ScheduleNodeOwned<S> {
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
    pub fn try_into_band(self) -> Result<BandNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Band, BandNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a context.
    pub fn try_into_context(
        self,
    ) -> Result<ContextNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Context, ContextNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a domain.
    pub fn try_into_domain(
        self,
    ) -> Result<DomainNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Domain, DomainNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not an expansion.
    pub fn try_into_expansion(
        self,
    ) -> Result<ExpansionNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Expansion, ExpansionNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not an extension.
    pub fn try_into_extension(
        self,
    ) -> Result<ExtensionNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Extension, ExtensionNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a filter.
    pub fn try_into_filter(
        self,
    ) -> Result<FilterNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Filter, FilterNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a leaf.
    pub fn try_into_leaf(self) -> Result<LeafNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Leaf, LeafNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a guard.
    pub fn try_into_guard(self) -> Result<GuardNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Guard, GuardNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a mark.
    pub fn try_into_mark(self) -> Result<MarkNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Mark, MarkNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a sequence.
    pub fn try_into_sequence(
        self,
    ) -> Result<SequenceNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
        self.try_owned(ScheduleNodeKind::Sequence, SequenceNode)
    }

    /// # Errors
    ///
    /// Returns a downcast error containing `self` when the node is not a set.
    pub fn try_into_set(self) -> Result<SetNode<S>, KindDowncastError<Self, ScheduleNodeKind>> {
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

    fn resolved(&self) -> ResolvedNode<'_> {
        resolve_path(&self.schedule.0.root, &self.path.indices())
    }
}

impl<S> fmt::Debug for ScheduleNode<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScheduleNode")
            .field("path", &self.path)
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Copy)]
enum ResolvedNode<'a> {
    Explicit(&'a ScheduleTree),
    ImplicitLeaf,
}

impl ResolvedNode<'_> {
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

fn resolve_path<'a>(root: &'a ScheduleTree, indices: &[usize]) -> ResolvedNode<'a> {
    let mut current = root;
    for (offset, index) in indices.iter().copied().enumerate() {
        match &current.kind {
            ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => {
                current = children
                    .get(index)
                    .expect("stored schedule path is invalid");
            }
            kind => {
                assert_eq!(index, 0, "stored unary schedule path is invalid");
                let child = kind
                    .unary_child()
                    .expect("stored leaf schedule path is invalid");
                if let Some(child) = child {
                    current = child;
                } else {
                    assert_eq!(
                        offset + 1,
                        indices.len(),
                        "stored path descends below an implicit leaf"
                    );
                    return ResolvedNode::ImplicitLeaf;
                }
            }
        }
    }
    ResolvedNode::Explicit(current)
}

fn replace_at(
    tree: &Rc<ScheduleTree>,
    path: &[usize],
    replacement: Option<Rc<ScheduleTree>>,
) -> Rc<ScheduleTree> {
    if path.is_empty() {
        return replacement.unwrap_or_else(|| ScheduleTree::new(ScheduleTreeKind::Leaf));
    }
    let index = path[0];
    let replacement = if path.len() == 1 {
        replacement
    } else {
        let child = explicit_child(tree, index);
        Some(replace_at(&child, &path[1..], replacement))
    };
    ScheduleTree::new(replace_child(&tree.kind, index, replacement))
}

fn subtree_at(tree: &Rc<ScheduleTree>, path: &[usize]) -> Option<Rc<ScheduleTree>> {
    if path.is_empty() {
        return Some(Rc::clone(tree));
    }
    let index = path[0];
    match &tree.kind {
        ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => {
            let child = children
                .get(index)
                .expect("stored schedule path is invalid");
            subtree_at(child, &path[1..])
        }
        kind => {
            assert_eq!(index, 0, "stored unary schedule path is invalid");
            if let Some(child) = kind
                .unary_child()
                .expect("stored leaf schedule path is invalid")
            {
                subtree_at(child, &path[1..])
            } else {
                assert_eq!(path.len(), 1, "stored path descends below an implicit leaf");
                None
            }
        }
    }
}

fn explicit_child(tree: &ScheduleTree, index: usize) -> Rc<ScheduleTree> {
    match &tree.kind {
        ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => children
            .get(index)
            .cloned()
            .expect("schedule child out of bounds"),
        kind => {
            assert_eq!(index, 0, "unary schedule child out of bounds");
            kind.unary_child()
                .expect("leaf has no children")
                .clone()
                .unwrap_or_else(|| ScheduleTree::new(ScheduleTreeKind::Leaf))
        }
    }
}

fn replace_child(
    kind: &ScheduleTreeKind,
    index: usize,
    replacement: Option<Rc<ScheduleTree>>,
) -> ScheduleTreeKind {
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
        pub struct $name<'a, S = Dyn> {
            node: &'a ScheduleNode<S>,
        }

        impl<'a, S> $name<'a, S> {
            #[must_use]
            pub fn as_node(&self) -> &ScheduleNode<S> {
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

impl<S: TupleSpec> BandNodeRef<'_, S> {
    fn state(&self) -> &BandState {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Band { state, .. },
                ..
            }) => state,
            _ => unreachable!("checked band refinement"),
        }
    }

    #[must_use]
    pub fn partial_schedule(&self) -> MultiUnionPwAff<Dyn, Dyn> {
        self.state().partial_schedule.clone()
    }

    #[must_use]
    pub fn space(&self) -> Space {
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
    pub fn ast_build_options(&self) -> UnionSet<Dyn> {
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

impl<S: TupleSpec> ContextNodeRef<'_, S> {
    #[must_use]
    pub fn context(&self) -> &Set<Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Context { context, .. },
                ..
            }) => context,
            _ => unreachable!("checked context refinement"),
        }
    }
}

impl<S: TupleSpec> DomainNodeRef<'_, S> {
    #[must_use]
    pub fn domain(&self) -> &UnionSet<Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Domain { domain, .. },
                ..
            }) => domain,
            _ => unreachable!("checked domain refinement"),
        }
    }
}

impl<S: TupleSpec> ExpansionNodeRef<'_, S> {
    #[must_use]
    pub fn contraction(&self) -> &UnionPwMultiAff {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Expansion { contraction, .. },
                ..
            }) => contraction,
            _ => unreachable!("checked expansion refinement"),
        }
    }

    #[must_use]
    pub fn expansion(&self) -> &UnionMap<Dyn, Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Expansion { expansion, .. },
                ..
            }) => expansion,
            _ => unreachable!("checked expansion refinement"),
        }
    }
}

impl<S: TupleSpec> ExtensionNodeRef<'_, S> {
    #[must_use]
    pub fn extension(&self) -> &UnionMap<Dyn, Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Extension { extension, .. },
                ..
            }) => extension,
            _ => unreachable!("checked extension refinement"),
        }
    }
}

impl<S: TupleSpec> FilterNodeRef<'_, S> {
    #[must_use]
    pub fn filter(&self) -> &UnionSet<Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Filter { filter, .. },
                ..
            }) => filter,
            _ => unreachable!("checked filter refinement"),
        }
    }
}

impl<S: TupleSpec> GuardNodeRef<'_, S> {
    #[must_use]
    pub fn guard(&self) -> &Set<Dyn> {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Guard { guard, .. },
                ..
            }) => guard,
            _ => unreachable!("checked guard refinement"),
        }
    }
}

impl<S: TupleSpec> MarkNodeRef<'_, S> {
    #[must_use]
    pub fn mark(&self) -> &Id {
        match self.node.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Mark { mark, .. },
                ..
            }) => mark,
            _ => unreachable!("checked mark refinement"),
        }
    }
}

pub enum ScheduleNodeView<'a, S = Dyn> {
    Band(BandNodeRef<'a, S>),
    Context(ContextNodeRef<'a, S>),
    Domain(DomainNodeRef<'a, S>),
    Expansion(ExpansionNodeRef<'a, S>),
    Extension(ExtensionNodeRef<'a, S>),
    Filter(FilterNodeRef<'a, S>),
    Leaf(LeafNodeRef<'a, S>),
    Guard(GuardNodeRef<'a, S>),
    Mark(MarkNodeRef<'a, S>),
    Sequence(SequenceNodeRef<'a, S>),
    Set(SetNodeRef<'a, S>),
}

macro_rules! node_owned {
    ($name:ident) => {
        #[must_use]
        pub struct $name<S = Dyn>(ScheduleNode<S>);

        impl<S> $name<S> {
            #[must_use]
            pub fn as_node(&self) -> &ScheduleNode<S> {
                &self.0
            }

            #[must_use]
            pub fn into_node(self) -> ScheduleNode<S> {
                self.0
            }
        }

        impl<S> Clone for $name<S> {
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

impl<S: TupleSpec> BandNode<S> {
    fn state(&self) -> &BandState {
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
    /// Panics if `options` belongs to another context or has a different parameter space.
    pub fn set_ast_build_options(self, options: UnionSet<Dyn>) -> Self {
        self.0.ctx().assert_same(options.ctx());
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

pub enum ScheduleNodeOwned<S = Dyn> {
    Band(BandNode<S>),
    Context(ContextNode<S>),
    Domain(DomainNode<S>),
    Expansion(ExpansionNode<S>),
    Extension(ExtensionNode<S>),
    Filter(FilterNode<S>),
    Leaf(LeafNode<S>),
    Guard(GuardNode<S>),
    Mark(MarkNode<S>),
    Sequence(SequenceNode<S>),
    Set(SetNode<S>),
}

struct ScheduleConstraintsInner<S> {
    domain: UnionSet<S>,
    context: Set<Dyn>,
    validity: UnionMap<S, S>,
    proximity: UnionMap<S, S>,
    coincidence: UnionMap<S, S>,
    condition: UnionMap<S, S>,
    conditional_validity: UnionMap<S, S>,
}

impl<S> Clone for ScheduleConstraintsInner<S> {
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

/// Persistent, always-valid input state for future schedule synthesis.
pub struct ScheduleConstraints<S = Dyn>(Rc<ScheduleConstraintsInner<S>>);

impl<S> Clone for ScheduleConstraints<S> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<S: TupleSpec> ScheduleConstraints<S> {
    #[must_use]
    /// # Panics
    ///
    /// Panics if the domain's parameter metadata cannot form a parameter context.
    pub fn on_domain(domain: UnionSet<S>) -> Self {
        let parameters = domain.parameter_space().clone();
        let context = Set::universe(
            SetSpace::<Dyn>::try_from_space(parameter_context_space(&parameters))
                .expect("dynamic context space"),
        );
        Self(crate::cow::new(ScheduleConstraintsInner {
            domain,
            context,
            validity: UnionMap::empty(parameters.clone()),
            proximity: UnionMap::empty(parameters.clone()),
            coincidence: UnionMap::empty(parameters.clone()),
            condition: UnionMap::empty(parameters.clone()),
            conditional_validity: UnionMap::empty(parameters),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.domain.ctx()
    }

    #[must_use]
    pub fn domain(&self) -> &UnionSet<S> {
        &self.0.domain
    }

    #[must_use]
    pub fn context(&self) -> &Set<Dyn> {
        &self.0.context
    }

    #[must_use]
    pub fn validity(&self) -> &UnionMap<S, S> {
        &self.0.validity
    }

    #[must_use]
    pub fn proximity(&self) -> &UnionMap<S, S> {
        &self.0.proximity
    }

    #[must_use]
    pub fn coincidence(&self) -> &UnionMap<S, S> {
        &self.0.coincidence
    }

    #[must_use]
    pub fn condition(&self) -> &UnionMap<S, S> {
        &self.0.condition
    }

    #[must_use]
    pub fn conditional_validity(&self) -> &UnionMap<S, S> {
        &self.0.conditional_validity
    }

    #[must_use]
    #[track_caller]
    pub fn set_context(mut self, context: Set<Dyn>) -> Self {
        validate_constraint_context(self.0.domain.parameter_space(), &context);
        crate::cow::make_mut(&mut self.0).context = context;
        self
    }

    #[must_use]
    pub fn set_validity(mut self, validity: UnionMap<S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &validity);
        crate::cow::make_mut(&mut self.0).validity = validity;
        self
    }

    #[must_use]
    pub fn set_proximity(mut self, proximity: UnionMap<S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &proximity);
        crate::cow::make_mut(&mut self.0).proximity = proximity;
        self
    }

    #[must_use]
    pub fn set_coincidence(mut self, coincidence: UnionMap<S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &coincidence);
        crate::cow::make_mut(&mut self.0).coincidence = coincidence;
        self
    }

    #[must_use]
    pub fn set_condition(mut self, condition: UnionMap<S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &condition);
        crate::cow::make_mut(&mut self.0).condition = condition;
        self
    }

    #[must_use]
    pub fn set_conditional_validity(mut self, conditional_validity: UnionMap<S, S>) -> Self {
        validate_constraint_relation(self.0.domain.parameter_space(), &conditional_validity);
        crate::cow::make_mut(&mut self.0).conditional_validity = conditional_validity;
        self
    }
}

impl<S> fmt::Debug for ScheduleConstraints<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScheduleConstraints")
            .field("domain", &self.0.domain)
            .field("context", &self.0.context)
            .finish_non_exhaustive()
    }
}

fn parameter_context_space(parameters: &Space) -> Space {
    let mut context = Space::set(parameters.ctx(), parameters.n_param(), 0);
    for position in 0..parameters.n_param() {
        if let Some(id) = parameters.dim_id(SpaceDim::Param, position) {
            context = context.set_dim_id(SpaceDim::Param, position, id);
        }
    }
    context
}

fn validate_constraint_context<S: TupleSpec>(parameters: &Space, context: &Set<S>) {
    parameters.ctx().assert_same(context.ctx());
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

fn validate_constraint_relation<S: TupleSpec>(parameters: &Space, relation: &UnionMap<S, S>) {
    parameters.ctx().assert_same(relation.ctx());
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

    fn parameters(ctx: &Context) -> Space {
        Space::params(ctx, 0)
    }

    fn schedule(ctx: &Context) -> Schedule<Dyn> {
        Schedule::from_domain(UnionSet::empty(parameters(ctx)))
    }

    fn zero_set(ctx: &Context) -> Set<Dyn> {
        Set::universe(
            SetSpace::try_from_space(Space::set(ctx, 0, 0)).expect("zero-dimensional set space"),
        )
    }

    fn partial_schedule(ctx: &Context) -> MultiUnionPwAff<Dyn> {
        let params = parameters(ctx);
        let range = SetSpace::try_from_space(Space::set(ctx, 0, 1)).expect("band range space");
        MultiUnionPwAff::new(range, vec![UnionPwAff::empty(params)], None)
    }

    fn leaf(schedule: &Schedule<Dyn>) -> ScheduleNode<Dyn> {
        schedule.root().child(0)
    }

    fn schedule_kind_matrix(
        ctx: &Context,
        base: &Schedule<Dyn>,
        params: &Space,
    ) -> Vec<ScheduleNode<Dyn>> {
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
            leaf(base)
                .insert_mark(Id::new(ctx, "matrix_mark"))
                .into_node(),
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
        let ctx = Context::new();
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

        let mark_id = Id::new(&ctx, "mark");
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
    }

    #[test]
    fn schedule_kind_matrix_covers_views_owned_downcasts_failures_and_cow() {
        let ctx = Context::new();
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
                ScheduleNodeKind::Expansion => assert!(node.clone().try_into_expansion().is_ok()),
                ScheduleNodeKind::Extension => assert!(node.clone().try_into_extension().is_ok()),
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
                .insert_mark(Id::new(&ctx, format!("cow_{:?}", node.kind())))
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
    }

    #[test]
    fn band_semantic_state_setters_are_persistent_and_bounds_checked() {
        let ctx = Context::new();
        let base = schedule(&ctx);
        let original = leaf(&base).insert_partial_schedule(partial_schedule(&ctx));
        let zero_range =
            SetSpace::try_from_space(Space::set(&ctx, 0, 0)).expect("zero-member band range");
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
                Space::map(&ctx, 0, 0, 1)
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
    }

    #[test]
    fn persistent_surgery_preserves_shared_subtrees_and_exact_positions() {
        let ctx = Context::new();
        let base = schedule(&ctx);
        let marked = leaf(&base).insert_mark(Id::new(&ctx, "shared")).into_node();
        let old_marked = marked.clone();
        let cloned_cursor = marked.clone();
        assert!(Rc::ptr_eq(&marked.path, &cloned_cursor.path));

        let params = parameters(&ctx);
        let sequence = marked
            .insert_sequence([UnionSet::empty(params.clone()), UnionSet::empty(params)])
            .into_node();
        let first_filter = sequence.child(0);
        let second_filter = sequence.child(1);
        assert!(first_filter.previous_sibling().is_none());
        assert!(
            first_filter
                .next_sibling()
                .expect("second filter")
                .same_position(&second_filter)
        );
        assert!(
            second_filter
                .previous_sibling()
                .expect("first filter")
                .same_position(&first_filter)
        );
        assert!(second_filter.next_sibling().is_none());
        assert!(
            first_filter
                .parent()
                .expect("sequence parent")
                .same_position(&sequence)
        );
        let left = first_filter.child(0);
        let right = second_filter.child(0);
        assert_eq!(left.kind(), ScheduleNodeKind::Mark);
        assert_eq!(right.kind(), ScheduleNodeKind::Mark);
        assert!(!left.same_position(&right));

        let left_tree =
            subtree_at(&sequence.schedule.0.root, &left.path.indices()).expect("left mark");
        let right_tree =
            subtree_at(&sequence.schedule.0.root, &right.path.indices()).expect("right mark");
        assert!(Rc::ptr_eq(&left_tree, &right_tree));

        assert_eq!(old_marked.kind(), ScheduleNodeKind::Mark);
        assert_eq!(old_marked.child(0).kind(), ScheduleNodeKind::Leaf);
        assert_eq!(sequence.kind(), ScheduleNodeKind::Sequence);
        assert!(!old_marked.same_position(&sequence));
    }

    #[test]
    fn invalid_structure_and_failed_downcast_preserve_invariants() {
        let ctx = Context::new();
        let base = schedule(&ctx);
        let anchored = leaf(&base).insert_context(zero_set(&ctx)).into_node();
        assert!(anchored.is_subtree_anchored());
        assert!(anchored.schedule.root().is_subtree_anchored());
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = leaf(&base).insert_sequence([]);
            }))
            .is_err()
        );

        let mismatched_parameters = Space::params(&ctx, 1);
        let mismatched_range =
            SetSpace::try_from_space(Space::set(&ctx, 1, 1)).expect("band range");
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

        let foreign = Context::new();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = leaf(&base).insert_mark(Id::new(&foreign, "foreign"));
            }))
            .is_err()
        );
    }

    #[test]
    fn schedule_constraints_defaults_and_cow_setters_remain_valid() {
        let ctx = Context::new();
        let domain = UnionSet::<Dyn>::empty(parameters(&ctx));
        let defaults = ScheduleConstraints::on_domain(domain);
        assert!(defaults.context().basic_set(0).is_universe());
        assert!(defaults.validity().is_empty());
        assert!(defaults.proximity().is_empty());
        assert!(defaults.coincidence().is_empty());
        assert!(defaults.condition().is_empty());
        assert!(defaults.conditional_validity().is_empty());

        let original = defaults.clone();
        let relation = UnionMap::<Dyn, Dyn>::empty(parameters(&ctx));
        let changed = defaults.set_validity(relation);
        assert!(original.validity().is_empty());
        assert!(changed.validity().is_empty());
        assert!(!Rc::ptr_eq(&original.0, &changed.0));

        let preserved = changed.clone();
        let mismatched = UnionMap::<Dyn, Dyn>::empty(Space::params(&ctx, 1));
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = changed.set_proximity(mismatched);
            }))
            .is_err()
        );
        assert!(preserved.proximity().is_empty());

        let non_parameter_context =
            Set::universe(SetSpace::try_from_space(Space::set(&ctx, 0, 1)).expect("set space"));
        let still_preserved = preserved.clone();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = preserved.set_context(non_parameter_context);
            }))
            .is_err()
        );
        assert!(still_preserved.context().basic_set(0).is_universe());
    }
}
