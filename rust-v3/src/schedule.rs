mod band;
mod spec;
pub use spec::{BandSpec, ScheduleSpec};
mod constraints;
mod group;
#[cfg(test)]
mod interruption_tests;
mod queries;
mod read;
mod reset_user;
mod scheduler;
mod transforms;
mod tree_queries;

use crate::aff::parameters_match;
use crate::int::Int;
use crate::{
    BasicSet, Constraint, Context, Id, IntVec, IslResult, LocalSpace, MapSpace, MultiUnionPwAff,
    Set, SetSpace, Space, SpaceTuple, UnionMap, UnionPwMultiAff, UnionSet,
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
struct BandState {
    partial_schedule: MultiUnionPwAff,
    coincident: Vec<bool>,
    permutable: bool,
    anchored: bool,
    ast_build_options: UnionSet,
    loop_types: Vec<AstLoopType>,
    isolate_loop_types: Vec<AstLoopType>,
}

impl BandState {
    #[track_caller]
    fn new(
        partial_schedule: MultiUnionPwAff,
        coincident: Vec<bool>,
        permutable: bool,
        anchored: bool,
        ast_build_options: UnionSet,
        loop_types: Vec<AstLoopType>,
        isolate_loop_types: Vec<AstLoopType>,
    ) -> Self {
        partial_schedule.ctx().assert_same(ast_build_options.ctx());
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

    fn set_member_loop_type(&mut self, position: usize, kind: AstLoopType, isolate: bool) {
        let types = if isolate {
            &mut self.isolate_loop_types
        } else {
            &mut self.loop_types
        };
        let member = types.get_mut(position).expect("band member out of bounds");
        if *member == kind {
            return;
        }
        *member = kind;

        let parameters = self.ast_build_options.parameter_space();
        let spaces = LOOP_TYPES.map(|(_, name)| loop_type_space(parameters, name, isolate));
        let remaining = self
            .ast_build_options
            .entries()
            .filter(|option| {
                !spaces
                    .iter()
                    .any(|space| option.space() == space.as_space())
            })
            .fold(UnionSet::empty(parameters.clone()), UnionSet::add_set);
        self.ast_build_options = add_loop_types(remaining, types, isolate);
    }

    fn set_ast_build_options(&mut self, options: UnionSet) {
        self.loop_types.fill(AstLoopType::Default);
        self.isolate_loop_types.fill(AstLoopType::Default);
        self.anchored = false;
        if options.plain_is_empty() {
            self.ast_build_options = options;
            return;
        }
        let parameters = options.parameter_space();
        let option_spaces = [false, true]
            .into_iter()
            .flat_map(|isolate| {
                LOOP_TYPES.into_iter().map(move |(kind, name)| {
                    (kind, isolate, loop_type_space(parameters, name, isolate))
                })
            })
            .collect::<Vec<_>>();
        let mut remaining = UnionSet::empty(parameters.clone());
        for option in options.entries() {
            if let Some((kind, isolate, _)) = option_spaces
                .iter()
                .find(|(_, _, space)| option.space() == space.as_space())
            {
                let types = if *isolate {
                    &mut self.isolate_loop_types
                } else {
                    &mut self.loop_types
                };
                for (position, member) in types.iter_mut().enumerate() {
                    if !option
                        .clone()
                        .fix_val(crate::SetDim::Set, 0, position)
                        .expect("loop option restriction")
                        .is_empty()
                        .expect("loop option emptiness")
                    {
                        assert_eq!(
                            *member,
                            AstLoopType::Default,
                            "conflicting loop type options"
                        );
                        *member = *kind;
                    }
                }
            } else {
                let space = option.space();
                self.anchored |=
                    space.is_wrapping() && space.tuple_name(SpaceTuple::Set) == Some("isolate");
                remaining = remaining.add_set(option);
            }
        }
        let options = add_loop_types(remaining, &self.loop_types, false);
        self.ast_build_options = add_loop_types(options, &self.isolate_loop_types, true);
    }
}

const LOOP_TYPES: [(AstLoopType, &str); 3] = [
    (AstLoopType::Atomic, "atomic"),
    (AstLoopType::Unroll, "unroll"),
    (AstLoopType::Separate, "separate"),
];

fn loop_type_space(parameters: &Space, name: &str, isolate: bool) -> SetSpace {
    let range = SetSpace::set_from_params(parameters.clone())
        .add_set_dims(1)
        .set_tuple_name(name);
    if isolate {
        MapSpace::from_range(range)
            .set_domain_tuple_name("isolate")
            .wrap()
    } else {
        range
    }
}

fn add_loop_types(options: UnionSet, types: &[AstLoopType], isolate: bool) -> UnionSet {
    add_loop_types_with(options, types, isolate, |_| Ok(())).expect("infallible loop options")
}

fn add_loop_types_with(
    mut options: UnionSet,
    types: &[AstLoopType],
    isolate: bool,
    mut tick: impl FnMut(&Context) -> IslResult<()>,
) -> IslResult<UnionSet> {
    let mut first = 0;
    while first < types.len() {
        tick(options.ctx())?;
        let kind = types[first];
        let mut end = first + 1;
        while end < types.len() && types[end] == kind {
            tick(options.ctx())?;
            end += 1;
        }
        if let Some((_, name)) = LOOP_TYPES.iter().find(|(loop_type, _)| *loop_type == kind) {
            let space = loop_type_space(options.parameter_space(), name, isolate);
            let local = LocalSpace::from(space.as_space().clone());
            let row = |constant: Int, coefficient: Int| {
                let mut values = vec![Int::zero(); 2 + space.as_space().n_param()];
                values[0] = constant;
                *values.last_mut().expect("set coordinate") = coefficient;
                IntVec::from_ints(space.ctx(), values)
            };
            let lower = -Int::from(first);
            let upper = Int::from(end - 1);
            let basic = BasicSet::universe(space.clone());
            let basic = if end == first + 1 {
                basic.add_constraint(Constraint::equality(local, row(lower, Int::one())))
            } else {
                basic
                    .add_constraint(Constraint::inequality(
                        local.clone(),
                        row(lower, Int::one()),
                    ))
                    .add_constraint(Constraint::inequality(local, row(upper, Int::from_i64(-1))))
            };
            options = options.add_set(Set::from_basic_set(basic));
        }
        first = end;
    }
    Ok(options)
}

#[derive(Clone, Debug)]
enum ScheduleTreeKind {
    Band {
        state: BandState,
        child: Option<Rc<ScheduleTree>>,
    },
    Context {
        context: Set,
        child: Option<Rc<ScheduleTree>>,
    },
    Domain {
        domain: UnionSet,
        child: Option<Rc<ScheduleTree>>,
    },
    Expansion {
        contraction: UnionPwMultiAff,
        expansion: UnionMap,
        child: Option<Rc<ScheduleTree>>,
    },
    Extension {
        extension: UnionMap,
        child: Option<Rc<ScheduleTree>>,
    },
    Filter {
        filter: UnionSet,
        child: Option<Rc<ScheduleTree>>,
    },
    #[allow(dead_code)] // Explicit leaves are representable; ordinary cursors use implicit leaves.
    Leaf,
    Guard {
        guard: Set,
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
pub(crate) struct ScheduleTree {
    kind: ScheduleTreeKind,
    anchored: bool,
}

impl ScheduleTree {
    pub(crate) fn kind(&self) -> ScheduleNodeKind {
        self.kind.kind()
    }

    pub(crate) fn child_count(&self) -> usize {
        self.kind.child_count()
    }

    #[track_caller]
    fn new(kind: ScheduleTreeKind) -> Rc<Self> {
        match &kind {
            ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => {
                assert!(!children.is_empty(), "sequence/set nodes require children");
                assert!(
                    children
                        .iter()
                        .all(|child| child.kind.kind() == ScheduleNodeKind::Filter),
                    "sequence/set children must be filters"
                );
            }
            _ => {}
        }
        assert!(
            children_of(&kind).all(|child| child.kind.kind() != ScheduleNodeKind::Domain),
            "domain nodes must be schedule roots"
        );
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

struct ScheduleCore {
    root: Rc<ScheduleTree>,
}

/// A persistent schedule tree over a statement domain.
#[derive(Clone)]
pub struct Schedule(Rc<ScheduleCore>);

impl Schedule {
    #[must_use]
    pub fn empty(parameter_space: Space) -> Self {
        Self::from_domain(UnionSet::empty(parameter_space))
    }

    #[must_use]
    pub fn from_domain(domain: impl std::borrow::Borrow<UnionSet>) -> Self {
        let domain = domain.borrow().clone();
        Self::from_root(ScheduleTree::new(ScheduleTreeKind::Domain {
            domain,
            child: None,
        }))
    }

    /// Construct a schedule rooted at an extension, as in
    /// `isl_schedule_node_from_extension`.
    #[must_use]
    pub fn from_extension(extension: UnionMap) -> Self {
        Self::from_root(ScheduleTree::new(ScheduleTreeKind::Extension {
            extension,
            child: None,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.parameter_space().ctx()
    }

    /// The domain payload of the root node.
    ///
    /// # Panics
    ///
    /// Panics for a schedule rooted at an extension, which has no root domain.
    #[must_use]
    #[track_caller]
    pub fn domain(&self) -> &UnionSet {
        match &self.0.root.kind {
            ScheduleTreeKind::Domain { domain, .. } => domain,
            _ => panic!("schedule root is not a domain node"),
        }
    }

    pub(crate) fn parameter_space(&self) -> &Space {
        match &self.0.root.kind {
            ScheduleTreeKind::Domain { domain, .. } => domain.parameter_space(),
            ScheduleTreeKind::Extension { extension, .. } => extension.parameter_space(),
            _ => unreachable!("validated schedule root"),
        }
    }

    pub fn root(&self) -> ScheduleNode {
        self.clone().into_root()
    }

    pub(crate) fn into_root(self) -> ScheduleNode {
        let current = CursorSubtree::Explicit(Rc::clone(&self.0.root));
        ScheduleNode(crate::cow::new(CursorState {
            schedule: self,
            current,
            path: None,
        }))
    }

    fn from_root(root: Rc<ScheduleTree>) -> Self {
        assert!(
            matches!(
                root.kind.kind(),
                ScheduleNodeKind::Domain | ScheduleNodeKind::Extension
            ),
            "schedule root must be a domain or extension node"
        );
        Self(crate::cow::new(ScheduleCore { root }))
    }
}

impl fmt::Debug for Schedule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = f.debug_struct("Schedule");
        match &self.0.root.kind {
            ScheduleTreeKind::Domain { domain, .. } => debug.field("domain", domain),
            ScheduleTreeKind::Extension { extension, .. } => debug.field("extension", extension),
            _ => unreachable!("validated schedule root"),
        };
        debug
            .field("root_kind", &self.0.root.kind.kind())
            .finish_non_exhaustive()
    }
}

#[derive(Clone)]
enum CursorSubtree {
    Explicit(Rc<ScheduleTree>),
    ImplicitLeaf,
}

impl CursorSubtree {
    fn resolved(&self) -> ResolvedNode<'_> {
        match self {
            Self::Explicit(tree) => ResolvedNode::Explicit(tree),
            Self::ImplicitLeaf => ResolvedNode::ImplicitLeaf,
        }
    }

    fn explicit(&self) -> Option<Rc<ScheduleTree>> {
        match self {
            Self::Explicit(tree) => Some(Rc::clone(tree)),
            Self::ImplicitLeaf => None,
        }
    }
}

struct CursorFrame {
    parent: Option<Rc<CursorFrame>>,
    parent_tree: Rc<ScheduleTree>,
    index: usize,
    depth: usize,
}

impl Clone for CursorFrame {
    fn clone(&self) -> Self {
        Self {
            parent: self.parent.clone(),
            parent_tree: Rc::clone(&self.parent_tree),
            index: self.index,
            depth: self.depth,
        }
    }
}

struct CursorState {
    schedule: Schedule,
    current: CursorSubtree,
    path: Option<Rc<CursorFrame>>,
}

impl Clone for CursorState {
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
pub struct ScheduleNode(Rc<CursorState>);

impl Clone for ScheduleNode {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl ScheduleNode {
    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.schedule.ctx()
    }

    #[must_use]
    pub fn schedule(&self) -> &Schedule {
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

    pub(crate) fn explicit_child_count(&self) -> usize {
        match self.resolved() {
            ResolvedNode::Explicit(tree) => children_of(&tree.kind).count(),
            ResolvedNode::ImplicitLeaf => 0,
        }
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

    /// Replace this subtree while preserving root and filter-child invariants.
    ///
    /// # Panics
    ///
    /// Panics if the replacement is not valid at this position or its parameters
    /// differ from the surrounding schedule.
    #[track_caller]
    pub fn replace_with(self, replacement: &Self) -> Self {
        self.ctx().assert_same(replacement.ctx());
        if self.has_parent() && replacement.kind() != ScheduleNodeKind::Leaf {
            self.validate_parameter_payload(
                replacement.schedule().parameter_space(),
                "replacement",
            );
        }
        self.replace_current_subtree(replacement.0.current.clone())
    }

    /// Whether both cursors refer to the same position in the same schedule.
    ///
    /// # Panics
    ///
    /// Panics if the cursors belong to different contexts.
    #[must_use]
    pub fn same_position(&self, other: &ScheduleNode) -> bool {
        self.same_position_with(other, || Ok(()))
            .expect("infallible position comparison")
    }

    pub(crate) fn try_same_position(&self, other: &Self) -> IslResult<bool> {
        self.same_position_with(other, || self.ctx().check_tick().map_err(Into::into))
    }

    fn same_position_with(
        &self,
        other: &Self,
        mut tick: impl FnMut() -> IslResult<()>,
    ) -> IslResult<bool> {
        self.ctx().assert_same(other.ctx());
        if !Rc::ptr_eq(&self.0.schedule.0, &other.0.schedule.0) || self.depth() != other.depth() {
            return Ok(false);
        }

        let mut left = self.0.path.as_deref();
        let mut right = other.0.path.as_deref();
        loop {
            tick()?;
            match (left, right) {
                (None, None) => return Ok(true),
                (Some(left_frame), Some(right_frame)) if left_frame.index == right_frame.index => {
                    record_cursor_path_step();
                    left = left_frame.parent.as_deref();
                    right = right_frame.parent.as_deref();
                }
                _ => return Ok(false),
            }
        }
    }

    /// Number of outer schedule dimensions, excluding the current node's band.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_schedule_depth(&self) -> IslResult<usize> {
        let mut depth = 0usize;
        let mut path = self.0.path.as_deref();
        while let Some(frame) = path {
            self.ctx().check_tick()?;
            if let ScheduleTreeKind::Band { state, .. } = &frame.parent_tree.kind {
                depth = depth
                    .checked_add(state.partial_schedule.len())
                    .ok_or_else(|| crate::IslError::__Bridge("schedule depth overflow".into()))?;
            }
            path = frame.parent.as_deref();
        }
        Ok(depth)
    }

    /// The closest shared ancestor, including either node itself.
    pub(crate) fn try_shared_ancestor(&self, other: &Self) -> IslResult<Self> {
        fn indices(node: &ScheduleNode) -> IslResult<Vec<usize>> {
            let mut indices = Vec::with_capacity(node.depth());
            let mut path = node.0.path.as_deref();
            while let Some(frame) = path {
                node.ctx().check_tick()?;
                indices.push(frame.index);
                path = frame.parent.as_deref();
            }
            Ok(indices)
        }
        self.ctx().assert_same(other.ctx());
        assert!(
            Rc::ptr_eq(&self.0.schedule.0, &other.0.schedule.0),
            "not part of same schedule"
        );
        let left = indices(self)?;
        let right = indices(other)?;
        let mut common = 0;
        for (a, b) in left.iter().rev().zip(right.iter().rev()) {
            self.ctx().check_tick()?;
            if a != b {
                break;
            }
            common += 1;
        }
        self.try_ancestor(self.depth() - common)
    }

    fn try_ancestor(&self, generation: usize) -> IslResult<Self> {
        let mut node = self.clone();
        for _ in 0..generation {
            self.ctx().check_tick()?;
            node = node.parent();
        }
        Ok(node)
    }

    /// Child of `ancestor` whose subtree contains this strict descendant.
    pub(crate) fn try_ancestor_child_position(&self, ancestor: &Self) -> IslResult<usize> {
        self.ctx().assert_same(ancestor.ctx());
        assert!(self.depth() > ancestor.depth(), "not a descendant");
        let child = self.try_ancestor(self.depth() - ancestor.depth() - 1)?;
        let position = child.child_position();
        assert!(
            child.parent().try_same_position(ancestor)?,
            "not a descendant"
        );
        Ok(position)
    }

    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter spaces differ, the insertion crosses the root or
    /// a sequence/set filter edge, or the subtree is anchored.
    pub fn insert_partial_schedule(
        self,
        partial_schedule: impl std::borrow::Borrow<MultiUnionPwAff>,
    ) -> Self {
        self.try_insert_partial_schedule(partial_schedule)
            .expect("cannot insert partial schedule")
    }

    /// Insert an integral band immediately above this node.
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
        partial_schedule: impl std::borrow::Borrow<MultiUnionPwAff>,
    ) -> IslResult<Self> {
        let partial_schedule = partial_schedule.borrow().clone();
        self.ctx().assert_same(partial_schedule.ctx());
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        if self.is_subtree_anchored() {
            return Err(crate::IslError::__Bridge(
                "cannot insert band node in anchored subtree".into(),
            ));
        }
        crate::relation::check_named_alignment(
            self.schedule().parameter_space(),
            partial_schedule.space(),
        );
        let state = BandState::from_partial_schedule(partial_schedule)?;
        let child = self.current_subtree();
        self.try_replace_subtree(CursorSubtree::Explicit(ScheduleTree::new(
            ScheduleTreeKind::Band { state, child },
        )))
    }

    /// Insert a context immediately above this node.
    ///
    /// # Panics
    ///
    /// Panics if the operands are incompatible, insertion is invalid or
    /// computation is interrupted.
    #[track_caller]
    pub fn insert_context(self, context: impl std::borrow::Borrow<Set>) -> Self {
        self.try_insert_context(context)
            .expect("cannot insert schedule context")
    }

    /// Insert a filter immediately above this node, merging with a current filter node.
    ///
    /// # Panics
    ///
    /// Panics if the operands are incompatible, insertion is invalid or
    /// computation is interrupted.
    #[track_caller]
    pub fn insert_filter(self, filter: impl std::borrow::Borrow<UnionSet>) -> Self {
        self.try_insert_filter(filter)
            .expect("cannot insert schedule filter")
    }

    /// Insert a guard immediately above this node.
    ///
    /// # Panics
    ///
    /// Panics if the operands are incompatible, insertion is invalid or
    /// computation is interrupted.
    #[track_caller]
    pub fn insert_guard(self, guard: impl std::borrow::Borrow<Set>) -> Self {
        self.try_insert_guard(guard)
            .expect("cannot insert schedule guard")
    }

    #[track_caller]
    pub fn insert_mark(self, mark: impl std::borrow::Borrow<Id>) -> Self {
        let mark = mark.borrow().clone();
        self.ctx().assert_same(mark.ctx());
        self.insert_unary(|child| ScheduleTreeKind::Mark { mark, child })
    }

    /// Insert a sequence node with the given child filters above this subtree.
    ///
    /// # Panics
    ///
    /// Panics if the operands are incompatible, the filter list is empty,
    /// insertion is invalid or computation is interrupted.
    #[track_caller]
    pub fn insert_sequence(self, filters: impl IntoIterator<Item = UnionSet>) -> Self {
        self.try_insert_sequence(filters)
            .expect("cannot insert schedule sequence")
    }

    /// Insert a set node with the given child filters above this subtree.
    ///
    /// # Panics
    ///
    /// Panics if the operands are incompatible, the filter list is empty,
    /// insertion is invalid or computation is interrupted.
    #[track_caller]
    pub fn insert_set(self, filters: impl IntoIterator<Item = UnionSet>) -> Self {
        self.try_insert_set(filters)
            .expect("cannot insert schedule set")
    }

    fn validate_parameter_payload(&self, payload_space: &Space, name: &str) {
        self.ctx().assert_same(payload_space.ctx());
        assert!(
            crate::relation::can_align(self.0.schedule.parameter_space(), payload_space),
            "schedule {name} has a different parameter space"
        );
    }

    #[track_caller]
    fn check_insert(&self) {
        assert!(self.has_parent(), "cannot insert node outside of root");
        assert!(
            !matches!(
                self.parent_kind(),
                ScheduleNodeKind::Sequence | ScheduleNodeKind::Set
            ),
            "cannot insert node between set or sequence node and its filter children"
        );
    }

    fn try_check_insert(&self) -> IslResult<()> {
        if !self.has_parent() {
            return Err(crate::IslError::__Bridge(
                "cannot insert node outside of root".into(),
            ));
        }
        if matches!(
            self.parent_kind(),
            ScheduleNodeKind::Sequence | ScheduleNodeKind::Set
        ) {
            return Err(crate::IslError::__Bridge(
                "cannot insert node between set or sequence node and its filter children".into(),
            ));
        }
        Ok(())
    }

    fn insert_unary(
        self,
        make_kind: impl FnOnce(Option<Rc<ScheduleTree>>) -> ScheduleTreeKind,
    ) -> Self {
        self.check_insert();
        let child = self.current_subtree();
        self.replace_current(ScheduleTree::new(make_kind(child)))
    }

    pub(crate) fn current_subtree(&self) -> Option<Rc<ScheduleTree>> {
        self.0.current.explicit()
    }

    fn replace_current(self, replacement: Rc<ScheduleTree>) -> Self {
        self.replace_current_subtree(CursorSubtree::Explicit(replacement))
    }

    fn try_replace_subtree(self, replacement: CursorSubtree) -> IslResult<Self> {
        self.replace_current_subtree_with(replacement, |ctx| ctx.check_tick().map_err(Into::into))
    }

    fn replace_current_subtree(self, replacement: CursorSubtree) -> Self {
        self.replace_current_subtree_with(replacement, |_| Ok(()))
            .expect("infallible schedule replacement")
    }

    fn replace_current_subtree_with(
        mut self,
        replacement: CursorSubtree,
        mut tick: impl FnMut(&Context) -> IslResult<()>,
    ) -> IslResult<Self> {
        tick(self.ctx())?;
        let mut ancestors = Vec::with_capacity(self.depth());
        let mut path = self.0.path.as_deref();
        while let Some(frame) = path {
            tick(self.ctx())?;
            record_cursor_path_step();
            ancestors.push((Rc::clone(&frame.parent_tree), frame.index));
            path = frame.parent.as_deref();
        }

        let replacement_kind = replacement.resolved().kind();
        if self.has_parent() {
            assert_ne!(
                replacement_kind,
                ScheduleNodeKind::Domain,
                "domain nodes must be schedule roots"
            );
            if matches!(
                self.parent_kind(),
                ScheduleNodeKind::Sequence | ScheduleNodeKind::Set
            ) {
                assert_eq!(
                    replacement_kind,
                    ScheduleNodeKind::Filter,
                    "sequence/set children must be filters"
                );
            }
        } else {
            assert!(
                matches!(
                    replacement_kind,
                    ScheduleNodeKind::Domain | ScheduleNodeKind::Extension
                ),
                "schedule root must be a domain or extension node"
            );
        }

        let mut child = replacement.explicit();
        let mut rebuilt = Vec::with_capacity(ancestors.len());
        for (parent, index) in ancestors {
            tick(self.ctx())?;
            record_cursor_path_step();
            let parent = ScheduleTree::new(replace_child(&parent.kind, index, child));
            child = Some(Rc::clone(&parent));
            rebuilt.push((parent, index));
        }
        let root = child.expect("validated schedule root");
        let schedule = Schedule::from_root(root);

        let mut path = None;
        for (depth, (parent_tree, index)) in rebuilt.into_iter().rev().enumerate() {
            tick(self.ctx())?;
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
        Ok(self)
    }

    #[track_caller]
    fn update_band_state(self, update: impl FnOnce(&mut BandState)) -> Self {
        let (mut state, child) = match self.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Band { state, child },
                ..
            }) => (state.clone(), child.clone()),
            _ => panic!("schedule node must be a band"),
        };
        update(&mut state);
        self.replace_current(ScheduleTree::new(ScheduleTreeKind::Band { state, child }))
    }

    /// Insert an expansion and its contraction above the current node.
    ///
    /// # Panics
    ///
    /// Panics for different contexts or parameters, or at an invalid insertion point.
    pub fn insert_expansion(
        self,
        contraction: impl std::borrow::Borrow<UnionPwMultiAff>,
        expansion: impl std::borrow::Borrow<UnionMap>,
    ) -> Self {
        let contraction = contraction.borrow().clone();
        let expansion = expansion.borrow().clone();
        self.ctx().assert_same(contraction.ctx());
        self.ctx().assert_same(expansion.ctx());
        self.validate_parameter_payload(contraction.parameter_space(), "contraction");
        self.validate_parameter_payload(expansion.parameter_space(), "expansion");
        self.insert_unary(|child| ScheduleTreeKind::Expansion {
            contraction,
            expansion,
            child,
        })
    }

    /// Insert an extension above the current node.
    ///
    /// # Panics
    ///
    /// Panics for different contexts or parameters, or at an invalid insertion point.
    pub fn insert_extension(self, extension: impl std::borrow::Borrow<UnionMap>) -> Self {
        let extension = extension.borrow().clone();
        self.validate_parameter_payload(extension.parameter_space(), "extension");
        self.insert_unary(|child| ScheduleTreeKind::Extension { extension, child })
    }

    #[must_use]
    pub fn view(&self) -> ScheduleNodeView<'_> {
        let ResolvedNode::Explicit(tree) = self.resolved() else {
            return ScheduleNodeView::Leaf;
        };
        match &tree.kind {
            ScheduleTreeKind::Band { state, .. } => ScheduleNodeView::Band {
                partial_schedule: &state.partial_schedule,
                permutable: state.permutable,
                coincident: &state.coincident,
                ast_loop_types: &state.loop_types,
                isolate_ast_loop_types: &state.isolate_loop_types,
                ast_build_options: &state.ast_build_options,
            },
            ScheduleTreeKind::Context { context, .. } => ScheduleNodeView::Context(context),
            ScheduleTreeKind::Domain { domain, .. } => ScheduleNodeView::Domain(domain),
            ScheduleTreeKind::Expansion {
                contraction,
                expansion,
                ..
            } => ScheduleNodeView::Expansion {
                contraction,
                expansion,
            },
            ScheduleTreeKind::Extension { extension, .. } => ScheduleNodeView::Extension(extension),
            ScheduleTreeKind::Filter { filter, .. } => ScheduleNodeView::Filter(filter),
            ScheduleTreeKind::Guard { guard, .. } => ScheduleNodeView::Guard(guard),
            ScheduleTreeKind::Leaf => ScheduleNodeView::Leaf,
            ScheduleTreeKind::Mark { mark, .. } => ScheduleNodeView::Mark(mark),
            ScheduleTreeKind::Sequence(_) => ScheduleNodeView::Sequence,
            ScheduleTreeKind::Set(_) => ScheduleNodeView::Set,
        }
    }

    #[track_caller]
    fn band_state(&self) -> &BandState {
        match self.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Band { state, .. },
                ..
            }) => state,
            _ => panic!("schedule node must be a band"),
        }
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn band_n_member(&self) -> usize {
        self.band_partial_schedule().len()
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn band_partial_schedule(&self) -> &MultiUnionPwAff {
        &self.band_state().partial_schedule
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn band_is_permutable(&self) -> bool {
        self.band_state().permutable
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn band_ast_build_options(&self) -> &UnionSet {
        &self.band_state().ast_build_options
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[track_caller]
    pub fn band_set_permutable(self, permutable: bool) -> Self {
        self.update_band_state(|state| state.permutable = permutable)
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node or the position is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn band_member_is_coincident(&self, position: usize) -> bool {
        *self
            .band_state()
            .coincident
            .get(position)
            .expect("band member out of bounds")
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node or the position is out of bounds.
    #[track_caller]
    pub fn band_member_set_coincident(self, position: usize, coincident: bool) -> Self {
        self.update_band_state(|state| {
            *state
                .coincident
                .get_mut(position)
                .expect("band member out of bounds") = coincident;
        })
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node or the position is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn band_member_ast_loop_type(&self, position: usize) -> AstLoopType {
        *self
            .band_state()
            .loop_types
            .get(position)
            .expect("band member out of bounds")
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node or the position is out of bounds.
    #[track_caller]
    pub fn band_member_set_ast_loop_type(self, position: usize, loop_type: AstLoopType) -> Self {
        self.update_band_state(|state| state.set_member_loop_type(position, loop_type, false))
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node or the position is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn band_member_isolate_ast_loop_type(&self, position: usize) -> AstLoopType {
        *self
            .band_state()
            .isolate_loop_types
            .get(position)
            .expect("band member out of bounds")
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node or the position is out of bounds.
    #[track_caller]
    pub fn band_member_set_isolate_ast_loop_type(
        self,
        position: usize,
        loop_type: AstLoopType,
    ) -> Self {
        self.update_band_state(|state| state.set_member_loop_type(position, loop_type, true))
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node or the parameter spaces differ.
    #[track_caller]
    pub fn band_set_ast_build_options(self, options: impl std::borrow::Borrow<UnionSet>) -> Self {
        let options = options.borrow().clone();
        self.ctx().assert_same(options.ctx());
        assert!(
            parameters_match(
                self.band_partial_schedule().space(),
                options.parameter_space()
            ),
            "AST build options have a different parameter space"
        );
        self.update_band_state(|state| state.set_ast_build_options(options))
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn context_set(&self) -> &Set {
        let ScheduleNodeView::Context(value) = self.view() else {
            panic!("schedule node must be a context node");
        };
        value
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn domain_set(&self) -> &UnionSet {
        let ScheduleNodeView::Domain(value) = self.view() else {
            panic!("schedule node must be a domain node");
        };
        value
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn expansion_contraction(&self) -> &UnionPwMultiAff {
        let ScheduleNodeView::Expansion {
            contraction: value, ..
        } = self.view()
        else {
            panic!("schedule node must be an expansion node");
        };
        value
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn expansion_expansion(&self) -> &UnionMap {
        let ScheduleNodeView::Expansion {
            expansion: value, ..
        } = self.view()
        else {
            panic!("schedule node must be an expansion node");
        };
        value
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn extension_map(&self) -> &UnionMap {
        let ScheduleNodeView::Extension(value) = self.view() else {
            panic!("schedule node must be an extension node");
        };
        value
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn filter_set(&self) -> &UnionSet {
        let ScheduleNodeView::Filter(value) = self.view() else {
            panic!("schedule node must be a filter node");
        };
        value
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn guard_set(&self) -> &Set {
        let ScheduleNodeView::Guard(value) = self.view() else {
            panic!("schedule node must be a guard node");
        };
        value
    }

    /// # Panics
    ///
    /// Panics if this cursor points to another kind of node.
    #[must_use]
    #[track_caller]
    pub fn mark_id(&self) -> &Id {
        let ScheduleNodeView::Mark(value) = self.view() else {
            panic!("schedule node must be a mark node");
        };
        value
    }

    fn resolved(&self) -> ResolvedNode<'_> {
        record_current_subtree_read();
        self.0.current.resolved()
    }
}

impl fmt::Debug for ScheduleNode {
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
enum ResolvedNode<'a> {
    Explicit(&'a ScheduleTree),
    ImplicitLeaf,
}

impl ResolvedNode<'_> {
    fn kind(self) -> ScheduleNodeKind {
        match self {
            Self::Explicit(tree) => tree.kind(),
            Self::ImplicitLeaf => ScheduleNodeKind::Leaf,
        }
    }

    fn child_count(self) -> usize {
        match self {
            Self::Explicit(tree) => tree.child_count(),
            Self::ImplicitLeaf => 0,
        }
    }
}

fn cursor_child(tree: &Rc<ScheduleTree>, index: usize) -> CursorSubtree {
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
            let replacement = replacement.expect("sequence/set children must be filters");
            assert_eq!(
                replacement.kind.kind(),
                ScheduleNodeKind::Filter,
                "sequence/set children must be filters"
            );
            children[index] = replacement;
            ScheduleTreeKind::Sequence(children)
        }
        ScheduleTreeKind::Set(children) => {
            let mut children = children.clone();
            let replacement = replacement.expect("sequence/set children must be filters");
            assert_eq!(
                replacement.kind.kind(),
                ScheduleNodeKind::Filter,
                "sequence/set children must be filters"
            );
            children[index] = replacement;
            ScheduleTreeKind::Set(children)
        }
        ScheduleTreeKind::Leaf => panic!("leaf has no children"),
    }
}

#[derive(Clone, Copy, Debug)]
pub enum ScheduleNodeView<'a> {
    Band {
        partial_schedule: &'a MultiUnionPwAff,
        permutable: bool,
        coincident: &'a [bool],
        ast_loop_types: &'a [AstLoopType],
        isolate_ast_loop_types: &'a [AstLoopType],
        ast_build_options: &'a UnionSet,
    },
    Context(&'a Set),
    Domain(&'a UnionSet),
    Expansion {
        contraction: &'a UnionPwMultiAff,
        expansion: &'a UnionMap,
    },
    Extension(&'a UnionMap),
    Filter(&'a UnionSet),
    Guard(&'a Set),
    Leaf,
    Mark(&'a Id),
    Sequence,
    Set,
}

/// Logical state of a [`ScheduleConstraints`] handle.
///
/// Pass to [`ScheduleConstraints::new`]. Prefer [`ScheduleConstraintsData::on_domain`] plus
/// struct-update syntax for sparse construction.
#[derive(Debug)]
pub struct ScheduleConstraintsData {
    pub domain: UnionSet,
    pub context: Set,
    pub validity: UnionMap,
    pub proximity: UnionMap,
    pub coincidence: UnionMap,
    pub condition: UnionMap,
    pub conditional_validity: UnionMap,
}

impl Clone for ScheduleConstraintsData {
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

impl ScheduleConstraintsData {
    /// Default bag for a required domain: universe parameter context and empty relations.
    ///
    /// # Panics
    ///
    /// Panics if the domain's parameter metadata cannot form a parameter context.
    #[must_use]
    pub fn on_domain(domain: impl std::borrow::Borrow<UnionSet>) -> Self {
        let domain = domain.borrow().clone();
        let parameters = domain.parameter_space().clone();
        let context = Set::universe(
            SetSpace::try_from_space(parameter_context_space(&parameters))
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

/// Persistent input state for schedule synthesis.
pub struct ScheduleConstraints(Rc<ScheduleConstraintsData>);

impl Clone for ScheduleConstraints {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl ScheduleConstraints {
    /// Builds schedule constraints from their full logical state.
    ///
    /// # Panics
    ///
    /// Panics if `context` or any relation is incompatible with `domain`'s parameter space.
    #[must_use]
    #[track_caller]
    pub fn new(data: ScheduleConstraintsData) -> Self {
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
    pub fn on_domain(domain: impl std::borrow::Borrow<UnionSet>) -> Self {
        Self::new(ScheduleConstraintsData::on_domain(domain))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.domain.ctx()
    }

    #[must_use]
    pub fn domain(&self) -> &UnionSet {
        &self.0.domain
    }

    #[must_use]
    pub fn context(&self) -> &Set {
        &self.0.context
    }

    #[must_use]
    pub fn validity(&self) -> &UnionMap {
        &self.0.validity
    }

    #[must_use]
    pub fn proximity(&self) -> &UnionMap {
        &self.0.proximity
    }

    #[must_use]
    pub fn coincidence(&self) -> &UnionMap {
        &self.0.coincidence
    }

    #[must_use]
    pub fn condition(&self) -> &UnionMap {
        &self.0.condition
    }

    #[must_use]
    pub fn conditional_validity(&self) -> &UnionMap {
        &self.0.conditional_validity
    }

    #[must_use]
    #[track_caller]
    pub fn set_context(mut self, context: impl std::borrow::Borrow<Set>) -> Self {
        let context = context.borrow().clone();
        validate_constraint_context(self.0.domain.parameter_space(), &context);
        crate::cow::make_mut(&mut self.0).context = context;
        self
    }

    #[must_use]
    pub fn set_validity(mut self, validity: impl std::borrow::Borrow<UnionMap>) -> Self {
        let validity = validity.borrow().clone();
        validate_constraint_relation(self.0.domain.parameter_space(), &validity);
        crate::cow::make_mut(&mut self.0).validity = validity;
        self
    }

    #[must_use]
    pub fn set_proximity(mut self, proximity: impl std::borrow::Borrow<UnionMap>) -> Self {
        let proximity = proximity.borrow().clone();
        validate_constraint_relation(self.0.domain.parameter_space(), &proximity);
        crate::cow::make_mut(&mut self.0).proximity = proximity;
        self
    }

    #[must_use]
    pub fn set_coincidence(mut self, coincidence: impl std::borrow::Borrow<UnionMap>) -> Self {
        let coincidence = coincidence.borrow().clone();
        validate_constraint_relation(self.0.domain.parameter_space(), &coincidence);
        crate::cow::make_mut(&mut self.0).coincidence = coincidence;
        self
    }

    #[must_use]
    pub fn set_condition(mut self, condition: impl std::borrow::Borrow<UnionMap>) -> Self {
        let condition = condition.borrow().clone();
        validate_constraint_relation(self.0.domain.parameter_space(), &condition);
        crate::cow::make_mut(&mut self.0).condition = condition;
        self
    }

    #[must_use]
    pub fn set_conditional_validity(
        mut self,
        conditional_validity: impl std::borrow::Borrow<UnionMap>,
    ) -> Self {
        let conditional_validity = conditional_validity.borrow().clone();
        validate_constraint_relation(self.0.domain.parameter_space(), &conditional_validity);
        crate::cow::make_mut(&mut self.0).conditional_validity = conditional_validity;
        self
    }
}

impl fmt::Debug for ScheduleConstraints {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScheduleConstraints")
            .field("domain", &self.0.domain)
            .field("context", &self.0.context)
            .finish_non_exhaustive()
    }
}

fn parameter_context_space(parameters: &Space) -> Space {
    parameters.clone().params()
}

fn validate_constraint_context(parameters: &Space, context: &Set) {
    parameters.ctx().assert_same(context.ctx());
    assert!(
        crate::relation::can_align(parameters, context.space()),
        "schedule context has a different parameter space"
    );
    assert_eq!(
        context.space().tuple_dim(SpaceTuple::Set),
        Some(0),
        "schedule context must have zero set dimensions"
    );
}

fn validate_constraint_relation(parameters: &Space, relation: &UnionMap) {
    parameters.ctx().assert_same(relation.ctx());
    assert!(
        crate::relation::can_align(parameters, relation.parameter_space()),
        "schedule relation has a different parameter space"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::UnionPwAff;
    use crate::cow::{outer_allocations, reset_outer_allocations};
    use crate::test_support::assert_panics;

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

    fn parameters(ctx: &Context) -> Space {
        ctx.params_space(0)
    }

    fn schedule(ctx: &Context) -> Schedule {
        Schedule::from_domain(UnionSet::empty(parameters(ctx)))
    }

    fn zero_set(ctx: &Context) -> Set {
        Set::universe(ctx.set_space(0, 0))
    }

    fn partial_schedule(ctx: &Context) -> MultiUnionPwAff {
        let params = parameters(ctx);
        let range = ctx.set_space(0, 1);
        MultiUnionPwAff::new(range, vec![UnionPwAff::empty(params)], None)
    }

    fn leaf(schedule: &Schedule) -> ScheduleNode {
        schedule.root().child(0)
    }

    fn schedule_kind_matrix(ctx: &Context, base: &Schedule, params: &Space) -> Vec<ScheduleNode> {
        vec![
            leaf(base).insert_partial_schedule(partial_schedule(ctx)),
            leaf(base).insert_context(zero_set(ctx)),
            base.root(),
            leaf(base).insert_expansion(
                UnionPwMultiAff::empty(params.clone()),
                UnionMap::empty(params.clone()),
            ),
            leaf(base).insert_extension(UnionMap::empty(params.clone())),
            leaf(base).insert_filter(UnionSet::empty(params.clone())),
            leaf(base),
            leaf(base).insert_guard(zero_set(ctx)),
            leaf(base).insert_mark(ctx.id("matrix_mark")),
            leaf(base).insert_sequence([
                UnionSet::empty(params.clone()),
                UnionSet::empty(params.clone()),
            ]),
            leaf(base).insert_set([
                UnionSet::empty(params.clone()),
                UnionSet::empty(params.clone()),
            ]),
        ]
    }

    #[test]
    fn all_schedule_node_variants_retain_their_payloads() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let params = parameters(&ctx);

            assert!(matches!(base.root().view(), ScheduleNodeView::Domain(_)));
            assert!(matches!(leaf(&base).view(), ScheduleNodeView::Leaf));

            let band = leaf(&base).insert_partial_schedule(partial_schedule(&ctx));
            let ScheduleNodeView::Band {
                partial_schedule,
                permutable,
                coincident,
                ast_loop_types,
                isolate_ast_loop_types,
                ast_build_options,
            } = band.view()
            else {
                panic!("expected band");
            };
            assert!(std::ptr::eq(partial_schedule, band.band_partial_schedule()));
            assert_eq!(band.band_n_member(), 1);
            assert!(!permutable);
            assert_eq!(coincident, &[false]);
            assert_eq!(ast_loop_types, &[AstLoopType::Default]);
            assert_eq!(isolate_ast_loop_types, &[AstLoopType::Default]);
            assert!(std::ptr::eq(
                ast_build_options,
                band.band_ast_build_options()
            ));
            assert!(!band.is_subtree_anchored());

            let context = leaf(&base).insert_context(zero_set(&ctx));
            assert!(matches!(context.view(), ScheduleNodeView::Context(_)));
            assert!(context.is_subtree_anchored());

            let contraction = UnionPwMultiAff::empty(params.clone());
            let expansion = UnionMap::empty(params.clone());
            let expansion_node = leaf(&base).insert_expansion(contraction, expansion);
            let ScheduleNodeView::Expansion {
                contraction,
                expansion,
            } = expansion_node.view()
            else {
                panic!("expected expansion");
            };
            assert!(contraction.is_empty().unwrap());
            assert!(expansion.is_empty().unwrap());

            let extension = UnionMap::empty(params.clone());
            let extension_node = leaf(&base).insert_extension(extension);
            assert!(matches!(
                extension_node.view(),
                ScheduleNodeView::Extension(_)
            ));
            assert!(extension_node.is_subtree_anchored());

            let filter = leaf(&base).insert_filter(UnionSet::empty(params.clone()));
            assert!(matches!(filter.view(), ScheduleNodeView::Filter(_)));

            let guard = leaf(&base).insert_guard(zero_set(&ctx));
            assert!(matches!(guard.view(), ScheduleNodeView::Guard(_)));
            assert!(guard.is_subtree_anchored());

            let mark_id = ctx.id("mark");
            let mark = leaf(&base).insert_mark(mark_id.clone());
            match mark.view() {
                ScheduleNodeView::Mark(id) => assert_eq!(id, &mark_id),
                _ => panic!("expected mark"),
            }

            let sequence = leaf(&base).insert_sequence([
                UnionSet::empty(params.clone()),
                UnionSet::empty(params.clone()),
            ]);
            assert_eq!(sequence.child_count(), 2);
            assert!(matches!(sequence.view(), ScheduleNodeView::Sequence));
            assert!(matches!(
                sequence.child(0).view(),
                ScheduleNodeView::Filter(_)
            ));

            let set =
                leaf(&base).insert_set([UnionSet::empty(params.clone()), UnionSet::empty(params)]);
            assert_eq!(set.child_count(), 2);
            assert!(matches!(set.view(), ScheduleNodeView::Set));
        });
    }

    #[test]
    fn schedule_kind_matrix_covers_payloads_and_cow() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let params = parameters(&ctx);
            let nodes = schedule_kind_matrix(&ctx, &base, &params);
            assert_eq!(nodes.len(), 11);

            for node in &nodes {
                let kind = match node.view() {
                    ScheduleNodeView::Band {
                        partial_schedule, ..
                    } => {
                        assert!(std::ptr::eq(partial_schedule, node.band_partial_schedule()));
                        ScheduleNodeKind::Band
                    }
                    ScheduleNodeView::Context(value) => {
                        assert!(std::ptr::eq(value, node.context_set()));
                        ScheduleNodeKind::Context
                    }
                    ScheduleNodeView::Domain(value) => {
                        assert!(std::ptr::eq(value, node.domain_set()));
                        ScheduleNodeKind::Domain
                    }
                    ScheduleNodeView::Expansion {
                        contraction,
                        expansion,
                    } => {
                        assert!(std::ptr::eq(contraction, node.expansion_contraction()));
                        assert!(std::ptr::eq(expansion, node.expansion_expansion()));
                        ScheduleNodeKind::Expansion
                    }
                    ScheduleNodeView::Extension(value) => {
                        assert!(std::ptr::eq(value, node.extension_map()));
                        ScheduleNodeKind::Extension
                    }
                    ScheduleNodeView::Filter(value) => {
                        assert!(std::ptr::eq(value, node.filter_set()));
                        ScheduleNodeKind::Filter
                    }
                    ScheduleNodeView::Guard(value) => {
                        assert!(std::ptr::eq(value, node.guard_set()));
                        ScheduleNodeKind::Guard
                    }
                    ScheduleNodeView::Mark(value) => {
                        assert!(std::ptr::eq(value, node.mark_id()));
                        ScheduleNodeKind::Mark
                    }
                    ScheduleNodeView::Leaf => ScheduleNodeKind::Leaf,
                    ScheduleNodeView::Sequence => ScheduleNodeKind::Sequence,
                    ScheduleNodeView::Set => ScheduleNodeKind::Set,
                };
                assert_eq!(kind, node.kind());

                let original = node.clone();
                if !node.has_parent() {
                    continue;
                }
                let changed = node
                    .clone()
                    .insert_mark(ctx.id(format!("cow_{:?}", node.kind())));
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
                    .band_member_set_ast_loop_type(0, loop_type)
                    .band_member_set_isolate_ast_loop_type(0, loop_type);
                assert_eq!(changed.band_member_ast_loop_type(0), loop_type);
                assert_eq!(changed.band_member_isolate_ast_loop_type(0), loop_type);
            }
        });
    }

    #[test]
    fn band_semantic_state_setters_are_persistent_and_bounds_checked() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let original = leaf(&base).insert_partial_schedule(partial_schedule(&ctx));
            let zero_range = ctx.set_space(0, 0);
            let zero_partial = MultiUnionPwAff::new(
                zero_range,
                Vec::new(),
                Some(UnionSet::empty(parameters(&ctx))),
            );
            let zero_band = leaf(&base).insert_partial_schedule(zero_partial);
            assert_eq!(zero_band.band_n_member(), 0);
            let changed = original
                .clone()
                .band_member_set_coincident(0, true)
                .band_member_set_ast_loop_type(0, AstLoopType::Unroll)
                .band_member_set_isolate_ast_loop_type(0, AstLoopType::Atomic)
                .band_set_permutable(true);

            assert!(!original.band_member_is_coincident(0));
            assert!(!original.band_is_permutable());
            assert_eq!(original.band_member_ast_loop_type(0), AstLoopType::Default);
            assert_eq!(
                original.band_member_isolate_ast_loop_type(0),
                AstLoopType::Default
            );

            assert!(changed.band_member_is_coincident(0));
            assert!(changed.band_is_permutable());
            assert!(
                original
                    .clone()
                    .band_set_permutable(true)
                    .child(0)
                    .parent()
                    .band_is_permutable()
            );
            assert_eq!(changed.band_member_ast_loop_type(0), AstLoopType::Unroll);
            assert_eq!(
                changed.band_member_isolate_ast_loop_type(0),
                AstLoopType::Atomic
            );

            let isolate = Set::universe(ctx.map_space(0, 0, 1).wrap().set_tuple_name("isolate"));
            let options = UnionSet::empty(parameters(&ctx)).add_set(isolate);
            let anchored = changed.clone().band_set_ast_build_options(options);
            assert!(anchored.is_subtree_anchored());
            assert_eq!(anchored.band_ast_build_options().len(), 1);
            assert!(!changed.is_subtree_anchored());
            let reset = anchored
                .band_member_set_ast_loop_type(0, AstLoopType::Separate)
                .band_set_ast_build_options(UnionSet::empty(parameters(&ctx)));
            assert!(!reset.is_subtree_anchored());
            assert!(!reset.schedule().root().is_subtree_anchored());

            assert_panics(|| {
                let _ = changed.clone().band_member_set_coincident(1, true);
            });
            assert!(changed.band_member_is_coincident(0));
        });
    }

    #[test]
    fn persistent_surgery_preserves_shared_subtrees_and_exact_positions() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let marked = leaf(&base).insert_mark(ctx.id("shared"));
            let old_marked = marked.clone();
            let cloned_cursor = marked.clone();
            assert!(Rc::ptr_eq(&marked.0, &cloned_cursor.0));

            let params = parameters(&ctx);
            let sequence =
                marked.insert_sequence([UnionSet::empty(params.clone()), UnionSet::empty(params)]);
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
    fn schedule_root_and_filter_children_are_structural_invariants() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let root = base.root();
            let leaf_node = leaf(&base);
            let rejected = |operation: &mut dyn FnMut()| {
                assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(operation)).is_err());
            };
            rejected(&mut || {
                let _ = root.clone().insert_mark(ctx.id("outside"));
            });
            rejected(&mut || {
                let _ = root.clone().replace_with(&leaf_node);
            });
            rejected(&mut || {
                let _ = leaf_node.clone().replace_with(&root);
            });
            for sequence in [true, false] {
                let filters = [
                    UnionSet::empty(parameters(&ctx)),
                    UnionSet::empty(parameters(&ctx)),
                ];
                let parent = if sequence {
                    leaf_node.clone().insert_sequence(filters)
                } else {
                    leaf_node.clone().insert_set(filters)
                };
                let filter = parent.child_at(0);
                rejected(&mut || {
                    let _ = filter.clone().insert_mark(ctx.id("between"));
                });
                rejected(&mut || {
                    let _ = filter
                        .clone()
                        .insert_filter(UnionSet::empty(parameters(&ctx)));
                });
                rejected(&mut || {
                    let _ = filter
                        .clone()
                        .insert_partial_schedule(partial_schedule(&ctx));
                });
                rejected(&mut || {
                    let _ = filter.clone().replace_with(&leaf_node);
                });
                let replaced = filter.replace_with(&parent.child_at(1));
                assert_eq!(replaced.kind(), ScheduleNodeKind::Filter);
                assert_eq!(replaced.parent_kind(), parent.kind());
            }
            let different = Schedule::from_domain(UnionSet::empty(ctx.params_space(1)));
            let replaced = root.clone().replace_with(&different.root());
            assert_eq!(replaced.schedule().domain().parameter_space().n_param(), 1);
            assert_eq!(base.domain().parameter_space().n_param(), 0);
            let extension = Schedule::from_extension(UnionMap::empty(parameters(&ctx)));
            let extension_root = extension.root();
            assert_eq!(extension_root.kind(), ScheduleNodeKind::Extension);
            assert_eq!(extension.parameter_space(), &parameters(&ctx));
            assert!(extension.root().is_subtree_anchored());
            rejected(&mut || {
                let _ = extension.domain();
            });
            rejected(&mut || {
                let _ = extension_root.clone().insert_mark(ctx.id("outside"));
            });
            assert_eq!(
                extension
                    .root()
                    .child(0)
                    .insert_mark(ctx.id("inside"))
                    .parent_kind(),
                ScheduleNodeKind::Extension
            );
            assert_eq!(
                root.replace_with(&extension_root).kind(),
                ScheduleNodeKind::Extension
            );
        });
    }

    #[test]
    fn ancestor_helpers_use_positions_even_for_shared_subtrees() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let partial = MultiUnionPwAff::new(
                ctx.set_space(0, 4),
                vec![UnionPwAff::empty(parameters(&ctx)); 4],
                None,
            );
            let band = leaf(&base).insert_partial_schedule(partial);
            let mark = band.child(0).insert_mark(ctx.id("shared"));
            let sequence = mark.insert_sequence([
                UnionSet::empty(parameters(&ctx)),
                UnionSet::empty(parameters(&ctx)),
            ]);
            let left = sequence.clone().grandchild(0, 0);
            let right = sequence.clone().grandchild(1, 0);
            assert_eq!(left.try_schedule_depth().unwrap(), 4);
            assert_eq!(sequence.try_schedule_depth().unwrap(), 4);
            assert_eq!(sequence.clone().parent().try_schedule_depth().unwrap(), 0);
            assert!(
                left.try_shared_ancestor(&right)
                    .unwrap()
                    .same_position(&sequence)
            );
            assert!(
                left.try_shared_ancestor(&sequence)
                    .unwrap()
                    .same_position(&sequence)
            );
            assert_eq!(left.try_ancestor_child_position(&sequence).unwrap(), 0);
            assert_eq!(right.try_ancestor_child_position(&sequence).unwrap(), 1);
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| left
                    .try_ancestor_child_position(&right)
                    .unwrap()))
                .is_err()
            );
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| left
                    .try_shared_ancestor(&base.root())
                    .unwrap()))
                .is_err()
            );
        });
    }

    #[test]
    fn band_options_round_trip_member_types_and_reject_conflicts() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let p = parameters(&ctx);
            let range = ctx.set_space(0, 4);
            let partial = MultiUnionPwAff::new(range, vec![UnionPwAff::empty(p.clone()); 4], None);
            let band = leaf(&base).insert_partial_schedule(partial);
            let option = |name, isolate| Set::universe(loop_type_space(&p, name, isolate));
            let anchored = band.clone().band_set_ast_build_options(
                UnionSet::empty(p.clone())
                    .add_set(option("unroll", false))
                    .add_set(option("atomic", true)),
            );
            let view = &anchored;
            for i in 0..4 {
                assert_eq!(view.band_member_ast_loop_type(i), AstLoopType::Unroll);
                assert_eq!(
                    view.band_member_isolate_ast_loop_type(i),
                    AstLoopType::Atomic
                );
            }
            assert!(!anchored.is_subtree_anchored());
            let changed = anchored
                .clone()
                .band_member_set_ast_loop_type(1, AstLoopType::Default)
                .band_member_set_ast_loop_type(2, AstLoopType::Separate);
            let options = changed.band_ast_build_options();
            let restored = band.clone().band_set_ast_build_options(options.clone());
            let view = &restored;
            assert_eq!(
                (0..4)
                    .map(|i| view.band_member_ast_loop_type(i))
                    .collect::<Vec<_>>(),
                vec![
                    AstLoopType::Unroll,
                    AstLoopType::Default,
                    AstLoopType::Separate,
                    AstLoopType::Unroll
                ]
            );
            assert!(view.band_ast_build_options().plain_is_equal(options));
            let reset = restored.band_set_ast_build_options(UnionSet::empty(p.clone()));
            let view = &reset;
            assert!(view.band_ast_build_options().is_empty().unwrap());
            for i in 0..4 {
                assert_eq!(view.band_member_ast_loop_type(i), AstLoopType::Default);
                assert_eq!(
                    view.band_member_isolate_ast_loop_type(i),
                    AstLoopType::Default
                );
            }
            let conflict = UnionSet::empty(p.clone())
                .add_set(option("atomic", false))
                .add_set(option("unroll", false));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| band
                    .clone()
                    .band_set_ast_build_options(conflict)))
                .is_err()
            );
            let local = LocalSpace::from(loop_type_space(&p, "atomic", false).into_space())
                .add_division(2, ctx.int_vec([0, 1]));
            let even = Set::from_basic_set(
                BasicSet::from_local_space(local.clone())
                    .add_constraint(Constraint::equality(local, ctx.int_vec([0, 1, -2]))),
            );
            let with_div = band.band_set_ast_build_options(UnionSet::empty(p).add_set(even));
            let view = &with_div;
            assert_eq!(
                (0..4)
                    .map(|i| view.band_member_ast_loop_type(i))
                    .collect::<Vec<_>>(),
                vec![
                    AstLoopType::Atomic,
                    AstLoopType::Default,
                    AstLoopType::Atomic,
                    AstLoopType::Default
                ]
            );
            let context = leaf(&base).insert_context(zero_set(&ctx));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                    || context.insert_partial_schedule(partial_schedule(&ctx))
                ))
                .is_err()
            );
        });
    }

    #[test]
    fn loop_options_use_integer_feasibility_with_parameters_and_locals() {
        Context::with(|ctx| {
            let p = ctx
                .params_space(1)
                .set_dim_name(crate::SpaceDim::Param, 0, "p");
            let base = Schedule::from_domain(UnionSet::empty(p.clone()));
            let range = SetSpace::set_from_params(p.clone()).insert_set_dims(0, 3);
            let partial = MultiUnionPwAff::new(range, vec![UnionPwAff::empty(p.clone()); 3], None);
            let band = leaf(&base).insert_partial_schedule(partial);
            let local =
                LocalSpace::from(loop_type_space(&p, "atomic", false).into_space()).add_unknown();
            let option = Set::from_basic_set(BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::equality(local.clone(), ctx.int_vec([0, 1, -1, 0])),
                    Constraint::equality(local, ctx.int_vec([0, 0, 1, -2])),
                ],
            ));
            let changed = band.band_set_ast_build_options(UnionSet::empty(p).add_set(option));
            assert_eq!(changed.band_member_ast_loop_type(0), AstLoopType::Atomic);
            assert_eq!(changed.band_member_ast_loop_type(1), AstLoopType::Default);
            assert_eq!(changed.band_member_ast_loop_type(2), AstLoopType::Atomic);
        });
    }

    #[test]
    fn invalid_structure_and_wrong_kind_preserve_invariants() {
        Context::with(|ctx| {
            let base = schedule(&ctx);
            let anchored = leaf(&base).insert_context(zero_set(&ctx));
            assert!(anchored.is_subtree_anchored());
            assert!(anchored.schedule().root().is_subtree_anchored());
            assert_panics(|| {
                let _ = leaf(&base).insert_sequence([]);
            });

            let mismatched_parameters = ctx.params_space(1);
            let mismatched_range = ctx.set_space(1, 1);
            let mismatched_partial = MultiUnionPwAff::new(
                mismatched_range,
                vec![UnionPwAff::empty(mismatched_parameters)],
                None,
            );
            assert_panics(|| {
                let _ = leaf(&base).insert_partial_schedule(mismatched_partial);
            });

            let original = leaf(&base);
            assert_panics(|| {
                let _ = original.clone().band_set_permutable(true);
            });
            assert_eq!(original.kind(), ScheduleNodeKind::Leaf);
            assert!(original.same_position(&leaf(&base)));
        });
    }

    #[test]
    fn schedule_constraints_defaults_and_cow_setters_remain_valid() {
        Context::with(|ctx| {
            let domain = UnionSet::empty(parameters(&ctx));
            let defaults = ScheduleConstraints::on_domain(domain);
            assert!(
                defaults
                    .context()
                    .basic_sets()
                    .next()
                    .expect("default universe context")
                    .is_universe()
                    .unwrap()
            );
            assert!(defaults.validity().is_empty().unwrap());
            assert!(defaults.proximity().is_empty().unwrap());
            assert!(defaults.coincidence().is_empty().unwrap());
            assert!(defaults.condition().is_empty().unwrap());
            assert!(defaults.conditional_validity().is_empty().unwrap());

            let via_new = ScheduleConstraints::new(ScheduleConstraintsData {
                context: defaults.context().clone(),
                ..ScheduleConstraintsData::on_domain(UnionSet::empty(parameters(&ctx)))
            });
            assert!(via_new.validity().is_empty().unwrap());
            assert!(
                via_new
                    .context()
                    .basic_sets()
                    .next()
                    .expect("universe context")
                    .is_universe()
                    .unwrap()
            );

            let original = defaults.clone();
            let relation = UnionMap::empty(parameters(&ctx));
            let changed = defaults.set_validity(relation);
            assert!(original.validity().is_empty().unwrap());
            assert!(changed.validity().is_empty().unwrap());
            assert!(!Rc::ptr_eq(&original.0, &changed.0));

            let preserved = changed.clone();
            let mismatched = UnionMap::empty(ctx.params_space(1));
            assert_panics(|| {
                let _ = changed.set_proximity(mismatched);
            });
            assert!(preserved.proximity().is_empty().unwrap());

            let non_parameter_context = Set::universe(ctx.set_space(0, 1));
            let still_preserved = preserved.clone();
            assert_panics(|| {
                let _ = preserved.set_context(non_parameter_context);
            });
            assert!(
                still_preserved
                    .context()
                    .basic_sets()
                    .next()
                    .expect("preserved universe context")
                    .is_universe()
                    .unwrap()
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
                cursor = cursor.insert_mark(ctx.id(format!("depth-{index}")));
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
            assert!(matches!(cursor.view(), ScheduleNodeView::Leaf));
            assert_eq!(cursor_costs(), (4, 0));
            assert_eq!(outer_allocations(), 0);

            reset_outer_allocations();
            let cloned = cursor.clone();
            assert!(Rc::ptr_eq(&cursor.0, &cloned.0));
            assert_eq!(outer_allocations(), 0);

            reset_cursor_costs();
            let changed = cloned.insert_mark(ctx.id("deep-replacement"));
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
                .insert_sequence([
                    UnionSet::empty(params.clone()),
                    UnionSet::empty(params.clone()),
                ]);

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
                .insert_sequence([UnionSet::empty(params.clone()), UnionSet::empty(params)]);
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
