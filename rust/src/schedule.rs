use crate::formula::ParsedExpr;
use crate::relation::{MapCore, TupleShape, input_var, map_space, output_var};
use crate::scheduler::{self, PlanTree, ScheduleProblem};
use crate::tuple::{Dyn, TupleSpec};
use crate::{Context, Id, MultiUnionPwAff, MultiVal, Set, UnionMap, UnionSet};
use rug::Integer;
use std::fmt;
use std::marker::PhantomData;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScheduleError {
    message: String,
}

impl ScheduleError {
    fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for ScheduleError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}

impl std::error::Error for ScheduleError {}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScheduleOptions {
    pub whole_component: bool,
    pub maximize_coincidence: bool,
    pub outer_coincidence: bool,
    pub max_coefficient: Option<Integer>,
    pub max_constant: Option<Integer>,
}

impl Default for ScheduleOptions {
    fn default() -> Self {
        Self {
            whole_component: true,
            maximize_coincidence: false,
            outer_coincidence: false,
            max_coefficient: None,
            max_constant: None,
        }
    }
}

#[must_use]
pub struct ScheduleConstraints<S: TupleSpec = Dyn> {
    domain: UnionSet<S>,
    context: Option<Set<Dyn>>,
    validity: Option<UnionMap<S, S>>,
    coincidence: Option<UnionMap<S, S>>,
    proximity: Option<UnionMap<S, S>>,
    conditional_validity: Option<(UnionMap<S, S>, UnionMap<S, S>)>,
}

impl<S: TupleSpec> Clone for ScheduleConstraints<S> {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            context: self.context.clone(),
            validity: self.validity.clone(),
            coincidence: self.coincidence.clone(),
            proximity: self.proximity.clone(),
            conditional_validity: self.conditional_validity.clone(),
        }
    }
}

impl<S: TupleSpec> ScheduleConstraints<S> {
    pub fn on_domain(domain: UnionSet<S>) -> Self {
        Self {
            domain,
            context: None,
            validity: None,
            coincidence: None,
            proximity: None,
            conditional_validity: None,
        }
    }

    pub fn ctx(&self) -> &Context {
        self.domain.ctx()
    }

    pub fn domain(&self) -> UnionSet<S> {
        self.domain.clone()
    }

    pub fn context(&self) -> Option<Set<Dyn>> {
        self.context.clone()
    }

    pub fn validity(&self) -> Option<UnionMap<S, S>> {
        self.validity.clone()
    }

    pub fn coincidence(&self) -> Option<UnionMap<S, S>> {
        self.coincidence.clone()
    }

    pub fn proximity(&self) -> Option<UnionMap<S, S>> {
        self.proximity.clone()
    }

    pub fn set_context(mut self, context: Set<Dyn>) -> Self {
        self.ctx().assert_same(context.ctx());
        self.context = Some(context);
        self
    }

    pub fn set_validity(mut self, validity: UnionMap<S, S>) -> Self {
        self.ctx().assert_same(validity.ctx());
        self.validity = Some(validity);
        self
    }

    pub fn set_coincidence(mut self, coincidence: UnionMap<S, S>) -> Self {
        self.ctx().assert_same(coincidence.ctx());
        self.coincidence = Some(coincidence);
        self
    }

    pub fn set_proximity(mut self, proximity: UnionMap<S, S>) -> Self {
        self.ctx().assert_same(proximity.ctx());
        self.proximity = Some(proximity);
        self
    }

    pub fn set_conditional_validity(
        mut self,
        condition: UnionMap<S, S>,
        validity: UnionMap<S, S>,
    ) -> Self {
        self.ctx().assert_same(condition.ctx());
        self.ctx().assert_same(validity.ctx());
        self.conditional_validity = Some((condition, validity));
        self
    }
    pub fn conditional_validity_condition(&self) -> Option<UnionMap<S, S>> {
        self.conditional_validity
            .as_ref()
            .map(|(condition, _)| condition.clone())
    }

    pub fn conditional_validity(&self) -> Option<UnionMap<S, S>> {
        self.conditional_validity
            .as_ref()
            .map(|(_, validity)| validity.clone())
    }

    pub fn compute_schedule(self) -> Result<Schedule<S>, ScheduleError> {
        self.compute_schedule_with_options(ScheduleOptions::default())
    }

    pub fn compute_schedule_with_options(
        self,
        options: ScheduleOptions,
    ) -> Result<Schedule<S>, ScheduleError> {
        if self.domain.is_empty() {
            return Ok(Schedule::from_domain(self.domain));
        }
        let empty_maps = &[][..];
        let (condition, conditional_validity) = self
            .conditional_validity
            .as_ref()
            .map_or((empty_maps, empty_maps), |(condition, validity)| {
                (condition.cores.as_slice(), validity.cores.as_slice())
            });
        let engine_options = scheduler::ScheduleOptions {
            whole_component: options.whole_component,
            maximize_coincidence: options.maximize_coincidence,
            outer_coincidence: options.outer_coincidence,
            max_coefficient: options.max_coefficient,
            max_constant: options.max_constant,
        };
        let plan = scheduler::build_plan(ScheduleProblem {
            domain: self.domain.cores.as_slice(),
            context: self.context.as_ref().map(|context| &context.core.relation),
            validity: self
                .validity
                .as_ref()
                .map_or(empty_maps, |map| map.cores.as_slice()),
            coincidence: self
                .coincidence
                .as_ref()
                .map_or(empty_maps, |map| map.cores.as_slice()),
            proximity: self
                .proximity
                .as_ref()
                .map_or(empty_maps, |map| map.cores.as_slice()),
            condition,
            conditional_validity,
            options: engine_options,
        })
        .map_err(|error| ScheduleError::new(error.message()))?;
        let ctx = self.domain.ctx().clone();
        let map = UnionMap::from_cores(ctx.clone(), plan.map_cores());
        let child = plan_tree_node(&plan.tree, &self.domain);
        let root = Rc::new(TreeNode {
            kind: ScheduleNodeKind::Domain,
            payload: NodePayload::Domain(self.domain.clone()),
            children: vec![Rc::new(child)],
        });
        Ok(Schedule {
            ctx,
            domain: self.domain,
            map,
            root,
        })
    }
}

#[must_use]
pub struct Schedule<S: TupleSpec = Dyn> {
    ctx: Context,
    domain: UnionSet<S>,
    map: UnionMap<S, Dyn>,
    root: Rc<TreeNode<S>>,
}

impl<S: TupleSpec> Clone for Schedule<S> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            domain: self.domain.clone(),
            map: self.map.clone(),
            root: self.root.clone(),
        }
    }
}

impl<S: TupleSpec> Schedule<S> {
    pub fn from_domain(domain: UnionSet<S>) -> Self {
        let ranks = vec![Integer::from(0); domain.cores.len()];
        Self::from_ranked_domain(domain, &ranks)
    }

    fn from_ranked_domain(domain: UnionSet<S>, ranks: &[Integer]) -> Self {
        let ctx = domain.ctx().clone();
        let map = schedule_map(&domain, ranks);
        let band_members = map.cores.first().map_or(0, |core| core.range.arity());
        let root = Rc::new(TreeNode {
            kind: ScheduleNodeKind::Domain,
            payload: NodePayload::Domain(domain.clone()),
            children: vec![Rc::new(TreeNode {
                kind: ScheduleNodeKind::Band,
                payload: NodePayload::Band(BandData {
                    members: (0..band_members).collect(),
                    permutable: false,
                    coincident: vec![false; band_members],
                    tile_sizes: None,
                }),
                children: vec![Rc::new(TreeNode::leaf())],
            })],
        });
        Self {
            ctx,
            domain,
            map,
            root,
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn domain(&self) -> UnionSet<S> {
        self.domain.clone()
    }

    pub fn get_map(&self) -> UnionMap<S, Dyn> {
        self.map.clone()
    }
    pub fn to_yaml_string(&self) -> String {
        let mut output = format!("domain: \"{}\"\n", yaml_escape(&self.domain.to_string()));
        if let Some(child) = self.root.children.first() {
            if child.kind != ScheduleNodeKind::Leaf {
                output.push_str("child:\n");
                serialize_schedule_node(child, &self.map, 1, false, &mut output);
            }
        }
        output
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self.map.is_equal(&other.map) && self.root == other.root
    }

    pub fn root(&self) -> ScheduleNode<S> {
        ScheduleNode {
            schedule: self.clone(),
            path: Vec::new(),
        }
    }

    pub fn intersect_domain(mut self, domain: UnionSet<S>) -> Self {
        self.ctx.assert_same(domain.ctx());
        self.map = self.map.intersect_domain(domain.clone());
        self.domain = self.domain.intersect(domain.clone());
        self.root = Rc::new(TreeNode {
            kind: ScheduleNodeKind::Domain,
            payload: NodePayload::Domain(self.domain.clone()),
            children: self.root.children.clone(),
        });
        self
    }

    pub fn sequence(self, other: Self) -> Self {
        self.combine(other, ScheduleNodeKind::Sequence)
    }

    pub fn set(self, other: Self) -> Self {
        self.combine(other, ScheduleNodeKind::Set)
    }

    fn combine(mut self, other: Self, kind: ScheduleNodeKind) -> Self {
        self.ctx.assert_same(&other.ctx);
        self.domain = self.domain.union(other.domain);
        self.map = self.map.union(other.map);
        self.root = Rc::new(TreeNode {
            kind: ScheduleNodeKind::Domain,
            payload: NodePayload::Domain(self.domain.clone()),
            children: vec![Rc::new(TreeNode {
                kind,
                payload: NodePayload::None,
                children: vec![self.root, other.root],
            })],
        });
        self
    }
}

impl<S: TupleSpec> fmt::Display for Schedule<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        format_tree(&self.root, formatter, 0)
    }
}

impl<S: TupleSpec> fmt::Debug for Schedule<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Schedule")
            .field("map", &self.map)
            .field("tree", &self.to_string())
            .finish()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, PartialEq, Eq)]
struct BandData {
    members: Vec<usize>,
    permutable: bool,
    coincident: Vec<bool>,
    tile_sizes: Option<Vec<Integer>>,
}

enum NodePayload<S: TupleSpec> {
    None,
    Domain(UnionSet<S>),
    Filter(UnionSet<S>),
    Context(Set<Dyn>),
    Guard(Set<Dyn>),
    Mark(Id),
    Band(BandData),
}

impl<S: TupleSpec> Clone for NodePayload<S> {
    fn clone(&self) -> Self {
        match self {
            Self::None => Self::None,
            Self::Domain(value) => Self::Domain(value.clone()),
            Self::Filter(value) => Self::Filter(value.clone()),
            Self::Context(value) => Self::Context(value.clone()),
            Self::Guard(value) => Self::Guard(value.clone()),
            Self::Mark(value) => Self::Mark(value.clone()),
            Self::Band(value) => Self::Band(value.clone()),
        }
    }
}

impl<S: TupleSpec> PartialEq for NodePayload<S> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::None, Self::None) => true,
            (Self::Domain(left), Self::Domain(right))
            | (Self::Filter(left), Self::Filter(right)) => left.is_equal(right),
            (Self::Context(left), Self::Context(right))
            | (Self::Guard(left), Self::Guard(right)) => left.is_equal(right),
            (Self::Mark(left), Self::Mark(right)) => left == right,
            (Self::Band(left), Self::Band(right)) => left == right,
            _ => false,
        }
    }
}

struct TreeNode<S: TupleSpec> {
    kind: ScheduleNodeKind,
    payload: NodePayload<S>,
    children: Vec<Rc<TreeNode<S>>>,
}

impl<S: TupleSpec> Clone for TreeNode<S> {
    fn clone(&self) -> Self {
        Self {
            kind: self.kind,
            payload: self.payload.clone(),
            children: self.children.clone(),
        }
    }
}

impl<S: TupleSpec> TreeNode<S> {
    fn leaf() -> Self {
        Self {
            kind: ScheduleNodeKind::Leaf,
            payload: NodePayload::None,
            children: Vec::new(),
        }
    }
}

impl<S: TupleSpec> PartialEq for TreeNode<S> {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.payload == other.payload && self.children == other.children
    }
}

#[must_use]
pub struct ScheduleNode<S: TupleSpec = Dyn> {
    schedule: Schedule<S>,
    path: Vec<usize>,
}

impl<S: TupleSpec> Clone for ScheduleNode<S> {
    fn clone(&self) -> Self {
        Self {
            schedule: self.schedule.clone(),
            path: self.path.clone(),
        }
    }
}

impl<S: TupleSpec> fmt::Debug for ScheduleNode<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ScheduleNode")
            .field("kind", &self.kind())
            .field("path", &self.path)
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KindDowncastError<V, K> {
    pub value: V,
    pub expected: K,
    pub actual: K,
}

pub struct ScheduleNodeRef<'a, S: TupleSpec = Dyn>(&'a ScheduleNode<S>);

impl<'a, S: TupleSpec> ScheduleNodeRef<'a, S> {
    pub fn as_node(&self) -> &'a ScheduleNode<S> {
        self.0
    }
}

pub struct BandNodeRef<'a, S: TupleSpec = Dyn>(&'a ScheduleNode<S>);

impl<'a, S: TupleSpec> BandNodeRef<'a, S> {
    pub fn as_node(&self) -> &'a ScheduleNode<S> {
        self.0
    }

    pub fn n_members(&self) -> usize {
        self.0.band_members()
    }

    pub fn member_coincident(&self, position: usize) -> bool {
        self.0.band_member_coincident(position)
    }

    pub fn permutable(&self) -> bool {
        self.0.band_permutable()
    }
}

#[must_use]
pub struct BandNode<S: TupleSpec = Dyn>(ScheduleNode<S>);

impl<S: TupleSpec> BandNode<S> {
    pub fn as_node(&self) -> &ScheduleNode<S> {
        &self.0
    }

    pub fn into_node(self) -> ScheduleNode<S> {
        self.0
    }

    pub fn tile(self, sizes: MultiVal<Dyn>) -> Self {
        Self(self.0.tile(sizes))
    }

    pub fn split(self, position: usize) -> Self {
        Self(self.0.split(position))
    }

    pub fn set_permutable(self, permutable: bool) -> Self {
        Self(self.0.set_band_permutable(permutable))
    }

    pub fn set_member_coincident(self, position: usize, coincident: bool) -> Self {
        Self(self.0.set_band_member_coincident(position, coincident))
    }
}

pub enum ScheduleNodeView<'a, S: TupleSpec = Dyn> {
    Band(BandNodeRef<'a, S>),
    Context(ScheduleNodeRef<'a, S>),
    Domain(ScheduleNodeRef<'a, S>),
    Expansion(ScheduleNodeRef<'a, S>),
    Extension(ScheduleNodeRef<'a, S>),
    Filter(ScheduleNodeRef<'a, S>),
    Leaf(ScheduleNodeRef<'a, S>),
    Guard(ScheduleNodeRef<'a, S>),
    Mark(ScheduleNodeRef<'a, S>),
    Sequence(ScheduleNodeRef<'a, S>),
    Set(ScheduleNodeRef<'a, S>),
}

pub enum ScheduleNodeOwned<S: TupleSpec = Dyn> {
    Band(BandNode<S>),
    Context(ScheduleNode<S>),
    Domain(ScheduleNode<S>),
    Expansion(ScheduleNode<S>),
    Extension(ScheduleNode<S>),
    Filter(ScheduleNode<S>),
    Leaf(ScheduleNode<S>),
    Guard(ScheduleNode<S>),
    Mark(ScheduleNode<S>),
    Sequence(ScheduleNode<S>),
    Set(ScheduleNode<S>),
}

impl<S: TupleSpec> ScheduleNode<S> {
    pub fn kind(&self) -> ScheduleNodeKind {
        self.current().kind
    }

    pub fn view(&self) -> ScheduleNodeView<'_, S> {
        match self.kind() {
            ScheduleNodeKind::Band => ScheduleNodeView::Band(BandNodeRef(self)),
            ScheduleNodeKind::Context => ScheduleNodeView::Context(ScheduleNodeRef(self)),
            ScheduleNodeKind::Domain => ScheduleNodeView::Domain(ScheduleNodeRef(self)),
            ScheduleNodeKind::Expansion => ScheduleNodeView::Expansion(ScheduleNodeRef(self)),
            ScheduleNodeKind::Extension => ScheduleNodeView::Extension(ScheduleNodeRef(self)),
            ScheduleNodeKind::Filter => ScheduleNodeView::Filter(ScheduleNodeRef(self)),
            ScheduleNodeKind::Leaf => ScheduleNodeView::Leaf(ScheduleNodeRef(self)),
            ScheduleNodeKind::Guard => ScheduleNodeView::Guard(ScheduleNodeRef(self)),
            ScheduleNodeKind::Mark => ScheduleNodeView::Mark(ScheduleNodeRef(self)),
            ScheduleNodeKind::Sequence => ScheduleNodeView::Sequence(ScheduleNodeRef(self)),
            ScheduleNodeKind::Set => ScheduleNodeView::Set(ScheduleNodeRef(self)),
        }
    }

    pub fn into_kind(self) -> ScheduleNodeOwned<S> {
        match self.kind() {
            ScheduleNodeKind::Band => ScheduleNodeOwned::Band(BandNode(self)),
            ScheduleNodeKind::Context => ScheduleNodeOwned::Context(self),
            ScheduleNodeKind::Domain => ScheduleNodeOwned::Domain(self),
            ScheduleNodeKind::Expansion => ScheduleNodeOwned::Expansion(self),
            ScheduleNodeKind::Extension => ScheduleNodeOwned::Extension(self),
            ScheduleNodeKind::Filter => ScheduleNodeOwned::Filter(self),
            ScheduleNodeKind::Leaf => ScheduleNodeOwned::Leaf(self),
            ScheduleNodeKind::Guard => ScheduleNodeOwned::Guard(self),
            ScheduleNodeKind::Mark => ScheduleNodeOwned::Mark(self),
            ScheduleNodeKind::Sequence => ScheduleNodeOwned::Sequence(self),
            ScheduleNodeKind::Set => ScheduleNodeOwned::Set(self),
        }
    }

    pub fn as_band(&self) -> Option<BandNodeRef<'_, S>> {
        (self.kind() == ScheduleNodeKind::Band).then_some(BandNodeRef(self))
    }

    pub fn try_into_band(
        self,
    ) -> Result<BandNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>> {
        let actual = self.kind();
        if actual == ScheduleNodeKind::Band {
            Ok(BandNode(self))
        } else {
            Err(KindDowncastError {
                value: self,
                expected: ScheduleNodeKind::Band,
                actual,
            })
        }
    }

    pub fn tree_depth(&self) -> usize {
        self.path.len()
    }

    pub fn schedule_depth(&self) -> usize {
        let mut depth = 0;
        let mut node = &*self.schedule.root;
        for &position in &self.path {
            if let NodePayload::Band(band) = &node.payload {
                depth += band.members.len();
            }
            node = &node.children[position];
        }
        depth
    }

    pub fn has_parent(&self) -> bool {
        !self.path.is_empty()
    }

    pub fn has_children(&self) -> bool {
        !self.current().children.is_empty()
    }

    pub fn child_count(&self) -> usize {
        self.current().children.len()
    }

    pub fn child_position(&self) -> Option<usize> {
        self.path.last().copied()
    }

    pub fn root(mut self) -> Self {
        self.path.clear();
        self
    }

    pub fn parent(mut self) -> Self {
        assert!(
            self.path.pop().is_some(),
            "root schedule node has no parent"
        );
        self
    }

    pub fn ancestor(mut self, generations: usize) -> Self {
        assert!(
            generations <= self.path.len(),
            "schedule ancestor out of bounds"
        );
        self.path.truncate(self.path.len() - generations);
        self
    }

    pub fn child(mut self, position: usize) -> Self {
        assert!(
            position < self.current().children.len(),
            "schedule child out of bounds"
        );
        self.path.push(position);
        self
    }

    pub fn first_child(self) -> Self {
        self.child(0)
    }

    pub fn previous_sibling(mut self) -> Self {
        let position = self.path.last_mut().expect("root has no siblings");
        assert!(*position > 0, "schedule node has no previous sibling");
        *position -= 1;
        self
    }

    pub fn next_sibling(mut self) -> Self {
        let current = *self.path.last().expect("root has no siblings");
        let parent = self.clone().parent();
        assert!(
            current + 1 < parent.child_count(),
            "schedule node has no next sibling"
        );
        *self.path.last_mut().unwrap() += 1;
        self
    }

    pub fn schedule(&self) -> Schedule<S> {
        self.schedule.clone()
    }

    pub fn domain(&self) -> UnionSet<S> {
        self.schedule.domain()
    }

    pub fn filter(&self) -> Option<UnionSet<S>> {
        match &self.current().payload {
            NodePayload::Filter(filter) => Some(filter.clone()),
            _ => None,
        }
    }

    pub fn mark(&self) -> Option<Id> {
        match &self.current().payload {
            NodePayload::Mark(mark) => Some(mark.clone()),
            _ => None,
        }
    }

    pub fn context(&self) -> Option<Set<Dyn>> {
        match &self.current().payload {
            NodePayload::Context(context) => Some(context.clone()),
            _ => None,
        }
    }

    pub fn guard(&self) -> Option<Set<Dyn>> {
        match &self.current().payload {
            NodePayload::Guard(guard) => Some(guard.clone()),
            _ => None,
        }
    }

    pub fn band_members(&self) -> usize {
        self.band().members.len()
    }

    pub fn band_permutable(&self) -> bool {
        self.band().permutable
    }

    pub fn band_member_coincident(&self, position: usize) -> bool {
        *self
            .band()
            .coincident
            .get(position)
            .expect("band member out of bounds")
    }

    pub fn set_band_permutable(self, permutable: bool) -> Self {
        self.update_band(|band| band.permutable = permutable)
    }

    pub fn set_band_member_coincident(self, position: usize, coincident: bool) -> Self {
        self.update_band(|band| {
            *band
                .coincident
                .get_mut(position)
                .expect("band member out of bounds") = coincident;
        })
    }

    pub fn tile(self, sizes: MultiVal<Dyn>) -> Self {
        self.update_band(|band| {
            assert_eq!(
                band.members.len(),
                sizes.len(),
                "tile size count does not match band"
            );
            band.tile_sizes = Some(
                sizes
                    .iter()
                    .map(|value| {
                        let size = value
                            .as_integer()
                            .expect("tile sizes must be finite integers");
                        assert!(size > 0, "tile sizes must be positive");
                        size
                    })
                    .collect(),
            );
        })
    }

    pub fn split(self, position: usize) -> Self {
        let band = self.band().clone();
        assert!(
            position > 0 && position < band.members.len(),
            "band split out of bounds"
        );
        let outer = BandData {
            members: band.members[..position].to_vec(),
            permutable: band.permutable,
            coincident: band.coincident[..position].to_vec(),
            tile_sizes: band
                .tile_sizes
                .as_ref()
                .map(|sizes| sizes[..position].to_vec()),
        };
        let inner = BandData {
            members: band.members[position..].to_vec(),
            permutable: band.permutable,
            coincident: band.coincident[position..].to_vec(),
            tile_sizes: band
                .tile_sizes
                .as_ref()
                .map(|sizes| sizes[position..].to_vec()),
        };
        let children = self.current().children.clone();
        self.replace_current(TreeNode {
            kind: ScheduleNodeKind::Band,
            payload: NodePayload::Band(outer),
            children: vec![Rc::new(TreeNode {
                kind: ScheduleNodeKind::Band,
                payload: NodePayload::Band(inner),
                children,
            })],
        })
    }

    pub fn insert_filter(self, filter: UnionSet<S>) -> Self {
        self.schedule.ctx.assert_same(filter.ctx());
        self.wrap_current(ScheduleNodeKind::Filter, NodePayload::Filter(filter))
    }

    pub fn insert_context(self, context: Set<Dyn>) -> Self {
        self.schedule.ctx.assert_same(context.ctx());
        self.wrap_current(ScheduleNodeKind::Context, NodePayload::Context(context))
    }

    pub fn insert_guard(self, guard: Set<Dyn>) -> Self {
        self.schedule.ctx.assert_same(guard.ctx());
        self.wrap_current(ScheduleNodeKind::Guard, NodePayload::Guard(guard))
    }

    pub fn insert_mark(self, mark: Id) -> Self {
        self.schedule.ctx.assert_same(mark.ctx());
        self.wrap_current(ScheduleNodeKind::Mark, NodePayload::Mark(mark))
    }

    pub fn insert_partial_schedule<R: TupleSpec>(self, partial: MultiUnionPwAff<S, R>) -> Self {
        self.schedule.ctx.assert_same(partial.ctx());
        let members = partial.len();
        self.wrap_current(
            ScheduleNodeKind::Band,
            NodePayload::Band(BandData {
                members: (0..members).collect(),
                permutable: false,
                coincident: vec![false; members],
                tile_sizes: None,
            }),
        )
    }

    pub fn cut(self) -> Self {
        let current = self.current().clone();
        self.replace_current(TreeNode {
            kind: current.kind,
            payload: current.payload,
            children: vec![Rc::new(TreeNode::leaf())],
        })
    }

    pub fn delete(self) -> Self {
        let replacement = self
            .current()
            .children
            .first()
            .expect("leaf schedule node cannot be deleted")
            .as_ref()
            .clone();
        self.replace_current(replacement)
    }

    pub fn descendants(&self) -> impl Iterator<Item = ScheduleNode<S>> {
        let mut paths = Vec::new();
        collect_descendants(self.current(), &self.path, &mut paths);
        let schedule = self.schedule.clone();
        paths.into_iter().map(move |path| ScheduleNode {
            schedule: schedule.clone(),
            path,
        })
    }

    fn current(&self) -> &TreeNode<S> {
        node_at(&self.schedule.root, &self.path)
    }

    fn band(&self) -> &BandData {
        match &self.current().payload {
            NodePayload::Band(band) => band,
            _ => panic!("schedule node is not a band"),
        }
    }

    fn update_band(mut self, update: impl FnOnce(&mut BandData)) -> Self {
        let mut current = self.current().clone();
        let NodePayload::Band(band) = &mut current.payload else {
            panic!("schedule node is not a band");
        };
        update(band);
        self.schedule.root = replace_at(&self.schedule.root, &self.path, Rc::new(current));
        self
    }

    fn wrap_current(self, kind: ScheduleNodeKind, payload: NodePayload<S>) -> Self {
        let child = Rc::new(self.current().clone());
        self.replace_current(TreeNode {
            kind,
            payload,
            children: vec![child],
        })
    }

    fn replace_current(mut self, replacement: TreeNode<S>) -> Self {
        self.schedule.root = replace_at(&self.schedule.root, &self.path, Rc::new(replacement));
        self
    }
}

fn schedule_map<S: TupleSpec>(domain: &UnionSet<S>, ranks: &[Integer]) -> UnionMap<S, Dyn> {
    let schedule_arity = domain
        .cores
        .iter()
        .map(|core| core.tuple.arity())
        .max()
        .unwrap_or(0)
        + 1;
    let cores = domain
        .cores
        .iter()
        .zip(ranks)
        .map(|(set, rank)| {
            let range = TupleShape::Flat {
                name: None,
                arity: schedule_arity,
            };
            let space = map_space(domain.ctx(), &set.params, &set.tuple, &range);
            let visible_map = (0..set.params.len() + set.tuple.arity()).collect::<Vec<_>>();
            let mut relation = set
                .relation
                .clone()
                .remap_visible(space.clone(), &visible_map);
            let mut rank_equality = vec![Integer::from(0); 1 + space.total_dim()];
            rank_equality[0] = -rank.clone();
            rank_equality[1 + set.params.len() + set.tuple.arity()] = Integer::from(1);
            relation = relation.add_equality(rank_equality);
            for index in 0..schedule_arity - 1 {
                let mut equality = vec![Integer::from(0); 1 + space.total_dim()];
                equality[1 + set.params.len() + set.tuple.arity() + index + 1] = Integer::from(1);
                if index < set.tuple.arity() {
                    equality[1 + set.params.len() + index] = Integer::from(-1);
                }
                relation = relation.add_equality(equality);
            }
            MapCore {
                params: set.params.clone(),
                domain: set.tuple.clone(),
                range,
                relation,
            }
        })
        .collect();
    UnionMap::from_cores(domain.ctx().clone(), cores)
}

fn node_at<'a, S: TupleSpec>(root: &'a TreeNode<S>, path: &[usize]) -> &'a TreeNode<S> {
    path.iter().fold(root, |node, &position| {
        node.children
            .get(position)
            .expect("invalid schedule node cursor")
    })
}

fn replace_at<S: TupleSpec>(
    root: &Rc<TreeNode<S>>,
    path: &[usize],
    replacement: Rc<TreeNode<S>>,
) -> Rc<TreeNode<S>> {
    let Some((&position, rest)) = path.split_first() else {
        return replacement;
    };
    let mut node = root.as_ref().clone();
    node.children[position] = replace_at(&node.children[position], rest, replacement);
    Rc::new(node)
}

fn collect_descendants<S: TupleSpec>(
    node: &TreeNode<S>,
    path: &[usize],
    output: &mut Vec<Vec<usize>>,
) {
    for (position, child) in node.children.iter().enumerate() {
        let mut child_path = path.to_vec();
        child_path.push(position);
        output.push(child_path.clone());
        collect_descendants(child, &child_path, output);
    }
}

fn plan_tree_node<S: TupleSpec>(plan: &PlanTree, domain: &UnionSet<S>) -> TreeNode<S> {
    match plan {
        PlanTree::Band {
            members,
            permutable,
            coincident,
            child,
        } => TreeNode {
            kind: ScheduleNodeKind::Band,
            payload: NodePayload::Band(BandData {
                members: members.clone(),
                permutable: *permutable,
                coincident: coincident.clone(),
                tile_sizes: None,
            }),
            children: vec![Rc::new(plan_tree_node(child, domain))],
        },
        PlanTree::Sequence(children) => TreeNode {
            kind: ScheduleNodeKind::Sequence,
            payload: NodePayload::None,
            children: children
                .iter()
                .map(|child| Rc::new(plan_tree_node(child, domain)))
                .collect(),
        },
        PlanTree::Set(children) => TreeNode {
            kind: ScheduleNodeKind::Set,
            payload: NodePayload::None,
            children: children
                .iter()
                .map(|child| Rc::new(plan_tree_node(child, domain)))
                .collect(),
        },
        PlanTree::Filter { tuples, child } => {
            if tuples.len() == domain.cores.len() {
                return plan_tree_node(child, domain);
            }
            let filter = UnionSet {
                ctx: domain.ctx.clone(),
                cores: Rc::new(
                    tuples
                        .iter()
                        .map(|&index| domain.cores[index].clone())
                        .collect(),
                ),
                marker: PhantomData,
            };
            TreeNode {
                kind: ScheduleNodeKind::Filter,
                payload: NodePayload::Filter(filter),
                children: vec![Rc::new(plan_tree_node(child, domain))],
            }
        }
        PlanTree::Leaf => TreeNode::leaf(),
    }
}

fn format_tree<S: TupleSpec>(
    node: &TreeNode<S>,
    formatter: &mut fmt::Formatter<'_>,
    indentation: usize,
) -> fmt::Result {
    let prefix = "  ".repeat(indentation);
    writeln!(formatter, "{prefix}{:?}", node.kind)?;
    for child in &node.children {
        format_tree(child, formatter, indentation + 1)?;
    }
    Ok(())
}

fn serialize_schedule_node<S: TupleSpec>(
    node: &TreeNode<S>,
    schedule: &UnionMap<S, Dyn>,
    indentation: usize,
    list_item: bool,
    output: &mut String,
) {
    let prefix = "  ".repeat(indentation);
    let item = if list_item { "- " } else { "" };
    match (&node.kind, &node.payload) {
        (ScheduleNodeKind::Band, NodePayload::Band(band)) => {
            let partial = format_partial_schedule(schedule, &band.members);
            output.push_str(&format!(
                "{prefix}{item}schedule: \"{}\"\n",
                yaml_escape(&partial)
            ));
            output.push_str(&format!(
                "{prefix}{}permutable: {}\n",
                if list_item { "  " } else { "" },
                usize::from(band.permutable)
            ));
            let coincident = band
                .coincident
                .iter()
                .map(|value| usize::from(*value).to_string())
                .collect::<Vec<_>>()
                .join(", ");
            output.push_str(&format!(
                "{prefix}{}coincident: [ {coincident} ]\n",
                if list_item { "  " } else { "" },
            ));
            if let Some(child) = node.children.first() {
                if child.kind != ScheduleNodeKind::Leaf {
                    output.push_str(&format!(
                        "{prefix}{}child:\n",
                        if list_item { "  " } else { "" },
                    ));
                    serialize_schedule_node(child, schedule, indentation + 1, false, output);
                }
            }
        }
        (ScheduleNodeKind::Filter, NodePayload::Filter(filter)) => {
            output.push_str(&format!(
                "{prefix}{item}filter: \"{}\"\n",
                yaml_escape(&filter.to_string())
            ));
            if let Some(child) = node.children.first() {
                if child.kind != ScheduleNodeKind::Leaf {
                    output.push_str(&format!(
                        "{prefix}{}child:\n",
                        if list_item { "  " } else { "" },
                    ));
                    serialize_schedule_node(child, schedule, indentation + 1, false, output);
                }
            }
        }
        (ScheduleNodeKind::Sequence, _) | (ScheduleNodeKind::Set, _) => {
            let key = if node.kind == ScheduleNodeKind::Sequence {
                "sequence"
            } else {
                "set"
            };
            output.push_str(&format!("{prefix}{item}{key}:\n"));
            for child in &node.children {
                serialize_schedule_node(child, schedule, indentation, true, output);
            }
        }
        (ScheduleNodeKind::Context, NodePayload::Context(context)) => {
            output.push_str(&format!(
                "{prefix}{item}context: \"{}\"\n",
                yaml_escape(&context.to_string())
            ));
        }
        (ScheduleNodeKind::Guard, NodePayload::Guard(guard)) => {
            output.push_str(&format!(
                "{prefix}{item}guard: \"{}\"\n",
                yaml_escape(&guard.to_string())
            ));
        }
        (ScheduleNodeKind::Mark, NodePayload::Mark(mark)) => {
            output.push_str(&format!("{prefix}{item}mark: \"{}\"\n", mark.name()));
        }
        (ScheduleNodeKind::Leaf, _) => {}
        _ => {}
    }
}

fn format_partial_schedule<S: TupleSpec>(schedule: &UnionMap<S, Dyn>, members: &[usize]) -> String {
    let components = members
        .iter()
        .map(|&member| format_schedule_component(schedule, member))
        .collect::<Vec<_>>()
        .join(", ");
    let params = schedule
        .cores
        .first()
        .map_or(&[][..], |core| core.params.as_slice());
    if params.is_empty() {
        format!("[{components}]")
    } else {
        format!("[{}] -> [{components}]", params.join(", "))
    }
}

fn format_schedule_component<S: TupleSpec>(schedule: &UnionMap<S, Dyn>, member: usize) -> String {
    let pieces = schedule
        .cores
        .iter()
        .filter_map(|core| {
            let names = core
                .params
                .iter()
                .cloned()
                .chain((0..core.domain.arity()).map(input_var))
                .chain((0..core.range.arity()).map(output_var))
                .collect::<Vec<_>>();
            let expression = core.relation.solved_output_expression(member, &names)?;
            let replacements = (0..core.domain.arity())
                .map(|index| (input_var(index), ParsedExpr::var(format!("i{index}"))))
                .collect::<std::collections::BTreeMap<_, _>>();
            let expression = expression.substitute(&replacements);
            let mut offset = 0;
            let domain = core.domain.format("i", &mut offset);
            Some(format!("{domain} -> [({expression})]"))
        })
        .collect::<Vec<_>>()
        .join("; ");
    format!("{{ {pieces} }}")
}

fn yaml_escape(value: &str) -> String {
    value.replace('\\', "\\\\").replace('"', "\\\"")
}
