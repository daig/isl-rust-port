//! Optional declare-style construction and batch-configuration sugar.
//!
//! These types are thin façades over the existing constructor and setter APIs.
//! Observationally, every [`Context::declare`] / `apply` path is equivalent to the
//! documented chain of imperative operations it expands to.
//!
//! Rust does not allow true method overloading against existing multi-argument
//! factories such as [`Context::set_space`], so construction sugar enters through
//! [`Context::declare`]. Batch updates on existing values use `apply`.

use crate::ast_model::{AstBuild, AstForOwned, AstIfOwned, AstMarkOwned, AstNode, AstPrintOptions};
use crate::context::{Context, ContextOptions};
use crate::flow_model::UnionAccessInfo;
use crate::id::Id;
use crate::relation::{BasicMap, BasicSet, Point};
use crate::schedule::{AstLoopType, BandNode, Schedule, ScheduleConstraints};
use crate::space::{MapSpace, SetDim, SetSpace, Space, SpaceDim, SpaceTuple};
use crate::storage::{IntMat, IntVec};
use crate::tuple::{Dyn, TupleSpec};
use crate::val::IntoVal;
use crate::{Set, UnionMap, UnionSet};
use core::marker::PhantomData;

/// Builds a value from a declare-style description in a context.
pub trait Declare<'id> {
    type Output;
    fn declare(self, ctx: &Context<'id>) -> Self::Output;
}

impl<'id> Context<'id> {
    /// Construct a value from a [`Declare`] description.
    ///
    /// Additive entry point for declare-style sugar that would otherwise collide with
    /// existing multi-argument factories such as [`Context::set_space`].
    #[must_use]
    pub fn declare<D: Declare<'id>>(&self, decl: D) -> D::Output {
        decl.declare(self)
    }
}

// -------------------------------------------------------------------------------------------------
// Context options
// -------------------------------------------------------------------------------------------------

/// Declare-style [`ContextOptions`] configuration.
#[derive(Clone, Copy, Debug, Default)]
pub struct ContextOptionsDecl {
    pub schedule_serialize_sccs: Option<bool>,
    pub ast_build_atomic_upper_bound: Option<bool>,
}

impl ContextOptionsDecl {
    #[must_use]
    pub fn apply(self, mut options: ContextOptions) -> ContextOptions {
        if let Some(value) = self.schedule_serialize_sccs {
            options = options.with_schedule_serialize_sccs(value);
        }
        if let Some(value) = self.ast_build_atomic_upper_bound {
            options = options.with_ast_build_atomic_upper_bound(value);
        }
        options
    }
}

impl Declare<'_> for ContextOptionsDecl {
    type Output = ContextOptions;

    fn declare(self, _ctx: &Context<'_>) -> Self::Output {
        self.apply(ContextOptions::default())
    }
}

impl ContextOptions {
    /// Apply declare-style option overrides.
    #[must_use]
    pub fn apply(self, decl: ContextOptionsDecl) -> Self {
        decl.apply(self)
    }
}

// -------------------------------------------------------------------------------------------------
// Spaces
// -------------------------------------------------------------------------------------------------

/// Optional name-or-id label used by space declarations.
#[derive(Clone, Debug)]
pub enum LabelDecl<'id, 'a> {
    Anonymous,
    Name(&'a str),
    Id(Id<'id>),
}

impl<'id, 'a> LabelDecl<'id, 'a> {
    fn apply_dim(self, space: Space<'id>, dimension: SpaceDim, position: usize) -> Space<'id> {
        match self {
            Self::Anonymous => space,
            Self::Name(name) => space.set_dim_name(dimension, position, name),
            Self::Id(id) => space.set_dim_id(dimension, position, id),
        }
    }

    fn apply_tuple(self, space: Space<'id>, tuple: SpaceTuple) -> Space<'id> {
        match self {
            Self::Anonymous => space,
            Self::Name(name) => space.set_tuple_name(tuple, name),
            Self::Id(id) => space.set_tuple_id(tuple, id),
        }
    }
}

impl<'id, 'a> From<&'a str> for LabelDecl<'id, 'a> {
    fn from(value: &'a str) -> Self {
        Self::Name(value)
    }
}

impl<'id, 'a> From<&'a String> for LabelDecl<'id, 'a> {
    fn from(value: &'a String) -> Self {
        Self::Name(value.as_str())
    }
}

impl<'id, 'a> From<Id<'id>> for LabelDecl<'id, 'a> {
    fn from(value: Id<'id>) -> Self {
        Self::Id(value)
    }
}

impl<'id, 'a> From<&'a Id<'id>> for LabelDecl<'id, 'a> {
    fn from(value: &'a Id<'id>) -> Self {
        Self::Id(value.clone())
    }
}

impl<'id, 'a> From<Option<&'a str>> for LabelDecl<'id, 'a> {
    fn from(value: Option<&'a str>) -> Self {
        value.map_or(Self::Anonymous, Self::Name)
    }
}

/// Parameter-only space declaration.
///
/// Lowers to [`Context::params_space`] plus optional dim label setters.
#[derive(Clone, Debug)]
pub struct ParamsSpaceDecl<'id, 'a> {
    pub params: &'a [LabelDecl<'id, 'a>],
}

impl<'id, 'a> Declare<'id> for ParamsSpaceDecl<'id, 'a> {
    type Output = Space<'id>;

    fn declare(self, ctx: &Context<'id>) -> Self::Output {
        let mut space = ctx.params_space(self.params.len());
        for (position, label) in self.params.iter().cloned().enumerate() {
            space = label.apply_dim(space, SpaceDim::Param, position);
        }
        space
    }
}

/// Set-shaped space declaration.
///
/// Lowers to [`Context::set_space`] followed by the obvious tuple/dim label setters.
#[derive(Clone, Debug)]
pub struct SetSpaceDecl<'id, 'a> {
    pub params: &'a [LabelDecl<'id, 'a>],
    pub tuple: LabelDecl<'id, 'a>,
    pub dims: &'a [LabelDecl<'id, 'a>],
}

impl<'id, 'a> SetSpaceDecl<'id, 'a> {
    #[must_use]
    pub fn new(params: &'a [LabelDecl<'id, 'a>], dims: &'a [LabelDecl<'id, 'a>]) -> Self {
        Self {
            params,
            tuple: LabelDecl::Anonymous,
            dims,
        }
    }
}

impl<'id, 'a> Declare<'id> for SetSpaceDecl<'id, 'a> {
    type Output = Space<'id>;

    fn declare(self, ctx: &Context<'id>) -> Self::Output {
        let mut space = ctx.set_space(self.params.len(), self.dims.len());
        for (position, label) in self.params.iter().cloned().enumerate() {
            space = label.apply_dim(space, SpaceDim::Param, position);
        }
        space = self.tuple.apply_tuple(space, SpaceTuple::Set);
        for (position, label) in self.dims.iter().cloned().enumerate() {
            space = label.apply_dim(space, SpaceDim::Set, position);
        }
        space
    }
}

/// Map-shaped space declaration.
#[derive(Clone, Debug)]
pub struct MapSpaceDecl<'id, 'a> {
    pub params: &'a [LabelDecl<'id, 'a>],
    pub in_tuple: LabelDecl<'id, 'a>,
    pub in_dims: &'a [LabelDecl<'id, 'a>],
    pub out_tuple: LabelDecl<'id, 'a>,
    pub out_dims: &'a [LabelDecl<'id, 'a>],
}

impl<'id, 'a> MapSpaceDecl<'id, 'a> {
    #[must_use]
    pub fn new(
        params: &'a [LabelDecl<'id, 'a>],
        in_dims: &'a [LabelDecl<'id, 'a>],
        out_dims: &'a [LabelDecl<'id, 'a>],
    ) -> Self {
        Self {
            params,
            in_tuple: LabelDecl::Anonymous,
            in_dims,
            out_tuple: LabelDecl::Anonymous,
            out_dims,
        }
    }
}

impl<'id, 'a> Declare<'id> for MapSpaceDecl<'id, 'a> {
    type Output = Space<'id>;

    fn declare(self, ctx: &Context<'id>) -> Self::Output {
        let mut space = ctx.map_space(self.params.len(), self.in_dims.len(), self.out_dims.len());
        for (position, label) in self.params.iter().cloned().enumerate() {
            space = label.apply_dim(space, SpaceDim::Param, position);
        }
        space = self.in_tuple.apply_tuple(space, SpaceTuple::In);
        for (position, label) in self.in_dims.iter().cloned().enumerate() {
            space = label.apply_dim(space, SpaceDim::In, position);
        }
        space = self.out_tuple.apply_tuple(space, SpaceTuple::Out);
        for (position, label) in self.out_dims.iter().cloned().enumerate() {
            space = label.apply_dim(space, SpaceDim::Out, position);
        }
        space
    }
}

/// Metadata-only declaration applied to an existing [`Space`].
///
/// Arity is taken from the receiver; non-empty label slices must match exactly.
#[derive(Clone, Debug)]
pub struct SpaceLabelsDecl<'id, 'a> {
    pub params: &'a [LabelDecl<'id, 'a>],
    pub set_tuple: Option<LabelDecl<'id, 'a>>,
    pub set_dims: &'a [LabelDecl<'id, 'a>],
    pub in_tuple: Option<LabelDecl<'id, 'a>>,
    pub in_dims: &'a [LabelDecl<'id, 'a>],
    pub out_tuple: Option<LabelDecl<'id, 'a>>,
    pub out_dims: &'a [LabelDecl<'id, 'a>],
    pub nested_set: Option<Space<'id>>,
    pub nested_in: Option<Space<'id>>,
    pub nested_out: Option<Space<'id>>,
}

impl Default for SpaceLabelsDecl<'_, '_> {
    fn default() -> Self {
        Self {
            params: &[],
            set_tuple: None,
            set_dims: &[],
            in_tuple: None,
            in_dims: &[],
            out_tuple: None,
            out_dims: &[],
            nested_set: None,
            nested_in: None,
            nested_out: None,
        }
    }
}

impl<'id> Space<'id> {
    /// Apply declare-style label / nested-tuple updates.
    ///
    /// # Panics
    ///
    /// Panics if a non-empty label slice has the wrong length for this space, or if a
    /// nested assignment targets a missing or incompatible tuple.
    #[must_use]
    #[track_caller]
    pub fn apply(self, decl: SpaceLabelsDecl<'id, '_>) -> Self {
        let mut space = self;
        if !decl.params.is_empty() {
            assert_eq!(
                decl.params.len(),
                space.n_param(),
                "parameter label count does not match space"
            );
            for (position, label) in decl.params.iter().cloned().enumerate() {
                space = label.apply_dim(space, SpaceDim::Param, position);
            }
        }
        if let Some(label) = decl.set_tuple {
            space = label.apply_tuple(space, SpaceTuple::Set);
        }
        if !decl.set_dims.is_empty() {
            let arity = space
                .dim(SpaceDim::Set)
                .expect("set dim labels require a set space");
            assert_eq!(
                decl.set_dims.len(),
                arity,
                "set dim label count does not match space"
            );
            for (position, label) in decl.set_dims.iter().cloned().enumerate() {
                space = label.apply_dim(space, SpaceDim::Set, position);
            }
        }
        if let Some(label) = decl.in_tuple {
            space = label.apply_tuple(space, SpaceTuple::In);
        }
        if !decl.in_dims.is_empty() {
            let arity = space
                .dim(SpaceDim::In)
                .expect("input dim labels require a map space");
            assert_eq!(
                decl.in_dims.len(),
                arity,
                "input dim label count does not match space"
            );
            for (position, label) in decl.in_dims.iter().cloned().enumerate() {
                space = label.apply_dim(space, SpaceDim::In, position);
            }
        }
        if let Some(label) = decl.out_tuple {
            space = label.apply_tuple(space, SpaceTuple::Out);
        }
        if !decl.out_dims.is_empty() {
            let arity = space
                .dim(SpaceDim::Out)
                .expect("output dim labels require a map space");
            assert_eq!(
                decl.out_dims.len(),
                arity,
                "output dim label count does not match space"
            );
            for (position, label) in decl.out_dims.iter().cloned().enumerate() {
                space = label.apply_dim(space, SpaceDim::Out, position);
            }
        }
        if let Some(nested) = decl.nested_set {
            space = space.set_nested(SpaceTuple::Set, nested);
        }
        if let Some(nested) = decl.nested_in {
            space = space.set_nested(SpaceTuple::In, nested);
        }
        if let Some(nested) = decl.nested_out {
            space = space.set_nested(SpaceTuple::Out, nested);
        }
        space
    }
}

impl<'id, S: TupleSpec> SetSpace<'id, S> {
    /// Apply declare-style labels to the underlying space, preserving the checked wrapper.
    #[must_use]
    #[track_caller]
    pub fn apply(self, decl: SpaceLabelsDecl<'id, '_>) -> Self {
        let space = self.into_space().apply(decl);
        SetSpace::try_from_space(space).expect("set space remains set-shaped after label apply")
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> MapSpace<'id, D, R> {
    /// Apply declare-style labels to the underlying space, preserving the checked wrapper.
    #[must_use]
    #[track_caller]
    pub fn apply(self, decl: SpaceLabelsDecl<'id, '_>) -> Self {
        let space = self.into_space().apply(decl);
        MapSpace::try_from_space(space).expect("map space remains map-shaped after label apply")
    }
}

// -------------------------------------------------------------------------------------------------
// Dense storage
// -------------------------------------------------------------------------------------------------

/// Batch updates for [`IntVec::set`].
#[derive(Clone, Debug)]
pub struct IntVecDecl<'a> {
    pub values: &'a [(usize, i64)],
}

impl<'id> IntVec<'id> {
    #[must_use]
    #[track_caller]
    pub fn apply(self, decl: IntVecDecl<'_>) -> Self {
        let mut vec = self;
        for &(position, value) in decl.values {
            vec = vec.set(position, value);
        }
        vec
    }
}

/// Batch updates for [`IntMat::set`].
#[derive(Clone, Debug)]
pub struct IntMatDecl<'a> {
    pub values: &'a [(usize, usize, i64)],
}

impl<'id> IntMat<'id> {
    #[must_use]
    #[track_caller]
    pub fn apply(self, decl: IntMatDecl<'_>) -> Self {
        let mut mat = self;
        for &(row, column, value) in decl.values {
            mat = mat.set(row, column, value);
        }
        mat
    }
}

// -------------------------------------------------------------------------------------------------
// Relations
// -------------------------------------------------------------------------------------------------

/// Declare-style flags for basic relations.
#[derive(Clone, Copy, Debug, Default)]
pub struct BasicRelationDecl {
    pub rational: Option<bool>,
}

impl<'id, S: TupleSpec> BasicSet<'id, S> {
    #[must_use]
    pub fn apply(self, decl: BasicRelationDecl) -> Self {
        match decl.rational {
            Some(rational) => self.set_rational(rational),
            None => self,
        }
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> BasicMap<'id, D, R> {
    #[must_use]
    pub fn apply(self, decl: BasicRelationDecl) -> Self {
        match decl.rational {
            Some(rational) => self.set_rational(rational),
            None => self,
        }
    }
}

/// One coordinate assignment for [`Point::set_coordinate`].
#[derive(Clone, Debug)]
pub struct PointCoordDecl<V> {
    pub dimension: SetDim,
    pub position: usize,
    pub value: V,
}

/// Batch coordinate updates for a [`Point`].
#[derive(Clone, Debug)]
pub struct PointDecl<'a, V> {
    pub coordinates: &'a [PointCoordDecl<V>],
}

impl<'id, S: TupleSpec> Point<'id, S> {
    #[must_use]
    #[track_caller]
    pub fn apply<V>(self, decl: PointDecl<'_, V>) -> Self
    where
        V: IntoVal<'id> + Clone,
    {
        let mut point = self;
        for coord in decl.coordinates {
            point = point.set_coordinate(coord.dimension, coord.position, coord.value.clone());
        }
        point
    }
}

// -------------------------------------------------------------------------------------------------
// Flow
// -------------------------------------------------------------------------------------------------

/// Batch configuration for [`UnionAccessInfo`] setters.
#[derive(Clone, Debug)]
pub struct UnionAccessInfoDecl<'id, S = Dyn, A = Dyn, T = Dyn> {
    pub must_source: Option<UnionMap<'id, S, A>>,
    pub may_source: Option<UnionMap<'id, S, A>>,
    pub kill: Option<UnionMap<'id, S, A>>,
    pub schedule: Option<Schedule<'id, S>>,
    pub schedule_map: Option<UnionMap<'id, S, T>>,
    _marker: PhantomData<fn() -> (S, A, T)>,
}

impl<'id, S: TupleSpec, A: TupleSpec, T: TupleSpec> Default for UnionAccessInfoDecl<'id, S, A, T> {
    fn default() -> Self {
        Self {
            must_source: None,
            may_source: None,
            kill: None,
            schedule: None,
            schedule_map: None,
            _marker: PhantomData,
        }
    }
}

impl<'id, S: TupleSpec, A: TupleSpec> UnionAccessInfo<'id, S, A> {
    /// Apply declare-style access-info field updates.
    ///
    /// If both `schedule` and `schedule_map` are set, `schedule` is applied first and
    /// `schedule_map` wins — matching sequential setter order.
    #[must_use]
    #[track_caller]
    pub fn apply<T: TupleSpec>(self, decl: UnionAccessInfoDecl<'id, S, A, T>) -> Self {
        let mut info = self;
        if let Some(relation) = decl.must_source {
            info = info.set_must_source(relation);
        }
        if let Some(relation) = decl.may_source {
            info = info.set_may_source(relation);
        }
        if let Some(relation) = decl.kill {
            info = info.set_kill(relation);
        }
        if let Some(schedule) = decl.schedule {
            info = info.set_schedule(schedule);
        }
        if let Some(schedule) = decl.schedule_map {
            info = info.set_schedule_map(schedule);
        }
        info
    }
}

// -------------------------------------------------------------------------------------------------
// Schedule constraints / band nodes
// -------------------------------------------------------------------------------------------------

/// Batch configuration for [`ScheduleConstraints`] setters.
#[derive(Clone, Debug)]
pub struct ScheduleConstraintsDecl<'id, S = Dyn> {
    pub context: Option<Set<'id, Dyn>>,
    pub validity: Option<UnionMap<'id, S, S>>,
    pub proximity: Option<UnionMap<'id, S, S>>,
    pub coincidence: Option<UnionMap<'id, S, S>>,
    pub condition: Option<UnionMap<'id, S, S>>,
    pub conditional_validity: Option<UnionMap<'id, S, S>>,
}

impl<'id, S: TupleSpec> Default for ScheduleConstraintsDecl<'id, S> {
    fn default() -> Self {
        Self {
            context: None,
            validity: None,
            proximity: None,
            coincidence: None,
            condition: None,
            conditional_validity: None,
        }
    }
}

impl<'id, S: TupleSpec> ScheduleConstraints<'id, S> {
    #[must_use]
    #[track_caller]
    pub fn apply(self, decl: ScheduleConstraintsDecl<'id, S>) -> Self {
        let mut constraints = self;
        if let Some(context) = decl.context {
            constraints = constraints.set_context(context);
        }
        if let Some(validity) = decl.validity {
            constraints = constraints.set_validity(validity);
        }
        if let Some(proximity) = decl.proximity {
            constraints = constraints.set_proximity(proximity);
        }
        if let Some(coincidence) = decl.coincidence {
            constraints = constraints.set_coincidence(coincidence);
        }
        if let Some(condition) = decl.condition {
            constraints = constraints.set_condition(condition);
        }
        if let Some(conditional_validity) = decl.conditional_validity {
            constraints = constraints.set_conditional_validity(conditional_validity);
        }
        constraints
    }
}

/// Per-member band options used by [`BandNodeDecl`].
#[derive(Clone, Copy, Debug)]
pub struct BandMemberDecl {
    pub position: usize,
    pub coincident: Option<bool>,
    pub ast_loop_type: Option<AstLoopType>,
    pub isolate_ast_loop_type: Option<AstLoopType>,
}

/// Batch configuration for [`BandNode`] setters.
#[derive(Clone, Debug)]
pub struct BandNodeDecl<'id, 'a, S = Dyn> {
    pub members: &'a [BandMemberDecl],
    pub permutable: Option<bool>,
    pub ast_build_options: Option<UnionSet<'id, Dyn>>,
    _marker: PhantomData<fn() -> S>,
}

impl<'id, S: TupleSpec> Default for BandNodeDecl<'id, '_, S> {
    fn default() -> Self {
        Self {
            members: &[],
            permutable: None,
            ast_build_options: None,
            _marker: PhantomData,
        }
    }
}

impl<'id, S: TupleSpec> BandNode<'id, S> {
    #[must_use]
    #[track_caller]
    pub fn apply(self, decl: BandNodeDecl<'id, '_, S>) -> Self {
        let mut node = self;
        for member in decl.members {
            if let Some(coincident) = member.coincident {
                node = node.set_member_coincident(member.position, coincident);
            }
            if let Some(loop_type) = member.ast_loop_type {
                node = node.set_member_ast_loop_type(member.position, loop_type);
            }
            if let Some(loop_type) = member.isolate_ast_loop_type {
                node = node.set_member_isolate_ast_loop_type(member.position, loop_type);
            }
        }
        if let Some(permutable) = decl.permutable {
            node = node.set_permutable(permutable);
        }
        if let Some(options) = decl.ast_build_options {
            node = node.set_ast_build_options(options);
        }
        node
    }
}

// -------------------------------------------------------------------------------------------------
// AST
// -------------------------------------------------------------------------------------------------

/// Batch configuration for [`AstBuild`] setters.
#[derive(Clone, Debug)]
pub struct AstBuildDecl<'id, I = core::iter::Empty<Id<'id>>> {
    pub options: Option<UnionMap<'id, Dyn, Dyn>>,
    pub iterators: Option<I>,
}

impl<'id, I> Default for AstBuildDecl<'id, I> {
    fn default() -> Self {
        Self {
            options: None,
            iterators: None,
        }
    }
}

impl<'id> AstBuild<'id> {
    #[must_use]
    #[track_caller]
    pub fn apply<I>(self, decl: AstBuildDecl<'id, I>) -> Self
    where
        I: IntoIterator<Item = Id<'id>>,
    {
        let mut build = self;
        if let Some(options) = decl.options {
            build = build.set_options(options);
        }
        if let Some(iterators) = decl.iterators {
            build = build.set_iterators(iterators);
        }
        build
    }
}

/// Batch configuration for [`AstPrintOptions`] setters.
#[derive(Clone, Copy, Debug, Default)]
pub struct AstPrintOptionsDecl {
    pub print_outermost_block: Option<bool>,
    pub print_macro_once: Option<bool>,
}

impl<'id> AstPrintOptions<'id> {
    #[must_use]
    pub fn apply(self, decl: AstPrintOptionsDecl) -> Self {
        let mut options = self;
        if let Some(enabled) = decl.print_outermost_block {
            options = options.set_print_outermost_block(enabled);
        }
        if let Some(enabled) = decl.print_macro_once {
            options = options.set_print_macro_once(enabled);
        }
        options
    }
}

/// Annotation update for [`AstNode::with_annotation`].
#[derive(Clone, Debug, Default)]
pub struct AstNodeDecl<'id> {
    /// `None` = leave unchanged; `Some(None)` = clear; `Some(Some(id))` = set.
    pub annotation: Option<Option<Id<'id>>>,
}

impl<'id> AstNode<'id> {
    #[must_use]
    pub fn apply(self, decl: AstNodeDecl<'id>) -> Self {
        match decl.annotation {
            Some(annotation) => self.with_annotation(annotation),
            None => self,
        }
    }
}

/// Else-branch update for [`AstIfOwned`].
#[derive(Clone, Debug, Default)]
pub struct AstIfDecl<'id> {
    /// `None` = leave unchanged; `Some(None)` = clear else; `Some(Some(node))` = set.
    pub else_node: Option<Option<AstNode<'id>>>,
}

impl<'id> AstIfOwned<'id> {
    #[must_use]
    pub fn apply(self, decl: AstIfDecl<'id>) -> Self {
        match decl.else_node {
            Some(else_node) => self.set_else(else_node),
            None => self,
        }
    }
}

/// Body update for [`AstForOwned`].
#[derive(Clone, Debug, Default)]
pub struct AstForDecl<'id> {
    pub body: Option<AstNode<'id>>,
}

impl<'id> AstForOwned<'id> {
    #[must_use]
    pub fn apply(self, decl: AstForDecl<'id>) -> Self {
        match decl.body {
            Some(body) => self.set_body(body),
            None => self,
        }
    }
}

/// Child update for [`AstMarkOwned`].
#[derive(Clone, Debug, Default)]
pub struct AstMarkDecl<'id> {
    pub node: Option<AstNode<'id>>,
}

impl<'id> AstMarkOwned<'id> {
    #[must_use]
    pub fn apply(self, decl: AstMarkDecl<'id>) -> Self {
        match decl.node {
            Some(node) => self.set_node(node),
            None => self,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        AstExpr, AstLoopType, AstNode, AstNodeKind, AstNodeView, BasicSet, LocalSpace,
        MultiUnionPwAff, ScheduleNodeView, SetSpace, UnionPwAff, UnionSet,
    };

    #[test]
    fn set_space_decl_matches_imperative_chain() {
        Context::with(|ctx| {
            let n = ctx.id("n");
            let decl = SetSpaceDecl {
                params: &[LabelDecl::from(&n)],
                tuple: LabelDecl::from("S"),
                dims: &[LabelDecl::from("i"), LabelDecl::from("j")],
            };
            let declared = ctx.declare(decl);
            let chained = ctx
                .set_space(1, 2)
                .set_dim_id(SpaceDim::Param, 0, n.clone())
                .set_tuple_name(SpaceTuple::Set, "S")
                .set_dim_name(SpaceDim::Set, 0, "i")
                .set_dim_name(SpaceDim::Set, 1, "j");
            assert_eq!(declared, chained);
            assert_eq!(declared.tuple_name(SpaceTuple::Set), Some("S"));
            assert_eq!(declared.dim_id(SpaceDim::Param, 0), Some(&n));
        });
    }

    #[test]
    fn map_and_params_decls_match_chains() {
        Context::with(|ctx| {
            let params = ctx.declare(ParamsSpaceDecl {
                params: &[LabelDecl::from("n"), LabelDecl::from("m")],
            });
            let expected = ctx
                .params_space(2)
                .set_dim_name(SpaceDim::Param, 0, "n")
                .set_dim_name(SpaceDim::Param, 1, "m");
            assert_eq!(params, expected);

            let map = ctx.declare(MapSpaceDecl {
                params: &[LabelDecl::from("n")],
                in_tuple: LabelDecl::from("S"),
                in_dims: &[LabelDecl::from("i")],
                out_tuple: LabelDecl::from("A"),
                out_dims: &[LabelDecl::from("a")],
            });
            let expected = ctx
                .map_space(1, 1, 1)
                .set_dim_name(SpaceDim::Param, 0, "n")
                .set_tuple_name(SpaceTuple::In, "S")
                .set_dim_name(SpaceDim::In, 0, "i")
                .set_tuple_name(SpaceTuple::Out, "A")
                .set_dim_name(SpaceDim::Out, 0, "a");
            assert_eq!(map, expected);
        });
    }

    #[test]
    fn apply_decls_cover_core_setter_families() {
        Context::with(|ctx| {
            let space = ctx.set_space(1, 2).apply(SpaceLabelsDecl {
                params: &[LabelDecl::from("n")],
                set_tuple: Some(LabelDecl::from("S")),
                set_dims: &[LabelDecl::from("i"), LabelDecl::from("j")],
                ..SpaceLabelsDecl::default()
            });
            assert_eq!(space.tuple_name(SpaceTuple::Set), Some("S"));

            let vec = ctx.int_vec_zero(3).apply(IntVecDecl {
                values: &[(0, 1), (2, 5)],
            });
            assert_eq!(vec.get(0).to_i64(), Some(1));
            assert_eq!(vec.get(2).to_i64(), Some(5));

            let mat = ctx.int_mat_zero(2, 2).apply(IntMatDecl {
                values: &[(0, 1, 7), (1, 0, 8)],
            });
            assert_eq!(mat.get(0, 1).to_i64(), Some(7));
            assert_eq!(mat.get(1, 0).to_i64(), Some(8));

            let basic = BasicSet::<Dyn>::from_local_space(LocalSpace::from_space(
                ctx.set_space(0, 1),
            ))
            .apply(BasicRelationDecl {
                rational: Some(true),
            });
            assert!(basic.is_rational());

            let checked = SetSpace::<Dyn>::try_from_space(ctx.set_space(0, 1)).unwrap();
            let point = Point::<Dyn>::new(checked, 1_i64, ctx.int_vec([0])).apply(PointDecl {
                coordinates: &[PointCoordDecl {
                    dimension: SetDim::Set,
                    position: 0,
                    value: 3_i64,
                }],
            });
            assert_eq!(point.coordinate(SetDim::Set, 0).to_i64(), Some(3));

            let domain = UnionSet::<Dyn>::empty(ctx.params_space(0)).add_set(Set::universe(
                SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap(),
            ));
            let sink = UnionMap::<Dyn, Dyn>::empty(ctx.params_space(0));
            let access = UnionAccessInfo::from_sink(sink).apply(UnionAccessInfoDecl::<
                _,
                _,
                Dyn,
            > {
                schedule: Some(Schedule::from_domain(domain.clone())),
                ..UnionAccessInfoDecl::default()
            });
            assert!(matches!(
                access.execution_order(),
                crate::ExecutionOrder::Schedule(_)
            ));

            let constraints =
                ScheduleConstraints::on_domain(domain).apply(ScheduleConstraintsDecl {
                    proximity: Some(UnionMap::empty(ctx.params_space(0))),
                    ..ScheduleConstraintsDecl::default()
                });
            assert!(constraints.proximity().is_empty());

            let print = ctx.ast_print_options().apply(AstPrintOptionsDecl {
                print_outermost_block: Some(false),
                print_macro_once: Some(true),
            });
            assert!(!print.print_outermost_block());
            assert!(print.print_macro_once());

            let build = AstBuild::from_context(Set::universe(
                SetSpace::try_from_space(ctx.set_space(0, 0)).unwrap(),
            ))
            .apply(AstBuildDecl {
                options: Some(UnionMap::empty(ctx.params_space(0))),
                iterators: None::<core::iter::Empty<Id>>,
            });
            let _ = build.ctx();

            let mark = ctx.id("mark");
            let node = ctx.ast_block(Vec::new()).apply(AstNodeDecl {
                annotation: Some(Some(mark.clone())),
            });
            assert_eq!(node.annotation(), Some(&mark));

            let opts = ContextOptions::default().apply(ContextOptionsDecl {
                schedule_serialize_sccs: Some(true),
                ast_build_atomic_upper_bound: Some(false),
            });
            let observed = Context::with_options(opts, |inner| {
                (
                    inner.schedule_serialize_sccs(),
                    inner.ast_build_atomic_upper_bound(),
                )
            });
            assert_eq!(observed, (true, false));

            let schedule = Schedule::<Dyn>::from_domain(UnionSet::<Dyn>::empty(ctx.params_space(0)));
            let range = SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap();
            let partial = MultiUnionPwAff::new(
                range,
                vec![UnionPwAff::empty(ctx.params_space(0))],
                None,
            );
            let band = schedule
                .root()
                .child(0)
                .insert_partial_schedule(partial)
                .apply(BandNodeDecl {
                    members: &[BandMemberDecl {
                        position: 0,
                        coincident: Some(true),
                        ast_loop_type: Some(AstLoopType::Atomic),
                        isolate_ast_loop_type: Some(AstLoopType::Unroll),
                    }],
                    permutable: Some(true),
                    ast_build_options: Some(UnionSet::empty(ctx.params_space(0))),
                    ..BandNodeDecl::default()
                });
            let ScheduleNodeView::Band(band_view) = band.as_node().view() else {
                panic!("expected band");
            };
            assert!(band_view.is_permutable());
            assert!(band_view.member_coincident(0));
            assert_eq!(band_view.member_ast_loop_type(0), AstLoopType::Atomic);
            assert_eq!(
                band_view.member_isolate_ast_loop_type(0),
                AstLoopType::Unroll
            );

            let user = AstNode::user(AstExpr::integer(ctx.val(0)));
            let if_node = AstNode::if_node(AstExpr::integer(ctx.val(1)), user.clone(), None)
                .try_into_if()
                .unwrap()
                .apply(AstIfDecl {
                    else_node: Some(Some(user.clone())),
                })
                .into_node();
            let AstNodeView::If(if_view) = if_node.view() else {
                panic!("expected if");
            };
            assert!(if_view.else_node().is_some());

            let for_node = AstNode::for_node(
                ctx.id("i"),
                AstExpr::integer(ctx.val(0)),
                AstExpr::integer(ctx.val(1)),
                AstExpr::integer(ctx.val(1)),
                user.clone(),
            )
            .try_into_for()
            .unwrap()
            .apply(AstForDecl {
                body: Some(ctx.ast_block(Vec::new())),
            })
            .into_node();
            let AstNodeView::For(for_view) = for_node.view() else {
                panic!("expected for");
            };
            assert_eq!(for_view.body().kind(), AstNodeKind::Block);

            let mark_node = AstNode::mark(ctx.id("M"), user)
                .try_into_mark()
                .unwrap()
                .apply(AstMarkDecl {
                    node: Some(ctx.ast_block(Vec::new())),
                })
                .into_node();
            let AstNodeView::Mark(mark_view) = mark_node.view() else {
                panic!("expected mark");
            };
            assert_eq!(mark_view.node().kind(), AstNodeKind::Block);
        });
    }
}
