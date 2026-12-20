use super::AstNode;
use crate::{
    Aff, AstLoopType, Context, Id, IslError, IslResult, LocalSpace, Map, MapSpace, MultiAff, PwAff,
    ScheduleNode, ScheduleNodeKind, Set, SetDim, SetSpace, Space, SpaceDim, SpaceTuple, StrideInfo,
    UnionMap,
};
use std::{fmt, rc::Rc};

#[derive(Clone, Debug)]
pub(super) struct AstBuildState {
    pub(super) context: Set,
    pub(super) generated: Set,
    pub(super) pending: Set,
    pub(super) options: UnionMap,
    pub(super) iterators: Vec<Id>,
    pub(super) depth: usize,
    pub(super) outer_pos: usize,
    pub(super) values: Option<MultiAff>,
    pub(super) internal_to_input: Option<MultiAff>,
    pub(super) stride: Option<StrideInfo>,
    pub(super) value: Option<PwAff>,
    pub(super) isolated: Option<Set>,
    pub(super) eliminated: Vec<bool>,
    pub(super) executed: Option<UnionMap>,
    pub(super) schedule_node: Option<ScheduleNode>,
    pub(super) loop_types: Vec<AstLoopType>,
    pub(super) callbacks: Callbacks,
}

/// Persistent AST-build state. The active schedule cursor belongs to the code generator.
///
/// ```compile_fail
/// use isl::{AstBuild, Context, Set, SetSpace};
/// let ctx = Context::new();
/// let build = AstBuild::from_context(Set::universe(SetSpace::anonymous(&ctx, 0, 0)));
/// let _ = build.set_schedule_node(None);
/// ```
#[derive(Clone, Debug)]
pub struct AstBuild(pub(super) Rc<AstBuildState>);

impl AstBuild {
    /// Creates build state with empty options and default outer iterators.
    ///
    /// # Panics
    ///
    /// Panics if the context set contains an unknown local division or is of another shape.
    #[must_use]
    #[track_caller]
    pub fn from_context(context: impl std::borrow::Borrow<Set>) -> Self {
        Self::try_from_context(context).expect("AST build context")
    }

    /// Creates a build with a universal parameter context.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation is interrupted.
    pub fn try_new(ctx: &Context) -> IslResult<Self> {
        Self::try_from_context(Set::universe(set_space(&ctx.params_space(0))?))
    }

    /// Creates a build with a universal parameter context.
    ///
    /// # Panics
    ///
    /// Panics if the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn new(ctx: &Context) -> Self {
        Self::try_new(ctx).expect("new AST build")
    }

    /// Creates a build and computes explicit representations of existential divisions.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid context or interruption.
    pub fn try_from_context(context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        let context = known_context(context)?;
        let iterators = default_iterators(&context)?;
        let depth = iterators.len();
        let options = UnionMap::empty(context.space().clone().params());
        let pending = Set::universe(context.set_space());
        Ok(Self(Rc::new(AstBuildState {
            generated: context.clone(),
            context,
            pending,
            options,
            iterators,
            depth,
            outer_pos: 0,
            values: None,
            internal_to_input: None,
            stride: None,
            value: None,
            isolated: None,
            eliminated: vec![false; depth],
            executed: None,
            schedule_node: None,
            loop_types: Vec::new(),
            callbacks: Callbacks::default(),
        })))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.context().ctx()
    }

    #[must_use]
    pub fn context(&self) -> &Set {
        &self.0.context
    }

    #[must_use]
    pub fn options(&self) -> &UnionMap {
        &self.0.options
    }

    #[must_use]
    pub fn iterators(&self) -> &[Id] {
        &self.0.iterators
    }

    /// Replaces the context and regenerates its outer iterator prefix.
    /// Retains the configured options and inner iterators.
    ///
    /// # Panics
    ///
    /// Panics if the context set contains an unknown local division or is of another shape.
    #[must_use]
    #[track_caller]
    pub fn set_context(mut self, context: impl std::borrow::Borrow<Set>) -> Self {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        let context = known_context(context).expect("AST build context");
        let mut iterators = default_iterators(&context).expect("AST build iterators");
        if let Some(node) = &self.0.schedule_node {
            validate_ast_build_schedule(&context, node);
        }
        let depth = iterators.len();
        iterators.extend_from_slice(&self.iterators()[self.0.depth..]);
        let pending = Set::universe(context.set_space());
        let inner = crate::cow::make_mut(&mut self.0);
        inner.depth = depth;
        inner.outer_pos = 0;
        inner.generated = context.clone();
        inner.pending = pending;
        inner.context = context;
        inner.values = None;
        inner.internal_to_input = None;
        inner.stride = None;
        inner.value = None;
        inner.isolated = None;
        inner.eliminated = vec![false; depth];
        inner.executed = None;
        inner.iterators = iterators;
        self
    }

    /// Replace the option maps used for code generation.
    ///
    /// # Panics
    ///
    /// Panics if the options belong to a different context.
    #[must_use]
    #[track_caller]
    pub fn set_options(mut self, options: impl std::borrow::Borrow<UnionMap>) -> Self {
        let options = options.borrow().clone();
        self.ctx().assert_same(options.ctx());
        crate::cow::make_mut(&mut self.0).options = options;
        self
    }

    /// Replaces the inner iterators while retaining the outer iterator prefix.
    ///
    /// # Panics
    ///
    /// Panics if an iterator belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn set_iterators(mut self, iterators: impl IntoIterator<Item = Id>) -> Self {
        let iterators: Vec<_> = iterators.into_iter().collect();
        for id in &iterators {
            self.ctx().assert_same(id.ctx());
        }
        let depth = self.0.depth;
        let inner = crate::cow::make_mut(&mut self.0);
        inner.iterators.truncate(depth);
        inner.iterators.extend(iterators);
        self
    }

    #[track_caller]
    pub(super) fn set_schedule_node(mut self, node: Option<ScheduleNode>) -> Self {
        if let Some(node) = &node {
            validate_ast_build_schedule(self.context(), node);
        }
        let state = crate::cow::make_mut(&mut self.0);
        state.loop_types = node.as_ref().map_or_else(Vec::new, |band| {
            (0..band.band_n_member())
                .map(|i| band.band_member_ast_loop_type(i))
                .collect()
        });
        state.schedule_node = node;
        self
    }
}

#[track_caller]
fn validate_ast_build_schedule(context: &Set, node: &ScheduleNode) {
    context.ctx().assert_same(node.ctx());
    assert_eq!(
        node.kind(),
        ScheduleNodeKind::Band,
        "AST build schedule node must be a band"
    );
    assert!(
        crate::relation::can_align(context.space(), node.schedule().parameter_space()),
        "AST build schedule node has incompatible parameters"
    );
}

fn known_context(context: Set) -> IslResult<Set> {
    context.ctx().check_tick()?;
    for basic in context.basic_sets() {
        let local = basic.local_space();
        if local.divs_known() {
            continue;
        }
        let first = local
            .layout()
            .range(crate::storage::CoeffCategory::Local, 1)
            .start;
        let mut used = vec![false; local.n_div()];
        for constraint in basic.constraints() {
            context.ctx().check_tick()?;
            let row = constraint.coefficients().into_values();
            for (used, coefficient) in used.iter_mut().zip(&row[first..]) {
                context.ctx().check_tick()?;
                *used |= !coefficient.is_zero();
            }
        }
        for i in (0..local.n_div()).rev() {
            context.ctx().check_tick()?;
            if !used[i] {
                if local.div_is_marked_unknown(i) {
                    return Err(unknown_division());
                }
                continue;
            }
            let row = local.divisions().row(i);
            for (used, coefficient) in used[..i].iter_mut().zip(&row[first + 1..]) {
                context.ctx().check_tick()?;
                *used |= !coefficient.is_zero();
            }
        }
    }
    let context = context.compute_divs()?;
    for basic in context.basic_sets() {
        context.ctx().check_tick()?;
        if !basic.local_space().divs_known() {
            return Err(unknown_division());
        }
    }
    Ok(context)
}

fn unknown_division() -> IslError {
    IslError::__Bridge("AST build context contains an unknown local division".into())
}

fn default_iterators(context: &Set) -> IslResult<Vec<Id>> {
    let space = context.space();
    let dimensions = space.tuple_dim(SpaceTuple::Set).unwrap_or(0);
    (0..dimensions)
        .map(|position| {
            context.ctx().check_tick()?;
            Ok(space
                .dim_id(SpaceDim::Set, position)
                .cloned()
                .unwrap_or_else(|| generated_iterator_id(space, position)))
        })
        .collect()
}

pub(super) fn generated_iterator_id(space: &crate::Space, position: usize) -> Id {
    let stem = format!("c{position}");
    if !parameter_has_name(space, &stem) {
        return space.ctx().id(stem);
    }
    for suffix in 0..=space.n_param() {
        let candidate = format!("{stem}_{suffix}");
        if !parameter_has_name(space, &candidate) {
            return space.ctx().id(candidate);
        }
    }
    unreachable!("usize iterator suffix space exhausted")
}

fn parameter_has_name(space: &crate::Space, name: &str) -> bool {
    (0..space.n_param())
        .any(|position| space.dim_id(SpaceDim::Param, position).and_then(Id::name) == Some(name))
}

type NodeCallback = Rc<dyn Fn(AstNode, &AstBuild) -> IslResult<AstNode>>;
type BeforeFor = Rc<dyn Fn(&AstBuild) -> IslResult<Id>>;
type BeforeMark = Rc<dyn Fn(&Id, &AstBuild) -> IslResult<()>>;
type CreateLeaf = Rc<dyn Fn(AstBuild) -> IslResult<AstNode>>;

#[derive(Clone, Default)]
pub(super) struct Callbacks {
    pub(super) at_each_domain: Option<NodeCallback>,
    pub(super) before_each_for: Option<BeforeFor>,
    pub(super) after_each_for: Option<NodeCallback>,
    pub(super) before_each_mark: Option<BeforeMark>,
    pub(super) after_each_mark: Option<NodeCallback>,
    pub(super) create_leaf: Option<CreateLeaf>,
}

impl fmt::Debug for Callbacks {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Callbacks")
            .field("at_each_domain", &self.at_each_domain.is_some())
            .field("before_each_for", &self.before_each_for.is_some())
            .field("after_each_for", &self.after_each_for.is_some())
            .field("before_each_mark", &self.before_each_mark.is_some())
            .field("after_each_mark", &self.after_each_mark.is_some())
            .field("create_leaf", &self.create_leaf.is_some())
            .finish()
    }
}

macro_rules! callback {
    ($field:ident, $set:ident, $($arg:ty),+ => $out:ty) => {
        #[doc = concat!("Registers the `", stringify!($field), "` callback.")]
        #[must_use]
        pub fn $set(mut self, callback: impl Fn($($arg),+) -> IslResult<$out> + 'static) -> Self {
            Rc::make_mut(&mut self.0).callbacks.$field = Some(Rc::new(callback));
            self
        }
    };
}

impl AstBuild {
    callback!(at_each_domain, set_at_each_domain, AstNode, &AstBuild => AstNode);
    callback!(before_each_for, set_before_each_for, &AstBuild => Id);
    callback!(after_each_for, set_after_each_for, AstNode, &AstBuild => AstNode);
    callback!(before_each_mark, set_before_each_mark, &Id, &AstBuild => ());
    callback!(after_each_mark, set_after_each_mark, AstNode, &AstBuild => AstNode);
    callback!(create_leaf, set_create_leaf, AstBuild => AstNode);

    /// Clears the callback invoked for statement instances.
    #[must_use]
    pub fn clear_at_each_domain(mut self) -> Self {
        Rc::make_mut(&mut self.0).callbacks.at_each_domain = None;
        self
    }

    pub(super) fn clear_local_info(mut self) -> Self {
        let state = Rc::make_mut(&mut self.0);
        state.options = UnionMap::empty(state.options.parameter_space().clone());
        state.callbacks = Callbacks::default();
        self
    }

    /// Restricts the build to a subset of its external schedule space or parameter space.
    ///
    /// # Errors
    ///
    /// Returns an error if the spaces are incompatible or the operation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the set belongs to a different context.
    pub fn try_restrict(self, set: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let mut set = set.borrow().clone();
        self.ctx().assert_same(set.ctx());
        self.ctx().check_tick()?;
        if !set.space().is_params()
            && let Some(mapping) = self.schedule_projection()?
        {
            set = set.preimage_multi_aff(mapping)?;
        }
        self.restrict_generated(set)
    }

    /// Restricts the build to a subset of its external schedule space or parameter space.
    ///
    /// # Panics
    ///
    /// Panics if the spaces are incompatible, the contexts differ, or the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn restrict(self, set: impl std::borrow::Borrow<Set>) -> Self {
        self.try_restrict(set).expect("AST build restriction")
    }

    pub(super) fn replace_pending(mut self, guard: Set) -> IslResult<Self> {
        self = self.restrict_generated(guard)?;
        let state = crate::cow::make_mut(&mut self.0);
        state.context = state.generated.clone();
        state.pending = Set::universe(set_space(state.context.space())?);
        Ok(self)
    }

    pub(super) fn restrict_generated(mut self, set: Set) -> IslResult<Self> {
        self.ctx().assert_same(set.ctx());
        self.ctx().check_tick()?;
        let set = set.compute_divs()?;
        let state = Rc::make_mut(&mut self.0);
        state.context = intersect_domain(state.context.clone(), set.clone())?.coalesce()?;
        state.generated = intersect_domain(state.generated.clone(), set)?.coalesce()?;
        Ok(self)
    }

    pub(super) fn external_space(&self) -> IslResult<Space> {
        let mut space = self.context().space().clone();
        let dimensions = space.tuple_dim(SpaceTuple::Set).unwrap_or(0);
        for i in (0..dimensions).rev() {
            self.ctx().check_tick()?;
            if i >= self.0.depth || self.0.eliminated[i] {
                space = space.drop_dims(SpaceDim::Set, i, 1);
            }
        }
        Ok(space)
    }

    pub(super) fn schedule_projection(&self) -> IslResult<Option<MultiAff>> {
        let internal = self.context().space();
        let external = self.external_space()?;
        if internal == &external {
            return Ok(None);
        }
        let local = LocalSpace::from(internal.clone());
        let mut elements = Vec::new();
        for i in 0..self.0.depth {
            self.ctx().check_tick()?;
            if !self.0.eliminated[i] {
                elements.push(Aff::var_on_domain(local.clone(), SetDim::Set, i));
            }
        }
        let space = MapSpace::from_domain_and_range(set_space(internal)?, set_space(&external)?);
        Ok(Some(MultiAff::new(space, elements)))
    }

    /// Returns the external schedule space, named with the active iterators.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation is interrupted.
    pub fn try_schedule_space(&self) -> IslResult<Space> {
        self.ctx().check_tick()?;
        let mut space = self.external_space()?;
        let mut output = 0;
        for (id, eliminated) in self
            .iterators()
            .iter()
            .zip(&self.0.eliminated)
            .take(self.0.depth)
        {
            self.ctx().check_tick()?;
            if !eliminated {
                space = space.set_dim_id(SpaceDim::Set, output, id);
                output += 1;
            }
        }
        Ok(space)
    }

    /// Returns the external schedule space, named with the active iterators.
    ///
    /// # Panics
    ///
    /// Panics if the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn schedule_space(&self) -> Space {
        self.try_schedule_space().expect("AST schedule space")
    }

    /// Returns the schedule active at a generation callback.
    ///
    /// # Errors
    ///
    /// Returns an error if there is no active schedule or the operation is interrupted.
    pub fn try_schedule(&self) -> IslResult<UnionMap> {
        self.ctx().check_tick()?;
        let mut executed = self
            .0
            .executed
            .clone()
            .ok_or_else(|| IslError::__Bridge("AST build has no active schedule".into()))?;
        if let Some(projection) = self.schedule_projection()? {
            let map = Map::from_multi_aff(projection)?;
            executed = executed.apply_domain(UnionMap::from_map(map))?;
        }
        executed.reverse().map_err(Into::into)
    }

    /// Returns the schedule active at a generation callback.
    ///
    /// # Panics
    ///
    /// Panics if there is no active schedule or the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn schedule(&self) -> UnionMap {
        self.try_schedule().expect("AST build schedule")
    }
}

pub(super) fn set_space(space: &Space) -> IslResult<SetSpace> {
    SetSpace::try_from_space(space.clone())
        .map_err(|_| IslError::__Bridge("expecting a set space".into()))
}

pub(super) fn intersect_domain(left: Set, right: Set) -> IslResult<Set> {
    if right.space().is_params() {
        left.intersect_params(right).map_err(Into::into)
    } else if left.space().is_params() {
        right.intersect_params(left).map_err(Into::into)
    } else {
        left.intersect(right).map_err(Into::into)
    }
}
