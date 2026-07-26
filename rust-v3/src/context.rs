use crate::id::IdTable;
use core::fmt;
use core::marker::PhantomData;
use std::cell::{Cell, RefCell};
use std::panic::panic_any;
#[cfg(panic = "unwind")]
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

static NEXT_CONTEXT_ID: AtomicU64 = AtomicU64::new(1);

#[cfg(test)]
std::thread_local! {
    static CONTEXT_ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    static CONTEXT_DROPS: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
fn lifecycle_counts() -> (usize, usize) {
    (
        CONTEXT_ALLOCATIONS.with(Cell::get),
        CONTEXT_DROPS.with(Cell::get),
    )
}

/// Context-wide option knobs.
///
/// Start from [`Default`] and override with `with_*`:
///
/// ```
/// use isl::ContextOptions;
///
/// let opts = ContextOptions::default().with_schedule_serialize_sccs(true);
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContextOptions {
    ast_always_print_block: bool,
    ast_build_allow_else: bool,
    ast_build_allow_or: bool,
    ast_build_atomic_upper_bound: bool,
    ast_build_detect_min_max: bool,
    ast_build_exploit_nested_bounds: bool,
    ast_build_group_coscheduled: bool,
    ast_build_prefer_pdiv: bool,
    ast_build_scale_strides: bool,
    ast_print_macro_once: bool,
    ast_print_outermost_block: bool,
    coalesce_bounded_wrapping: bool,
    coalesce_preserve_locals: bool,
    gbr_only_first: bool,
    pip_symmetry: bool,
    schedule_carry_self_first: bool,
    schedule_maximize_band_depth: bool,
    schedule_maximize_coincidence: bool,
    schedule_outer_coincidence: bool,
    schedule_separate_components: bool,
    schedule_serialize_sccs: bool,
    schedule_split_scaled: bool,
    schedule_treat_coalescing: bool,
    schedule_whole_component: bool,
    tile_scale_tile_loops: bool,
    tile_shift_point_loops: bool,
    ast_build_separation_bounds: SeparationBounds,
    bound_algorithm: BoundAlgorithm,
    schedule_algorithm: ScheduleAlgorithm,
    schedule_max_coefficient: i32,
    schedule_max_constant_term: i32,
    ast_iterator_type: String,
}

/// Bounds used during AST separation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum SeparationBounds {
    Explicit = 0,
    Implicit = 1,
}

/// Scheduling algorithm selection.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ScheduleAlgorithm {
    Isl = 0,
    Feautrier = 1,
}

/// Bound algorithm selection (polynomial feature surface).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum BoundAlgorithm {
    Bernstein = 0,
    Range = 1,
}

impl ContextOptions {
    #[must_use]
    pub fn with_ast_always_print_block(mut self, value: bool) -> Self {
        self.ast_always_print_block = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_allow_else(mut self, value: bool) -> Self {
        self.ast_build_allow_else = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_allow_or(mut self, value: bool) -> Self {
        self.ast_build_allow_or = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_atomic_upper_bound(mut self, value: bool) -> Self {
        self.ast_build_atomic_upper_bound = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_detect_min_max(mut self, value: bool) -> Self {
        self.ast_build_detect_min_max = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_exploit_nested_bounds(mut self, value: bool) -> Self {
        self.ast_build_exploit_nested_bounds = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_group_coscheduled(mut self, value: bool) -> Self {
        self.ast_build_group_coscheduled = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_prefer_pdiv(mut self, value: bool) -> Self {
        self.ast_build_prefer_pdiv = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_scale_strides(mut self, value: bool) -> Self {
        self.ast_build_scale_strides = value;
        self
    }

    #[must_use]
    pub fn with_ast_print_macro_once(mut self, value: bool) -> Self {
        self.ast_print_macro_once = value;
        self
    }

    #[must_use]
    pub fn with_ast_print_outermost_block(mut self, value: bool) -> Self {
        self.ast_print_outermost_block = value;
        self
    }

    #[must_use]
    pub fn with_coalesce_bounded_wrapping(mut self, value: bool) -> Self {
        self.coalesce_bounded_wrapping = value;
        self
    }

    #[must_use]
    pub fn with_coalesce_preserve_locals(mut self, value: bool) -> Self {
        self.coalesce_preserve_locals = value;
        self
    }

    #[must_use]
    pub fn with_gbr_only_first(mut self, value: bool) -> Self {
        self.gbr_only_first = value;
        self
    }

    #[must_use]
    pub fn with_pip_symmetry(mut self, value: bool) -> Self {
        self.pip_symmetry = value;
        self
    }

    #[must_use]
    pub fn with_schedule_carry_self_first(mut self, value: bool) -> Self {
        self.schedule_carry_self_first = value;
        self
    }

    #[must_use]
    pub fn with_schedule_maximize_band_depth(mut self, value: bool) -> Self {
        self.schedule_maximize_band_depth = value;
        self
    }

    #[must_use]
    pub fn with_schedule_maximize_coincidence(mut self, value: bool) -> Self {
        self.schedule_maximize_coincidence = value;
        self
    }

    #[must_use]
    pub fn with_schedule_outer_coincidence(mut self, value: bool) -> Self {
        self.schedule_outer_coincidence = value;
        self
    }

    #[must_use]
    pub fn with_schedule_separate_components(mut self, value: bool) -> Self {
        self.schedule_separate_components = value;
        self
    }

    #[must_use]
    pub fn with_schedule_serialize_sccs(mut self, value: bool) -> Self {
        self.schedule_serialize_sccs = value;
        self
    }

    #[must_use]
    pub fn with_schedule_split_scaled(mut self, value: bool) -> Self {
        self.schedule_split_scaled = value;
        self
    }

    #[must_use]
    pub fn with_schedule_treat_coalescing(mut self, value: bool) -> Self {
        self.schedule_treat_coalescing = value;
        self
    }

    #[must_use]
    pub fn with_schedule_whole_component(mut self, value: bool) -> Self {
        self.schedule_whole_component = value;
        self
    }

    #[must_use]
    pub fn with_tile_scale_tile_loops(mut self, value: bool) -> Self {
        self.tile_scale_tile_loops = value;
        self
    }

    #[must_use]
    pub fn with_tile_shift_point_loops(mut self, value: bool) -> Self {
        self.tile_shift_point_loops = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_separation_bounds(mut self, value: SeparationBounds) -> Self {
        self.ast_build_separation_bounds = value;
        self
    }

    #[must_use]
    pub fn with_bound_algorithm(mut self, value: BoundAlgorithm) -> Self {
        self.bound_algorithm = value;
        self
    }

    #[must_use]
    pub fn with_schedule_algorithm(mut self, value: ScheduleAlgorithm) -> Self {
        self.schedule_algorithm = value;
        self
    }

    #[must_use]
    pub fn with_schedule_max_coefficient(mut self, value: i32) -> Self {
        self.schedule_max_coefficient = value;
        self
    }

    #[must_use]
    pub fn with_schedule_max_constant_term(mut self, value: i32) -> Self {
        self.schedule_max_constant_term = value;
        self
    }

    #[must_use]
    pub fn with_ast_iterator_type(mut self, value: impl Into<String>) -> Self {
        self.ast_iterator_type = value.into();
        self
    }

}

impl Default for ContextOptions {
    fn default() -> Self {
        Self {
            ast_always_print_block: false,
            ast_build_allow_else: true,
            ast_build_allow_or: true,
            ast_build_atomic_upper_bound: true,
            ast_build_detect_min_max: false,
            ast_build_exploit_nested_bounds: true,
            ast_build_group_coscheduled: false,
            ast_build_prefer_pdiv: true,
            ast_build_scale_strides: true,
            ast_print_macro_once: false,
            ast_print_outermost_block: true,
            coalesce_bounded_wrapping: true,
            coalesce_preserve_locals: false,
            gbr_only_first: false,
            pip_symmetry: true,
            schedule_carry_self_first: true,
            schedule_maximize_band_depth: false,
            schedule_maximize_coincidence: false,
            schedule_outer_coincidence: false,
            schedule_separate_components: true,
            schedule_serialize_sccs: false,
            schedule_split_scaled: true,
            schedule_treat_coalescing: true,
            schedule_whole_component: false,
            tile_scale_tile_loops: true,
            tile_shift_point_loops: true,
            ast_build_separation_bounds: SeparationBounds::Explicit,
            bound_algorithm: BoundAlgorithm::Bernstein,
            schedule_algorithm: ScheduleAlgorithm::Isl,
            schedule_max_coefficient: -1,
            schedule_max_constant_term: -1,
            ast_iterator_type: String::from("int"),
        }
    }
}

#[cfg(test)]
mod options_tests {
    use super::{
        BoundAlgorithm, Context, ContextOptions, ScheduleAlgorithm, SeparationBounds,
    };

    #[test]
    fn defaults_builders_getters_setters_and_isolation() {
        let d = ContextOptions::default();
        assert_eq!(d.ast_always_print_block, false);
        assert_eq!(d.ast_build_allow_else, true);
        assert_eq!(d.ast_build_allow_or, true);
        assert_eq!(d.ast_build_atomic_upper_bound, true);
        assert_eq!(d.ast_build_detect_min_max, false);
        assert_eq!(d.ast_build_exploit_nested_bounds, true);
        assert_eq!(d.ast_build_group_coscheduled, false);
        assert_eq!(d.ast_build_prefer_pdiv, true);
        assert_eq!(d.ast_build_scale_strides, true);
        assert_eq!(d.ast_print_macro_once, false);
        assert_eq!(d.ast_print_outermost_block, true);
        assert_eq!(d.coalesce_bounded_wrapping, true);
        assert_eq!(d.coalesce_preserve_locals, false);
        assert_eq!(d.gbr_only_first, false);
        assert_eq!(d.pip_symmetry, true);
        assert_eq!(d.schedule_carry_self_first, true);
        assert_eq!(d.schedule_maximize_band_depth, false);
        assert_eq!(d.schedule_maximize_coincidence, false);
        assert_eq!(d.schedule_outer_coincidence, false);
        assert_eq!(d.schedule_separate_components, true);
        assert_eq!(d.schedule_serialize_sccs, false);
        assert_eq!(d.schedule_split_scaled, true);
        assert_eq!(d.schedule_treat_coalescing, true);
        assert_eq!(d.schedule_whole_component, false);
        assert_eq!(d.tile_scale_tile_loops, true);
        assert_eq!(d.tile_shift_point_loops, true);
        assert_eq!(d.ast_build_separation_bounds, SeparationBounds::Explicit);
        assert_eq!(d.bound_algorithm, BoundAlgorithm::Bernstein);
        assert_eq!(d.schedule_algorithm, ScheduleAlgorithm::Isl);
        assert_eq!(d.schedule_max_coefficient, -1);
        assert_eq!(d.schedule_max_constant_term, -1);
        assert_eq!(d.ast_iterator_type, "int");

        let opts = ContextOptions::default()
            .with_ast_always_print_block(true)
            .with_ast_build_allow_else(false)
            .with_ast_build_allow_or(false)
            .with_ast_build_atomic_upper_bound(false)
            .with_ast_build_detect_min_max(true)
            .with_ast_build_exploit_nested_bounds(false)
            .with_ast_build_group_coscheduled(true)
            .with_ast_build_prefer_pdiv(false)
            .with_ast_build_scale_strides(false)
            .with_ast_print_macro_once(true)
            .with_ast_print_outermost_block(false)
            .with_coalesce_bounded_wrapping(false)
            .with_coalesce_preserve_locals(true)
            .with_gbr_only_first(true)
            .with_pip_symmetry(false)
            .with_schedule_carry_self_first(false)
            .with_schedule_maximize_band_depth(true)
            .with_schedule_maximize_coincidence(true)
            .with_schedule_outer_coincidence(true)
            .with_schedule_separate_components(false)
            .with_schedule_serialize_sccs(true)
            .with_schedule_split_scaled(false)
            .with_schedule_treat_coalescing(false)
            .with_schedule_whole_component(true)
            .with_tile_scale_tile_loops(false)
            .with_tile_shift_point_loops(false)
            .with_ast_build_separation_bounds(SeparationBounds::Implicit)
            .with_bound_algorithm(BoundAlgorithm::Range)
            .with_schedule_algorithm(ScheduleAlgorithm::Feautrier)
            .with_schedule_max_coefficient(3)
            .with_schedule_max_constant_term(4)
            .with_ast_iterator_type("long");

        Context::with_options(opts.clone(), |ctx| {
            assert_eq!(ctx.ast_always_print_block(), true);
            assert_eq!(ctx.ast_build_allow_else(), false);
            assert_eq!(ctx.ast_build_allow_or(), false);
            assert_eq!(ctx.ast_build_atomic_upper_bound(), false);
            assert_eq!(ctx.ast_build_detect_min_max(), true);
            assert_eq!(ctx.ast_build_exploit_nested_bounds(), false);
            assert_eq!(ctx.ast_build_group_coscheduled(), true);
            assert_eq!(ctx.ast_build_prefer_pdiv(), false);
            assert_eq!(ctx.ast_build_scale_strides(), false);
            assert_eq!(ctx.ast_print_macro_once(), true);
            assert_eq!(ctx.ast_print_outermost_block(), false);
            assert_eq!(ctx.coalesce_bounded_wrapping(), false);
            assert_eq!(ctx.coalesce_preserve_locals(), true);
            assert_eq!(ctx.gbr_only_first(), true);
            assert_eq!(ctx.pip_symmetry(), false);
            assert_eq!(ctx.schedule_carry_self_first(), false);
            assert_eq!(ctx.schedule_maximize_band_depth(), true);
            assert_eq!(ctx.schedule_maximize_coincidence(), true);
            assert_eq!(ctx.schedule_outer_coincidence(), true);
            assert_eq!(ctx.schedule_separate_components(), false);
            assert_eq!(ctx.schedule_serialize_sccs(), true);
            assert_eq!(ctx.schedule_split_scaled(), false);
            assert_eq!(ctx.schedule_treat_coalescing(), false);
            assert_eq!(ctx.schedule_whole_component(), true);
            assert_eq!(ctx.tile_scale_tile_loops(), false);
            assert_eq!(ctx.tile_shift_point_loops(), false);
            assert_eq!(ctx.ast_build_separation_bounds(), SeparationBounds::Implicit);
            assert_eq!(ctx.schedule_algorithm(), ScheduleAlgorithm::Feautrier);
            assert_eq!(ctx.schedule_max_coefficient(), 3);
            assert_eq!(ctx.schedule_max_constant_term(), 4);
            assert_eq!(ctx.ast_iterator_type(), "long");
            ctx.set_schedule_serialize_sccs(false);
            assert!(!ctx.schedule_serialize_sccs());
            ctx.set_ast_iterator_type("int");
            assert_eq!(ctx.ast_iterator_type(), "int");
            ctx.set_schedule_algorithm(ScheduleAlgorithm::Isl);
            assert_eq!(ctx.schedule_algorithm(), ScheduleAlgorithm::Isl);
            ctx.set_ast_build_separation_bounds(SeparationBounds::Explicit);
            assert_eq!(ctx.ast_build_separation_bounds(), SeparationBounds::Explicit);
            ctx.set_schedule_max_coefficient(-1);
            assert_eq!(ctx.schedule_max_coefficient(), -1);
        });

        Context::with_options(
            ContextOptions::default().with_schedule_serialize_sccs(true),
            |left| {
                Context::with(|right| {
                    assert!(left.schedule_serialize_sccs());
                    assert!(!right.schedule_serialize_sccs());
                    right.set_schedule_serialize_sccs(true);
                    assert!(right.schedule_serialize_sccs());
                    // left unchanged by right
                    assert!(left.schedule_serialize_sccs());
                });
            },
        );
    }

    #[test]
    fn bound_algorithm_accessors_feature_gate() {
        let opts = ContextOptions::default().with_bound_algorithm(BoundAlgorithm::Range);
        assert_eq!(opts.bound_algorithm, BoundAlgorithm::Range);
        Context::with_options(opts, |ctx| {
            #[cfg(feature = "polynomial")]
            {
                assert_eq!(ctx.bound_algorithm(), BoundAlgorithm::Range);
                ctx.set_bound_algorithm(BoundAlgorithm::Bernstein);
                assert_eq!(ctx.bound_algorithm(), BoundAlgorithm::Bernstein);
            }
            // Unrelated options identical regardless of feature.
            assert!(ctx.ast_build_atomic_upper_bound());
            assert!(!ctx.schedule_serialize_sccs());
        });
    }
}

pub(crate) type Invariant<'id> = PhantomData<Cell<&'id ()>>;

pub(crate) struct CtxInner {
    identity: u64,
    options: RefCell<ContextOptions>,
    aborted: Cell<bool>,
    frames: RefCell<Vec<OperationFrame>>,
    #[cfg(panic = "unwind")]
    next_scope: Cell<u64>,
}

pub(crate) struct ContextState<'id> {
    inner: CtxInner,
    pub(crate) ids: RefCell<IdTable<'id>>,
    brand: Invariant<'id>,
}

#[cfg(test)]
impl Drop for ContextState<'_> {
    fn drop(&mut self) {
        CONTEXT_DROPS.with(|drops| drops.set(drops.get() + 1));
    }
}

#[derive(Clone)]
struct OperationFrame {
    id: u64,
    operations: u64,
    token: Option<Arc<AtomicBool>>,
}

/// Shared state and options for one independent isl object universe.
///
/// `'id` is an invariant, generatively created context identity—not a borrow of the local
/// [`Context`] variable passed to [`Context::with`]. Every object created by this context retains a
/// strong direct or transitive path to the same inner allocation.
///
/// A `Context<'id>` can be cloned and stored with its objects inside the generating closure, but
/// neither the context nor any branded object can leave that closure through safe Rust.
#[derive(Clone)]
pub struct Context<'id>(pub(crate) Rc<ContextState<'id>>);

impl<'id> Context<'id> {
    /// Creates one fresh context universe for the duration of `f`.
    ///
    /// The higher-ranked closure makes `'fresh` unnameable outside this invocation. `f` may return
    /// context-free data, but it cannot return the context or an object constructed from it.
    ///
    /// # Examples
    ///
    /// ```
    /// use isl::Context;
    ///
    /// let finite = Context::with(|ctx| {
    ///     let value = ctx.val_fraction(3, 2);
    ///     value.is_finite()
    /// });
    /// assert!(finite);
    /// ```
    ///
    /// Branded values cannot escape:
    ///
    /// ```compile_fail
    /// use isl::Context;
    ///
    /// let _value = Context::with(|ctx| ctx.val(1));
    /// ```
    pub fn with<R>(f: impl for<'fresh> FnOnce(Context<'fresh>) -> R) -> R {
        Self::with_options(ContextOptions::default(), f)
    }

    /// Creates one fresh context universe initialized with `options`.
    ///
    /// This has the same generative non-escape contract as [`Context::with`].
    pub fn with_options<R>(
        options: ContextOptions,
        f: impl for<'fresh> FnOnce(Context<'fresh>) -> R,
    ) -> R {
        let state = ContextState {
            inner: CtxInner {
                identity: NEXT_CONTEXT_ID.fetch_add(1, Ordering::Relaxed),
                options: RefCell::new(options),
                aborted: Cell::new(false),
                frames: RefCell::new(Vec::new()),
                #[cfg(panic = "unwind")]
                next_scope: Cell::new(1),
            },
            ids: RefCell::new(IdTable::default()),
            brand: PhantomData,
        };
        let context = Self(crate::cow::new(state));
        #[cfg(test)]
        CONTEXT_ALLOCATIONS.with(|allocations| allocations.set(allocations.get() + 1));
        f(context)
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn same(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    #[must_use]
    pub fn ast_always_print_block(&self) -> bool {
        self.0.inner.options.borrow().ast_always_print_block
    }

    pub fn set_ast_always_print_block(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_always_print_block = value;
    }

    #[must_use]
    pub fn ast_build_allow_else(&self) -> bool {
        self.0.inner.options.borrow().ast_build_allow_else
    }

    pub fn set_ast_build_allow_else(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_build_allow_else = value;
    }

    #[must_use]
    pub fn ast_build_allow_or(&self) -> bool {
        self.0.inner.options.borrow().ast_build_allow_or
    }

    pub fn set_ast_build_allow_or(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_build_allow_or = value;
    }

    #[must_use]
    pub fn ast_build_atomic_upper_bound(&self) -> bool {
        self.0.inner.options.borrow().ast_build_atomic_upper_bound
    }

    pub fn set_ast_build_atomic_upper_bound(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_build_atomic_upper_bound = value;
    }

    #[must_use]
    pub fn ast_build_detect_min_max(&self) -> bool {
        self.0.inner.options.borrow().ast_build_detect_min_max
    }

    pub fn set_ast_build_detect_min_max(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_build_detect_min_max = value;
    }

    #[must_use]
    pub fn ast_build_exploit_nested_bounds(&self) -> bool {
        self.0.inner.options.borrow().ast_build_exploit_nested_bounds
    }

    pub fn set_ast_build_exploit_nested_bounds(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_build_exploit_nested_bounds = value;
    }

    #[must_use]
    pub fn ast_build_group_coscheduled(&self) -> bool {
        self.0.inner.options.borrow().ast_build_group_coscheduled
    }

    pub fn set_ast_build_group_coscheduled(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_build_group_coscheduled = value;
    }

    #[must_use]
    pub fn ast_build_prefer_pdiv(&self) -> bool {
        self.0.inner.options.borrow().ast_build_prefer_pdiv
    }

    pub fn set_ast_build_prefer_pdiv(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_build_prefer_pdiv = value;
    }

    #[must_use]
    pub fn ast_build_scale_strides(&self) -> bool {
        self.0.inner.options.borrow().ast_build_scale_strides
    }

    pub fn set_ast_build_scale_strides(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_build_scale_strides = value;
    }

    #[must_use]
    pub fn ast_print_macro_once(&self) -> bool {
        self.0.inner.options.borrow().ast_print_macro_once
    }

    pub fn set_ast_print_macro_once(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_print_macro_once = value;
    }

    #[must_use]
    pub fn ast_print_outermost_block(&self) -> bool {
        self.0.inner.options.borrow().ast_print_outermost_block
    }

    pub fn set_ast_print_outermost_block(&self, value: bool) {
        self.0.inner.options.borrow_mut().ast_print_outermost_block = value;
    }

    #[must_use]
    pub fn coalesce_bounded_wrapping(&self) -> bool {
        self.0.inner.options.borrow().coalesce_bounded_wrapping
    }

    pub fn set_coalesce_bounded_wrapping(&self, value: bool) {
        self.0.inner.options.borrow_mut().coalesce_bounded_wrapping = value;
    }

    #[must_use]
    pub fn coalesce_preserve_locals(&self) -> bool {
        self.0.inner.options.borrow().coalesce_preserve_locals
    }

    pub fn set_coalesce_preserve_locals(&self, value: bool) {
        self.0.inner.options.borrow_mut().coalesce_preserve_locals = value;
    }

    #[must_use]
    pub fn gbr_only_first(&self) -> bool {
        self.0.inner.options.borrow().gbr_only_first
    }

    pub fn set_gbr_only_first(&self, value: bool) {
        self.0.inner.options.borrow_mut().gbr_only_first = value;
    }

    #[must_use]
    pub fn pip_symmetry(&self) -> bool {
        self.0.inner.options.borrow().pip_symmetry
    }

    pub fn set_pip_symmetry(&self, value: bool) {
        self.0.inner.options.borrow_mut().pip_symmetry = value;
    }

    #[must_use]
    pub fn schedule_carry_self_first(&self) -> bool {
        self.0.inner.options.borrow().schedule_carry_self_first
    }

    pub fn set_schedule_carry_self_first(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_carry_self_first = value;
    }

    #[must_use]
    pub fn schedule_maximize_band_depth(&self) -> bool {
        self.0.inner.options.borrow().schedule_maximize_band_depth
    }

    pub fn set_schedule_maximize_band_depth(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_maximize_band_depth = value;
    }

    #[must_use]
    pub fn schedule_maximize_coincidence(&self) -> bool {
        self.0.inner.options.borrow().schedule_maximize_coincidence
    }

    pub fn set_schedule_maximize_coincidence(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_maximize_coincidence = value;
    }

    #[must_use]
    pub fn schedule_outer_coincidence(&self) -> bool {
        self.0.inner.options.borrow().schedule_outer_coincidence
    }

    pub fn set_schedule_outer_coincidence(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_outer_coincidence = value;
    }

    #[must_use]
    pub fn schedule_separate_components(&self) -> bool {
        self.0.inner.options.borrow().schedule_separate_components
    }

    pub fn set_schedule_separate_components(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_separate_components = value;
    }

    #[must_use]
    pub fn schedule_serialize_sccs(&self) -> bool {
        self.0.inner.options.borrow().schedule_serialize_sccs
    }

    pub fn set_schedule_serialize_sccs(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_serialize_sccs = value;
    }

    #[must_use]
    pub fn schedule_split_scaled(&self) -> bool {
        self.0.inner.options.borrow().schedule_split_scaled
    }

    pub fn set_schedule_split_scaled(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_split_scaled = value;
    }

    #[must_use]
    pub fn schedule_treat_coalescing(&self) -> bool {
        self.0.inner.options.borrow().schedule_treat_coalescing
    }

    pub fn set_schedule_treat_coalescing(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_treat_coalescing = value;
    }

    #[must_use]
    pub fn schedule_whole_component(&self) -> bool {
        self.0.inner.options.borrow().schedule_whole_component
    }

    pub fn set_schedule_whole_component(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_whole_component = value;
    }

    #[must_use]
    pub fn tile_scale_tile_loops(&self) -> bool {
        self.0.inner.options.borrow().tile_scale_tile_loops
    }

    pub fn set_tile_scale_tile_loops(&self, value: bool) {
        self.0.inner.options.borrow_mut().tile_scale_tile_loops = value;
    }

    #[must_use]
    pub fn tile_shift_point_loops(&self) -> bool {
        self.0.inner.options.borrow().tile_shift_point_loops
    }

    pub fn set_tile_shift_point_loops(&self, value: bool) {
        self.0.inner.options.borrow_mut().tile_shift_point_loops = value;
    }

    #[must_use]
    pub fn ast_build_separation_bounds(&self) -> SeparationBounds {
        self.0.inner.options.borrow().ast_build_separation_bounds
    }

    pub fn set_ast_build_separation_bounds(&self, value: SeparationBounds) {
        self.0.inner.options.borrow_mut().ast_build_separation_bounds = value;
    }

    #[cfg(feature = "polynomial")]
    #[must_use]
    pub fn bound_algorithm(&self) -> BoundAlgorithm {
        self.0.inner.options.borrow().bound_algorithm
    }

    #[cfg(feature = "polynomial")]
    pub fn set_bound_algorithm(&self, value: BoundAlgorithm) {
        self.0.inner.options.borrow_mut().bound_algorithm = value;
    }

    #[cfg(not(feature = "polynomial"))]
    #[allow(dead_code)]
    pub(crate) fn bound_algorithm(&self) -> BoundAlgorithm {
        self.0.inner.options.borrow().bound_algorithm
    }

    #[cfg(not(feature = "polynomial"))]
    #[allow(dead_code)]
    pub(crate) fn set_bound_algorithm(&self, value: BoundAlgorithm) {
        self.0.inner.options.borrow_mut().bound_algorithm = value;
    }

    #[must_use]
    pub fn schedule_algorithm(&self) -> ScheduleAlgorithm {
        self.0.inner.options.borrow().schedule_algorithm
    }

    pub fn set_schedule_algorithm(&self, value: ScheduleAlgorithm) {
        self.0.inner.options.borrow_mut().schedule_algorithm = value;
    }

    #[must_use]
    pub fn schedule_max_coefficient(&self) -> i32 {
        self.0.inner.options.borrow().schedule_max_coefficient
    }

    pub fn set_schedule_max_coefficient(&self, value: i32) {
        self.0.inner.options.borrow_mut().schedule_max_coefficient = value;
    }

    #[must_use]
    pub fn schedule_max_constant_term(&self) -> i32 {
        self.0.inner.options.borrow().schedule_max_constant_term
    }

    pub fn set_schedule_max_constant_term(&self, value: i32) {
        self.0.inner.options.borrow_mut().schedule_max_constant_term = value;
    }

    #[must_use]
    pub fn ast_iterator_type(&self) -> String {
        self.0.inner.options.borrow().ast_iterator_type.clone()
    }

    pub fn set_ast_iterator_type(&self, value: impl Into<String>) {
        self.0.inner.options.borrow_mut().ast_iterator_type = value.into();
    }

    pub fn abort(&self) {
        self.0.inner.aborted.set(true);
    }

    #[must_use]
    pub fn is_aborted(&self) -> bool {
        self.0.inner.aborted.get()
    }

    #[must_use]
    pub fn cancel_token(&self) -> CancelToken {
        CancelToken {
            #[cfg(panic = "unwind")]
            context_id: self.0.inner.identity,
            cancelled: Arc::new(AtomicBool::new(false)),
        }
    }

    #[cfg(panic = "unwind")]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `token` was created by another context.
    ///
    /// # Errors
    ///
    /// Returns [`Cancelled`] when `token` is cancelled.
    pub fn with_cancellation<T>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'id, 'scope>) -> T,
    ) -> Result<T, Cancelled> {
        assert_eq!(
            self.0.inner.identity, token.context_id,
            "cancellation token belongs to a different context"
        );
        self.run_scope(Some(Arc::clone(&token.cancelled)), f)
    }

    #[cfg(panic = "unwind")]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `token` was created by another context.
    ///
    /// # Errors
    ///
    /// Returns [`ScopeError::Cancelled`] when `token` is cancelled, or
    /// [`ScopeError::User`] when `f` returns an error.
    pub fn try_with_cancellation<T, E>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'id, 'scope>) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>> {
        assert_eq!(
            self.0.inner.identity, token.context_id,
            "cancellation token belongs to a different context"
        );
        match self.run_scope(Some(Arc::clone(&token.cancelled)), f) {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(error)) => Err(ScopeError::User(error)),
            Err(cancelled) => Err(ScopeError::Cancelled(cancelled)),
        }
    }

    #[cfg(panic = "unwind")]
    fn run_scope<T>(
        &self,
        token: Option<Arc<AtomicBool>>,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'id, 'scope>) -> T,
    ) -> Result<T, Cancelled> {
        let id = self.0.inner.next_scope.get();
        self.0
            .inner
            .next_scope
            .set(id.checked_add(1).expect("scope id overflow"));
        self.0.inner.frames.borrow_mut().push(OperationFrame {
            id,
            operations: 0,
            token,
        });

        let guard = FrameGuard { ctx: self, id };
        let scope = CancelScope {
            ctx: self,
            id,
            invariant: PhantomData,
        };
        let outcome = catch_unwind(AssertUnwindSafe(|| f(&scope)));
        drop(guard);

        match outcome {
            Ok(value) => Ok(value),
            Err(payload) => match payload.downcast::<CancelPanic>() {
                Ok(cancel) if cancel.scope_id == id => Err(cancel.cancelled.clone()),
                Ok(cancel) => resume_unwind(cancel),
                Err(other) => resume_unwind(other),
            },
        }
    }

    pub(crate) fn checkpoint(&self) {
        assert!(!self.0.inner.aborted.get(), "context is aborted");
        let cancelled = {
            let mut frames = self.0.inner.frames.borrow_mut();
            for frame in frames.iter_mut() {
                frame.operations = frame
                    .operations
                    .checked_add(1)
                    .expect("operation count overflow");
            }
            frames.iter().find_map(|frame| {
                frame
                    .token
                    .as_ref()
                    .is_some_and(|token| token.load(Ordering::Acquire))
                    .then_some((
                        frame.id,
                        Cancelled {
                            kind: CancelKind::TokenCancelled,
                        },
                    ))
            })
        };
        if let Some((scope_id, cancelled)) = cancelled {
            #[cfg(panic = "unwind")]
            panic_any(CancelPanic {
                scope_id,
                cancelled,
            });
            #[cfg(panic = "abort")]
            {
                let _ = scope_id;
                panic_any(cancelled);
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn strong_count(&self) -> usize {
        Rc::strong_count(&self.0)
    }
}

impl fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Context")
            .field("identity", &self.0.inner.identity)
            .finish_non_exhaustive()
    }
}

#[cfg(panic = "unwind")]
struct FrameGuard<'ctx, 'id> {
    ctx: &'ctx Context<'id>,
    id: u64,
}

#[cfg(panic = "unwind")]
impl Drop for FrameGuard<'_, '_> {
    fn drop(&mut self) {
        let popped = self.ctx.0.inner.frames.borrow_mut().pop();
        assert_eq!(
            popped.as_ref().map(|frame| frame.id),
            Some(self.id),
            "operation scopes must unwind in stack order"
        );
    }
}

#[cfg(panic = "unwind")]
#[derive(Debug)]
struct CancelPanic {
    scope_id: u64,
    cancelled: Cancelled,
}

/// The reason a context-scoped computation was cancelled.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CancelKind {
    TokenCancelled,
}

/// A recoverable cancellation result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Cancelled {
    pub kind: CancelKind,
}

impl fmt::Display for Cancelled {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            CancelKind::TokenCancelled => f.write_str("cancelled by token"),
        }
    }
}

impl std::error::Error for Cancelled {}

/// User error or library cancellation from a fallible scoped computation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopeError<E> {
    Cancelled(Cancelled),
    User(E),
}

impl<E: fmt::Display> fmt::Display for ScopeError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled(error) => error.fmt(f),
            Self::User(error) => error.fmt(f),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for ScopeError<E> {}

/// A cloneable, cross-thread cancellation signal for one context.
#[derive(Clone, Debug)]
pub struct CancelToken {
    #[cfg(panic = "unwind")]
    context_id: u64,
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Release);
    }

    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }
}

/// Lexically binds lazy work to an active operation/cancellation scope.
pub struct CancelScope<'id, 'scope> {
    ctx: &'scope Context<'id>,
    id: u64,
    invariant: PhantomData<&'scope mut &'scope ()>,
}

impl<'id> CancelScope<'id, '_> {
    #[must_use]
    pub fn context(&self) -> &Context<'id> {
        self.ctx
    }

    /// # Panics
    ///
    /// Panics if this scope is no longer active.
    pub fn checkpoint(&self) {
        let active = self
            .ctx
            .0
            .inner
            .frames
            .borrow()
            .iter()
            .any(|frame| frame.id == self.id);
        assert!(active, "cancellation scope is no longer active");
        self.ctx.checkpoint();
    }
}

impl fmt::Debug for CancelScope<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CancelScope")
            .field("context", &self.ctx)
            .field("id", &self.id)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AstNode, Schedule, Set, SetSpace, UnionSet};
    #[cfg(feature = "polynomial")]
    use crate::{LocalSpace, QPolynomial};

    fn assert_single_context_path<'id, T>(
        ctx: Context<'id>,
        build: impl FnOnce(&Context<'id>) -> T,
    ) {
        assert_eq!(ctx.strong_count(), 1);
        let value = build(&ctx);
        assert_eq!(
            ctx.strong_count(),
            2,
            "object retained a duplicate context path"
        );

        let weak = Rc::downgrade(&ctx.0);
        drop(ctx);
        assert_eq!(weak.strong_count(), 1);
        assert!(weak.upgrade().is_some());

        drop(value);
        assert_eq!(weak.strong_count(), 0);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn generative_context_allocates_one_inner_and_tears_down_normally() {
        let before = lifecycle_counts();
        Context::with(|ctx| {
            assert_eq!(ctx.strong_count(), 1);
            let clone = ctx.clone();
            assert_eq!(ctx.strong_count(), 2);
            drop(clone);
            assert_eq!(ctx.strong_count(), 1);
        });
        let after = lifecycle_counts();
        assert_eq!(after.0 - before.0, 1);
        assert_eq!(after.1 - before.1, 1);
    }

    #[test]
    fn every_ownership_class_keeps_one_context_path_and_releases_it() {
        let before = lifecycle_counts();

        Context::with(|ctx| assert_single_context_path(ctx, |ctx| ctx.val(1)));
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| {
                Set::universe(SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap())
            });
        });
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| UnionSet::empty(ctx.params_space(0)));
        });
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| {
                Schedule::from_domain(UnionSet::empty(ctx.params_space(0)))
            });
        });
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| {
                Schedule::from_domain(UnionSet::empty(ctx.params_space(0)))
                    .root()
                    .into_owned()
            });
        });
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| ctx.ast_block(Vec::<AstNode<'_>>::new()));
        });
        #[cfg(feature = "polynomial")]
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| {
                QPolynomial::constant(LocalSpace::from_space(ctx.set_space(0, 1)), ctx.val(1))
            });
        });

        let expected = 6 + usize::from(cfg!(feature = "polynomial"));
        let after = lifecycle_counts();
        assert_eq!(after.0 - before.0, expected);
        assert_eq!(after.1 - before.1, expected);
    }
}
