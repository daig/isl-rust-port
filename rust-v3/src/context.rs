use crate::id::IdTable;
use core::fmt;
use core::marker::PhantomData;
use std::cell::{Cell, Ref, RefCell};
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

/// C-compatible context option values.
///
/// Builders configure the initial values passed to [`Context::with_options`]. A context keeps its
/// own mutable copy, so later setter calls are isolated from every other context.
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

macro_rules! context_option_builder {
    ($method:ident, $field:ident, $value_type:ty) => {
        #[must_use]
        pub fn $method(mut self, value: $value_type) -> Self {
            self.$field = value;
            self
        }
    };
}

impl ContextOptions {
    context_option_builder!(with_ast_always_print_block, ast_always_print_block, bool);
    context_option_builder!(with_ast_build_allow_else, ast_build_allow_else, bool);
    context_option_builder!(with_ast_build_allow_or, ast_build_allow_or, bool);
    context_option_builder!(
        with_ast_build_atomic_upper_bound,
        ast_build_atomic_upper_bound,
        bool
    );
    context_option_builder!(
        with_ast_build_detect_min_max,
        ast_build_detect_min_max,
        bool
    );
    context_option_builder!(
        with_ast_build_exploit_nested_bounds,
        ast_build_exploit_nested_bounds,
        bool
    );
    context_option_builder!(
        with_ast_build_group_coscheduled,
        ast_build_group_coscheduled,
        bool
    );
    context_option_builder!(with_ast_build_prefer_pdiv, ast_build_prefer_pdiv, bool);
    context_option_builder!(with_ast_build_scale_strides, ast_build_scale_strides, bool);
    context_option_builder!(with_ast_print_macro_once, ast_print_macro_once, bool);
    context_option_builder!(
        with_ast_print_outermost_block,
        ast_print_outermost_block,
        bool
    );
    context_option_builder!(
        with_coalesce_bounded_wrapping,
        coalesce_bounded_wrapping,
        bool
    );
    context_option_builder!(
        with_coalesce_preserve_locals,
        coalesce_preserve_locals,
        bool
    );
    context_option_builder!(with_gbr_only_first, gbr_only_first, bool);
    context_option_builder!(with_pip_symmetry, pip_symmetry, bool);
    context_option_builder!(
        with_schedule_carry_self_first,
        schedule_carry_self_first,
        bool
    );
    context_option_builder!(
        with_schedule_maximize_band_depth,
        schedule_maximize_band_depth,
        bool
    );
    context_option_builder!(
        with_schedule_maximize_coincidence,
        schedule_maximize_coincidence,
        bool
    );
    context_option_builder!(
        with_schedule_outer_coincidence,
        schedule_outer_coincidence,
        bool
    );
    context_option_builder!(
        with_schedule_separate_components,
        schedule_separate_components,
        bool
    );
    context_option_builder!(with_schedule_serialize_sccs, schedule_serialize_sccs, bool);
    context_option_builder!(with_schedule_split_scaled, schedule_split_scaled, bool);
    context_option_builder!(
        with_schedule_treat_coalescing,
        schedule_treat_coalescing,
        bool
    );
    context_option_builder!(
        with_schedule_whole_component,
        schedule_whole_component,
        bool
    );
    context_option_builder!(with_tile_scale_tile_loops, tile_scale_tile_loops, bool);
    context_option_builder!(with_tile_shift_point_loops, tile_shift_point_loops, bool);
    context_option_builder!(
        with_ast_build_separation_bounds,
        ast_build_separation_bounds,
        SeparationBounds
    );
    #[cfg(feature = "polynomial")]
    context_option_builder!(with_bound_algorithm, bound_algorithm, BoundAlgorithm);
    context_option_builder!(
        with_schedule_algorithm,
        schedule_algorithm,
        ScheduleAlgorithm
    );
    context_option_builder!(with_schedule_max_coefficient, schedule_max_coefficient, i32);
    context_option_builder!(
        with_schedule_max_constant_term,
        schedule_max_constant_term,
        i32
    );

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
    use super::{BoundAlgorithm, Context, ContextOptions, ScheduleAlgorithm, SeparationBounds};

    macro_rules! assert_getter {
        ($ctx:ident, $method:ident, $expected:expr) => {
            assert_eq!($ctx.$method(), $expected, stringify!($method));
        };
    }

    macro_rules! set_and_assert {
        ($ctx:ident, $setter:ident, $value:expr, $getter:ident) => {
            $ctx.$setter($value);
            assert_eq!($ctx.$getter(), $value, stringify!($setter));
        };
    }

    #[test]
    fn c_defaults_builders_getters_and_setters_are_exhaustive() {
        let defaults = ContextOptions::default();
        assert!(!defaults.ast_always_print_block);
        assert!(defaults.ast_build_allow_else);
        assert!(defaults.ast_build_allow_or);
        assert!(defaults.ast_build_atomic_upper_bound);
        assert!(!defaults.ast_build_detect_min_max);
        assert!(defaults.ast_build_exploit_nested_bounds);
        assert!(!defaults.ast_build_group_coscheduled);
        assert!(defaults.ast_build_prefer_pdiv);
        assert!(defaults.ast_build_scale_strides);
        assert!(!defaults.ast_print_macro_once);
        assert!(defaults.ast_print_outermost_block);
        assert!(defaults.coalesce_bounded_wrapping);
        assert!(!defaults.coalesce_preserve_locals);
        assert!(!defaults.gbr_only_first);
        assert!(defaults.pip_symmetry);
        assert!(defaults.schedule_carry_self_first);
        assert!(!defaults.schedule_maximize_band_depth);
        assert!(!defaults.schedule_maximize_coincidence);
        assert!(!defaults.schedule_outer_coincidence);
        assert!(defaults.schedule_separate_components);
        assert!(!defaults.schedule_serialize_sccs);
        assert!(defaults.schedule_split_scaled);
        assert!(defaults.schedule_treat_coalescing);
        assert!(!defaults.schedule_whole_component);
        assert!(defaults.tile_scale_tile_loops);
        assert!(defaults.tile_shift_point_loops);
        assert_eq!(
            defaults.ast_build_separation_bounds,
            SeparationBounds::Explicit
        );
        assert_eq!(defaults.bound_algorithm, BoundAlgorithm::Bernstein);
        assert_eq!(defaults.schedule_algorithm, ScheduleAlgorithm::Isl);
        assert_eq!(defaults.schedule_max_coefficient, -1);
        assert_eq!(defaults.schedule_max_constant_term, -1);
        assert_eq!(defaults.ast_iterator_type, "int");

        let configured = defaults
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
            .with_schedule_algorithm(ScheduleAlgorithm::Feautrier)
            .with_schedule_max_coefficient(3)
            .with_schedule_max_constant_term(4)
            .with_ast_iterator_type("long");
        #[cfg(feature = "polynomial")]
        let configured = configured.with_bound_algorithm(BoundAlgorithm::Range);

        Context::with_options(configured, |ctx| {
            assert_getter!(ctx, ast_always_print_block, true);
            assert_getter!(ctx, ast_build_allow_else, false);
            assert_getter!(ctx, ast_build_allow_or, false);
            assert_getter!(ctx, ast_build_atomic_upper_bound, false);
            assert_getter!(ctx, ast_build_detect_min_max, true);
            assert_getter!(ctx, ast_build_exploit_nested_bounds, false);
            assert_getter!(ctx, ast_build_group_coscheduled, true);
            assert_getter!(ctx, ast_build_prefer_pdiv, false);
            assert_getter!(ctx, ast_build_scale_strides, false);
            assert_getter!(ctx, ast_print_macro_once, true);
            assert_getter!(ctx, ast_print_outermost_block, false);
            assert_getter!(ctx, coalesce_bounded_wrapping, false);
            assert_getter!(ctx, coalesce_preserve_locals, true);
            assert_getter!(ctx, gbr_only_first, true);
            assert_getter!(ctx, pip_symmetry, false);
            assert_getter!(ctx, schedule_carry_self_first, false);
            assert_getter!(ctx, schedule_maximize_band_depth, true);
            assert_getter!(ctx, schedule_maximize_coincidence, true);
            assert_getter!(ctx, schedule_outer_coincidence, true);
            assert_getter!(ctx, schedule_separate_components, false);
            assert_getter!(ctx, schedule_serialize_sccs, true);
            assert_getter!(ctx, schedule_split_scaled, false);
            assert_getter!(ctx, schedule_treat_coalescing, false);
            assert_getter!(ctx, schedule_whole_component, true);
            assert_getter!(ctx, tile_scale_tile_loops, false);
            assert_getter!(ctx, tile_shift_point_loops, false);
            assert_getter!(ctx, ast_build_separation_bounds, SeparationBounds::Implicit);
            #[cfg(feature = "polynomial")]
            assert_getter!(ctx, bound_algorithm, BoundAlgorithm::Range);
            assert_getter!(ctx, schedule_algorithm, ScheduleAlgorithm::Feautrier);
            assert_getter!(ctx, schedule_max_coefficient, 3);
            assert_getter!(ctx, schedule_max_constant_term, 4);
            assert_eq!(&*ctx.ast_iterator_type(), "long");

            set_and_assert!(
                ctx,
                set_ast_always_print_block,
                false,
                ast_always_print_block
            );
            set_and_assert!(ctx, set_ast_build_allow_else, true, ast_build_allow_else);
            set_and_assert!(ctx, set_ast_build_allow_or, true, ast_build_allow_or);
            set_and_assert!(
                ctx,
                set_ast_build_atomic_upper_bound,
                true,
                ast_build_atomic_upper_bound
            );
            set_and_assert!(
                ctx,
                set_ast_build_detect_min_max,
                false,
                ast_build_detect_min_max
            );
            set_and_assert!(
                ctx,
                set_ast_build_exploit_nested_bounds,
                true,
                ast_build_exploit_nested_bounds
            );
            set_and_assert!(
                ctx,
                set_ast_build_group_coscheduled,
                false,
                ast_build_group_coscheduled
            );
            set_and_assert!(ctx, set_ast_build_prefer_pdiv, true, ast_build_prefer_pdiv);
            set_and_assert!(
                ctx,
                set_ast_build_scale_strides,
                true,
                ast_build_scale_strides
            );
            set_and_assert!(ctx, set_ast_print_macro_once, false, ast_print_macro_once);
            set_and_assert!(
                ctx,
                set_ast_print_outermost_block,
                true,
                ast_print_outermost_block
            );
            set_and_assert!(
                ctx,
                set_coalesce_bounded_wrapping,
                true,
                coalesce_bounded_wrapping
            );
            set_and_assert!(
                ctx,
                set_coalesce_preserve_locals,
                false,
                coalesce_preserve_locals
            );
            set_and_assert!(ctx, set_gbr_only_first, false, gbr_only_first);
            set_and_assert!(ctx, set_pip_symmetry, true, pip_symmetry);
            set_and_assert!(
                ctx,
                set_schedule_carry_self_first,
                true,
                schedule_carry_self_first
            );
            set_and_assert!(
                ctx,
                set_schedule_maximize_band_depth,
                false,
                schedule_maximize_band_depth
            );
            set_and_assert!(
                ctx,
                set_schedule_maximize_coincidence,
                false,
                schedule_maximize_coincidence
            );
            set_and_assert!(
                ctx,
                set_schedule_outer_coincidence,
                false,
                schedule_outer_coincidence
            );
            set_and_assert!(
                ctx,
                set_schedule_separate_components,
                true,
                schedule_separate_components
            );
            set_and_assert!(
                ctx,
                set_schedule_serialize_sccs,
                false,
                schedule_serialize_sccs
            );
            set_and_assert!(ctx, set_schedule_split_scaled, true, schedule_split_scaled);
            set_and_assert!(
                ctx,
                set_schedule_treat_coalescing,
                true,
                schedule_treat_coalescing
            );
            set_and_assert!(
                ctx,
                set_schedule_whole_component,
                false,
                schedule_whole_component
            );
            set_and_assert!(ctx, set_tile_scale_tile_loops, true, tile_scale_tile_loops);
            set_and_assert!(
                ctx,
                set_tile_shift_point_loops,
                true,
                tile_shift_point_loops
            );
            set_and_assert!(
                ctx,
                set_ast_build_separation_bounds,
                SeparationBounds::Explicit,
                ast_build_separation_bounds
            );
            #[cfg(feature = "polynomial")]
            set_and_assert!(
                ctx,
                set_bound_algorithm,
                BoundAlgorithm::Bernstein,
                bound_algorithm
            );
            set_and_assert!(
                ctx,
                set_schedule_algorithm,
                ScheduleAlgorithm::Isl,
                schedule_algorithm
            );
            set_and_assert!(
                ctx,
                set_schedule_max_coefficient,
                -1,
                schedule_max_coefficient
            );
            set_and_assert!(
                ctx,
                set_schedule_max_constant_term,
                -1,
                schedule_max_constant_term
            );
            ctx.set_ast_iterator_type("int");
            assert_eq!(&*ctx.ast_iterator_type(), "int");
        });
    }

    #[test]
    fn option_mutations_are_context_local() {
        Context::with(|left| {
            let left_alias = left.clone();
            Context::with(|right| {
                left.set_schedule_separate_components(false);
                left.set_ast_iterator_type("long");
                assert!(!left_alias.schedule_separate_components());
                assert_eq!(&*left_alias.ast_iterator_type(), "long");
                assert!(right.schedule_separate_components());
                assert_eq!(&*right.ast_iterator_type(), "int");
            });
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
    token: Option<Arc<AtomicBool>>,
    budget: Option<BudgetState>,
}

#[derive(Clone, Copy)]
struct BudgetState {
    limit: u64,
    consumed: u64,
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

macro_rules! context_option_accessors {
    ($getter:ident, $setter:ident, $field:ident, $value_type:ty) => {
        #[must_use]
        pub fn $getter(&self) -> $value_type {
            self.0.inner.options.borrow().$field
        }

        pub fn $setter(&self, value: $value_type) {
            self.0.inner.options.borrow_mut().$field = value;
        }
    };
}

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

    context_option_accessors!(
        ast_always_print_block,
        set_ast_always_print_block,
        ast_always_print_block,
        bool
    );
    context_option_accessors!(
        ast_build_allow_else,
        set_ast_build_allow_else,
        ast_build_allow_else,
        bool
    );
    context_option_accessors!(
        ast_build_allow_or,
        set_ast_build_allow_or,
        ast_build_allow_or,
        bool
    );
    context_option_accessors!(
        ast_build_atomic_upper_bound,
        set_ast_build_atomic_upper_bound,
        ast_build_atomic_upper_bound,
        bool
    );
    context_option_accessors!(
        ast_build_detect_min_max,
        set_ast_build_detect_min_max,
        ast_build_detect_min_max,
        bool
    );
    context_option_accessors!(
        ast_build_exploit_nested_bounds,
        set_ast_build_exploit_nested_bounds,
        ast_build_exploit_nested_bounds,
        bool
    );
    context_option_accessors!(
        ast_build_group_coscheduled,
        set_ast_build_group_coscheduled,
        ast_build_group_coscheduled,
        bool
    );
    context_option_accessors!(
        ast_build_prefer_pdiv,
        set_ast_build_prefer_pdiv,
        ast_build_prefer_pdiv,
        bool
    );
    context_option_accessors!(
        ast_build_scale_strides,
        set_ast_build_scale_strides,
        ast_build_scale_strides,
        bool
    );
    context_option_accessors!(
        ast_print_macro_once,
        set_ast_print_macro_once,
        ast_print_macro_once,
        bool
    );
    context_option_accessors!(
        ast_print_outermost_block,
        set_ast_print_outermost_block,
        ast_print_outermost_block,
        bool
    );
    context_option_accessors!(
        coalesce_bounded_wrapping,
        set_coalesce_bounded_wrapping,
        coalesce_bounded_wrapping,
        bool
    );
    context_option_accessors!(
        coalesce_preserve_locals,
        set_coalesce_preserve_locals,
        coalesce_preserve_locals,
        bool
    );
    context_option_accessors!(gbr_only_first, set_gbr_only_first, gbr_only_first, bool);
    context_option_accessors!(pip_symmetry, set_pip_symmetry, pip_symmetry, bool);
    context_option_accessors!(
        schedule_carry_self_first,
        set_schedule_carry_self_first,
        schedule_carry_self_first,
        bool
    );
    context_option_accessors!(
        schedule_maximize_band_depth,
        set_schedule_maximize_band_depth,
        schedule_maximize_band_depth,
        bool
    );
    context_option_accessors!(
        schedule_maximize_coincidence,
        set_schedule_maximize_coincidence,
        schedule_maximize_coincidence,
        bool
    );
    context_option_accessors!(
        schedule_outer_coincidence,
        set_schedule_outer_coincidence,
        schedule_outer_coincidence,
        bool
    );
    context_option_accessors!(
        schedule_separate_components,
        set_schedule_separate_components,
        schedule_separate_components,
        bool
    );
    context_option_accessors!(
        schedule_serialize_sccs,
        set_schedule_serialize_sccs,
        schedule_serialize_sccs,
        bool
    );
    context_option_accessors!(
        schedule_split_scaled,
        set_schedule_split_scaled,
        schedule_split_scaled,
        bool
    );
    context_option_accessors!(
        schedule_treat_coalescing,
        set_schedule_treat_coalescing,
        schedule_treat_coalescing,
        bool
    );
    context_option_accessors!(
        schedule_whole_component,
        set_schedule_whole_component,
        schedule_whole_component,
        bool
    );
    context_option_accessors!(
        tile_scale_tile_loops,
        set_tile_scale_tile_loops,
        tile_scale_tile_loops,
        bool
    );
    context_option_accessors!(
        tile_shift_point_loops,
        set_tile_shift_point_loops,
        tile_shift_point_loops,
        bool
    );
    context_option_accessors!(
        ast_build_separation_bounds,
        set_ast_build_separation_bounds,
        ast_build_separation_bounds,
        SeparationBounds
    );
    #[cfg(feature = "polynomial")]
    context_option_accessors!(
        bound_algorithm,
        set_bound_algorithm,
        bound_algorithm,
        BoundAlgorithm
    );
    context_option_accessors!(
        schedule_algorithm,
        set_schedule_algorithm,
        schedule_algorithm,
        ScheduleAlgorithm
    );
    context_option_accessors!(
        schedule_max_coefficient,
        set_schedule_max_coefficient,
        schedule_max_coefficient,
        i32
    );
    context_option_accessors!(
        schedule_max_constant_term,
        set_schedule_max_constant_term,
        schedule_max_constant_term,
        i32
    );

    #[must_use]
    pub fn ast_iterator_type(&self) -> Ref<'_, str> {
        Ref::map(self.0.inner.options.borrow(), |options| {
            options.ast_iterator_type.as_str()
        })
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

    /// Run `f` with a lexical cap on exact semantic work.
    ///
    /// # Errors
    ///
    /// Returns [`BudgetExceeded`] when a charged event crosses `budget`.
    #[cfg(panic = "unwind")]
    pub fn with_work_budget<T>(
        &self,
        budget: WorkBudget,
        f: impl for<'scope> FnOnce(&'scope WorkScope<'id, 'scope>) -> T,
    ) -> Result<T, BudgetExceeded> {
        self.run_work_scope(budget, f)
    }

    /// Run a fallible computation with a lexical cap on exact semantic work.
    ///
    /// # Errors
    ///
    /// Returns [`WorkScopeError::Exhausted`] when a charged event crosses
    /// `budget`, or [`WorkScopeError::User`] when `f` returns an error.
    #[cfg(panic = "unwind")]
    pub fn try_with_work_budget<T, E>(
        &self,
        budget: WorkBudget,
        f: impl for<'scope> FnOnce(&'scope WorkScope<'id, 'scope>) -> Result<T, E>,
    ) -> Result<T, WorkScopeError<E>> {
        match self.run_work_scope(budget, f) {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(error)) => Err(WorkScopeError::User(error)),
            Err(exhausted) => Err(WorkScopeError::Exhausted(exhausted)),
        }
    }

    #[cfg(panic = "unwind")]
    fn run_work_scope<T>(
        &self,
        budget: WorkBudget,
        f: impl for<'scope> FnOnce(&'scope WorkScope<'id, 'scope>) -> T,
    ) -> Result<T, BudgetExceeded> {
        let id = self.0.inner.next_scope.get();
        self.0
            .inner
            .next_scope
            .set(id.checked_add(1).expect("scope id overflow"));
        self.0.inner.frames.borrow_mut().push(OperationFrame {
            id,
            token: None,
            budget: Some(BudgetState {
                limit: budget.limit,
                consumed: 0,
            }),
        });

        let guard = FrameGuard { ctx: self, id };
        let scope = WorkScope {
            ctx: self,
            id,
            invariant: PhantomData,
        };
        let outcome = catch_unwind(AssertUnwindSafe(|| f(&scope)));
        drop(guard);

        match outcome {
            Ok(value) => Ok(value),
            Err(payload) => match payload.downcast::<BudgetPanic>() {
                Ok(exhausted) if exhausted.scope_id == id => Err(exhausted.error),
                Ok(exhausted) => resume_unwind(exhausted),
                Err(other) => resume_unwind(other),
            },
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
            token,
            budget: None,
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

    /// Observe cancellation, then charge one Rust semantic work event to every
    /// active lexical budget.
    pub(crate) fn charge_work(&self) {
        self.checkpoint();
        let exhausted = {
            let mut frames = self.0.inner.frames.borrow_mut();
            let mut outermost = None;
            for frame in frames.iter_mut() {
                let Some(budget) = frame.budget.as_mut() else {
                    continue;
                };
                let previous = budget.consumed;
                budget.consumed = budget.consumed.saturating_add(1);
                if outermost.is_none() && previous >= budget.limit {
                    outermost = Some((
                        frame.id,
                        BudgetExceeded {
                            limit: budget.limit,
                            consumed: budget.consumed,
                        },
                    ));
                }
            }
            outermost
        };
        if let Some((scope_id, error)) = exhausted {
            #[cfg(panic = "unwind")]
            panic_any(BudgetPanic { scope_id, error });
            #[cfg(panic = "abort")]
            {
                let _ = scope_id;
                panic_any(error);
            }
        }
    }

    pub(crate) fn checkpoint(&self) {
        assert!(!self.0.inner.aborted.get(), "context is aborted");
        let cancelled = {
            let frames = self.0.inner.frames.borrow();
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

#[cfg(panic = "unwind")]
#[derive(Debug)]
struct BudgetPanic {
    scope_id: u64,
    error: BudgetExceeded,
}

/// A context-free cap on charged Rust semantic work events.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct WorkBudget {
    limit: u64,
}

impl WorkBudget {
    #[must_use]
    pub const fn new(limit: u64) -> Self {
        Self { limit }
    }

    #[must_use]
    pub const fn limit(self) -> u64 {
        self.limit
    }
}

/// A charged semantic event crossed a lexical work budget.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct BudgetExceeded {
    limit: u64,
    consumed: u64,
}

impl BudgetExceeded {
    #[must_use]
    pub const fn limit(self) -> u64 {
        self.limit
    }

    #[must_use]
    pub const fn consumed(self) -> u64 {
        self.consumed
    }
}

impl fmt::Display for BudgetExceeded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "work budget {} exceeded after {} charged events",
            self.limit, self.consumed
        )
    }
}

impl std::error::Error for BudgetExceeded {}

/// User error or budget exhaustion from a fallible scoped computation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WorkScopeError<E> {
    Exhausted(BudgetExceeded),
    User(E),
}

impl<E: fmt::Display> fmt::Display for WorkScopeError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Exhausted(error) => error.fmt(f),
            Self::User(error) => error.fmt(f),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for WorkScopeError<E> {}

/// Lexically binds exact semantic work to an active budget scope.
pub struct WorkScope<'id, 'scope> {
    ctx: &'scope Context<'id>,
    id: u64,
    invariant: PhantomData<&'scope mut &'scope ()>,
}

impl<'id> WorkScope<'id, '_> {
    #[must_use]
    pub fn context(&self) -> &Context<'id> {
        self.ctx
    }

    /// Return the saturating number of charged events still available.
    ///
    /// # Panics
    ///
    /// Panics if this scope is no longer active.
    #[must_use]
    pub fn remaining(&self) -> u64 {
        self.ctx
            .0
            .inner
            .frames
            .borrow()
            .iter()
            .find(|frame| frame.id == self.id)
            .and_then(|frame| frame.budget)
            .map(|budget| budget.limit.saturating_sub(budget.consumed))
            .expect("work scope is no longer active")
    }

    /// Observe cancellation while confirming that this scope is active.
    ///
    /// # Panics
    ///
    /// Panics if this scope is no longer active or its context is aborted.
    pub fn checkpoint(&self) {
        let active = self
            .ctx
            .0
            .inner
            .frames
            .borrow()
            .iter()
            .any(|frame| frame.id == self.id && frame.budget.is_some());
        assert!(active, "work scope is no longer active");
        self.ctx.checkpoint();
    }
}

impl fmt::Debug for WorkScope<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkScope")
            .field("context", &self.ctx)
            .field("id", &self.id)
            .field("remaining", &self.remaining())
            .finish_non_exhaustive()
    }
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
                QPolynomial::constant(LocalSpace::from(ctx.set_space(0, 1)), ctx.val(1))
            });
        });

        let expected = 6 + usize::from(cfg!(feature = "polynomial"));
        let after = lifecycle_counts();
        assert_eq!(after.0 - before.0, expected);
        assert_eq!(after.1 - before.1, expected);
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn work_budget_zero_exact_and_one_over_boundaries() {
        Context::with(|ctx| {
            let zero = ctx
                .with_work_budget(WorkBudget::new(0), |scope| {
                    assert_eq!(scope.remaining(), 0);
                    ctx.charge_work();
                })
                .unwrap_err();
            assert_eq!(
                zero,
                BudgetExceeded {
                    limit: 0,
                    consumed: 1
                }
            );

            ctx.with_work_budget(WorkBudget::new(2), |scope| {
                ctx.charge_work();
                assert_eq!(scope.remaining(), 1);
                ctx.charge_work();
                assert_eq!(scope.remaining(), 0);
            })
            .unwrap();

            let one_over = ctx
                .with_work_budget(WorkBudget::new(2), |_| {
                    ctx.charge_work();
                    ctx.charge_work();
                    ctx.charge_work();
                })
                .unwrap_err();
            assert_eq!(
                one_over,
                BudgetExceeded {
                    limit: 2,
                    consumed: 3,
                }
            );
        });
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn nested_work_scopes_restore_and_outermost_exhaustion_wins() {
        Context::with(|ctx| {
            let outer = ctx
                .with_work_budget(WorkBudget::new(1), |_| {
                    ctx.charge_work();
                    let _ = ctx.with_work_budget(WorkBudget::new(0), |_| {
                        ctx.charge_work();
                    });
                })
                .unwrap_err();
            assert_eq!(
                outer,
                BudgetExceeded {
                    limit: 1,
                    consumed: 2,
                }
            );

            let user = ctx
                .try_with_work_budget(WorkBudget::new(1), |_| Err::<(), _>("user"))
                .unwrap_err();
            assert_eq!(user, WorkScopeError::User("user"));

            let panic = catch_unwind(AssertUnwindSafe(|| {
                let _ = ctx.with_work_budget(WorkBudget::new(1), |_| {
                    panic!("user panic");
                });
            }));
            assert!(panic.is_err());

            ctx.with_work_budget(WorkBudget::new(1), |scope| {
                assert_eq!(scope.remaining(), 1);
                scope.checkpoint();
                ctx.charge_work();
            })
            .unwrap();
        });
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn cancellation_crosses_work_scope_without_swallowing_payload() {
        Context::with(|ctx| {
            let token = ctx.cancel_token();
            let result = ctx.with_cancellation(&token, |_| {
                let nested = ctx.with_work_budget(WorkBudget::new(1), |_| {
                    token.cancel();
                    ctx.charge_work();
                });
                unreachable!("cancellation must unwind through the budget scope: {nested:?}");
            });
            assert_eq!(
                result,
                Err(Cancelled {
                    kind: CancelKind::TokenCancelled,
                })
            );

            ctx.with_work_budget(WorkBudget::new(1), |_| ctx.charge_work())
                .unwrap();
        });
    }
}
