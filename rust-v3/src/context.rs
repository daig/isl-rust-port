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

/// Error returned when configuring an option whose consuming algorithm is not implemented.
///
/// The option remains queryable at its C-compatible default, but accepting a changed value would
/// create a silent no-op. Configuration is rejected until the corresponding scheduler, AST
/// generator, coalescer, or polynomial-bound algorithm consumes it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InactiveOptionError {
    setter: &'static str,
}

impl InactiveOptionError {
    const fn new(setter: &'static str) -> Self {
        Self { setter }
    }

    /// Name of the rejected builder or setter.
    #[must_use]
    pub const fn setter(self) -> &'static str {
        self.setter
    }
}

impl fmt::Display for InactiveOptionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "context option configuration through `{}` is inactive",
            self.setter
        )
    }
}

impl std::error::Error for InactiveOptionError {}

/// C-compatible context option defaults.
///
/// The native port does not yet contain the algorithms that consume these options. Each `with_*`
/// builder and `Context::set_*` method therefore returns [`InactiveOptionError`] instead of
/// accepting configuration that would silently do nothing.
///
/// ```
/// use isl::ContextOptions;
///
/// let error = ContextOptions::default()
///     .with_schedule_serialize_sccs(true)
///     .unwrap_err();
/// assert_eq!(error.setter(), "with_schedule_serialize_sccs");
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
    pub fn with_ast_always_print_block(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_always_print_block
        )))
    }

    #[must_use]
    pub fn with_ast_build_allow_else(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_allow_else
        )))
    }

    #[must_use]
    pub fn with_ast_build_allow_or(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_allow_or
        )))
    }

    #[must_use]
    pub fn with_ast_build_atomic_upper_bound(
        self,
        _value: bool,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_atomic_upper_bound
        )))
    }

    #[must_use]
    pub fn with_ast_build_detect_min_max(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_detect_min_max
        )))
    }

    #[must_use]
    pub fn with_ast_build_exploit_nested_bounds(
        self,
        _value: bool,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_exploit_nested_bounds
        )))
    }

    #[must_use]
    pub fn with_ast_build_group_coscheduled(
        self,
        _value: bool,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_group_coscheduled
        )))
    }

    #[must_use]
    pub fn with_ast_build_prefer_pdiv(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_prefer_pdiv
        )))
    }

    #[must_use]
    pub fn with_ast_build_scale_strides(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_scale_strides
        )))
    }

    #[must_use]
    pub fn with_ast_print_macro_once(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_print_macro_once
        )))
    }

    #[must_use]
    pub fn with_ast_print_outermost_block(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_print_outermost_block
        )))
    }

    #[must_use]
    pub fn with_coalesce_bounded_wrapping(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_coalesce_bounded_wrapping
        )))
    }

    #[must_use]
    pub fn with_coalesce_preserve_locals(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_coalesce_preserve_locals
        )))
    }

    #[must_use]
    pub fn with_gbr_only_first(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(with_gbr_only_first)))
    }

    #[must_use]
    pub fn with_pip_symmetry(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(with_pip_symmetry)))
    }

    #[must_use]
    pub fn with_schedule_carry_self_first(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_carry_self_first
        )))
    }

    #[must_use]
    pub fn with_schedule_maximize_band_depth(
        self,
        _value: bool,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_maximize_band_depth
        )))
    }

    #[must_use]
    pub fn with_schedule_maximize_coincidence(
        self,
        _value: bool,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_maximize_coincidence
        )))
    }

    #[must_use]
    pub fn with_schedule_outer_coincidence(
        self,
        _value: bool,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_outer_coincidence
        )))
    }

    #[must_use]
    pub fn with_schedule_separate_components(
        self,
        _value: bool,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_separate_components
        )))
    }

    #[must_use]
    pub fn with_schedule_serialize_sccs(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_serialize_sccs
        )))
    }

    #[must_use]
    pub fn with_schedule_split_scaled(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_split_scaled
        )))
    }

    #[must_use]
    pub fn with_schedule_treat_coalescing(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_treat_coalescing
        )))
    }

    #[must_use]
    pub fn with_schedule_whole_component(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_whole_component
        )))
    }

    #[must_use]
    pub fn with_tile_scale_tile_loops(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_tile_scale_tile_loops
        )))
    }

    #[must_use]
    pub fn with_tile_shift_point_loops(self, _value: bool) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_tile_shift_point_loops
        )))
    }

    #[must_use]
    pub fn with_ast_build_separation_bounds(
        self,
        _value: SeparationBounds,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_ast_build_separation_bounds
        )))
    }

    #[cfg(feature = "polynomial")]
    #[must_use]
    pub fn with_bound_algorithm(self, _value: BoundAlgorithm) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(with_bound_algorithm)))
    }

    #[must_use]
    pub fn with_schedule_algorithm(
        self,
        _value: ScheduleAlgorithm,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_algorithm
        )))
    }

    #[must_use]
    pub fn with_schedule_max_coefficient(self, _value: i32) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_max_coefficient
        )))
    }

    #[must_use]
    pub fn with_schedule_max_constant_term(self, _value: i32) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            with_schedule_max_constant_term
        )))
    }

    #[must_use]
    pub fn with_ast_iterator_type(
        self,
        _value: impl Into<String>,
    ) -> Result<Self, InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(with_ast_iterator_type)))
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
        BoundAlgorithm, Context, ContextOptions, InactiveOptionError, ScheduleAlgorithm,
        SeparationBounds,
    };

    fn assert_inactive(error: InactiveOptionError, setter: &'static str) {
        assert_eq!(error.setter(), setter);
        assert_eq!(
            error.to_string(),
            format!("context option configuration through `{setter}` is inactive")
        );
    }

    #[test]
    fn c_defaults_and_inactive_mutations_are_exhaustive() {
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

        macro_rules! builder_is_inactive {
            ($method:ident, $value:expr) => {
                assert_inactive(
                    ContextOptions::default().$method($value).unwrap_err(),
                    stringify!($method),
                );
            };
        }
        builder_is_inactive!(with_ast_always_print_block, true);
        builder_is_inactive!(with_ast_build_allow_else, false);
        builder_is_inactive!(with_ast_build_allow_or, false);
        builder_is_inactive!(with_ast_build_atomic_upper_bound, false);
        builder_is_inactive!(with_ast_build_detect_min_max, true);
        builder_is_inactive!(with_ast_build_exploit_nested_bounds, false);
        builder_is_inactive!(with_ast_build_group_coscheduled, true);
        builder_is_inactive!(with_ast_build_prefer_pdiv, false);
        builder_is_inactive!(with_ast_build_scale_strides, false);
        builder_is_inactive!(with_ast_print_macro_once, true);
        builder_is_inactive!(with_ast_print_outermost_block, false);
        builder_is_inactive!(with_coalesce_bounded_wrapping, false);
        builder_is_inactive!(with_coalesce_preserve_locals, true);
        builder_is_inactive!(with_gbr_only_first, true);
        builder_is_inactive!(with_pip_symmetry, false);
        builder_is_inactive!(with_schedule_carry_self_first, false);
        builder_is_inactive!(with_schedule_maximize_band_depth, true);
        builder_is_inactive!(with_schedule_maximize_coincidence, true);
        builder_is_inactive!(with_schedule_outer_coincidence, true);
        builder_is_inactive!(with_schedule_separate_components, false);
        builder_is_inactive!(with_schedule_serialize_sccs, true);
        builder_is_inactive!(with_schedule_split_scaled, false);
        builder_is_inactive!(with_schedule_treat_coalescing, false);
        builder_is_inactive!(with_schedule_whole_component, true);
        builder_is_inactive!(with_tile_scale_tile_loops, false);
        builder_is_inactive!(with_tile_shift_point_loops, false);
        builder_is_inactive!(with_ast_build_separation_bounds, SeparationBounds::Implicit);
        #[cfg(feature = "polynomial")]
        builder_is_inactive!(with_bound_algorithm, BoundAlgorithm::Range);
        builder_is_inactive!(with_schedule_algorithm, ScheduleAlgorithm::Feautrier);
        builder_is_inactive!(with_schedule_max_coefficient, 3);
        builder_is_inactive!(with_schedule_max_constant_term, 4);
        builder_is_inactive!(with_ast_iterator_type, "long");

        Context::with_options(defaults, |ctx| {
            macro_rules! getter {
                ($method:ident, $expected:expr) => {
                    assert_eq!(ctx.$method(), $expected, stringify!($method));
                };
            }
            getter!(ast_always_print_block, false);
            getter!(ast_build_allow_else, true);
            getter!(ast_build_allow_or, true);
            getter!(ast_build_atomic_upper_bound, true);
            getter!(ast_build_detect_min_max, false);
            getter!(ast_build_exploit_nested_bounds, true);
            getter!(ast_build_group_coscheduled, false);
            getter!(ast_build_prefer_pdiv, true);
            getter!(ast_build_scale_strides, true);
            getter!(ast_print_macro_once, false);
            getter!(ast_print_outermost_block, true);
            getter!(coalesce_bounded_wrapping, true);
            getter!(coalesce_preserve_locals, false);
            getter!(gbr_only_first, false);
            getter!(pip_symmetry, true);
            getter!(schedule_carry_self_first, true);
            getter!(schedule_maximize_band_depth, false);
            getter!(schedule_maximize_coincidence, false);
            getter!(schedule_outer_coincidence, false);
            getter!(schedule_separate_components, true);
            getter!(schedule_serialize_sccs, false);
            getter!(schedule_split_scaled, true);
            getter!(schedule_treat_coalescing, true);
            getter!(schedule_whole_component, false);
            getter!(tile_scale_tile_loops, true);
            getter!(tile_shift_point_loops, true);
            getter!(ast_build_separation_bounds, SeparationBounds::Explicit);
            #[cfg(feature = "polynomial")]
            getter!(bound_algorithm, BoundAlgorithm::Bernstein);
            getter!(schedule_algorithm, ScheduleAlgorithm::Isl);
            getter!(schedule_max_coefficient, -1);
            getter!(schedule_max_constant_term, -1);
            getter!(ast_iterator_type, "int");

            macro_rules! setter_is_inactive {
                ($setter:ident, $value:expr, $getter:ident, $expected:expr) => {
                    assert_inactive(ctx.$setter($value).unwrap_err(), stringify!($setter));
                    assert_eq!(ctx.$getter(), $expected, stringify!($setter));
                };
            }
            setter_is_inactive!(
                set_ast_always_print_block,
                true,
                ast_always_print_block,
                false
            );
            setter_is_inactive!(set_ast_build_allow_else, false, ast_build_allow_else, true);
            setter_is_inactive!(set_ast_build_allow_or, false, ast_build_allow_or, true);
            setter_is_inactive!(
                set_ast_build_atomic_upper_bound,
                false,
                ast_build_atomic_upper_bound,
                true
            );
            setter_is_inactive!(
                set_ast_build_detect_min_max,
                true,
                ast_build_detect_min_max,
                false
            );
            setter_is_inactive!(
                set_ast_build_exploit_nested_bounds,
                false,
                ast_build_exploit_nested_bounds,
                true
            );
            setter_is_inactive!(
                set_ast_build_group_coscheduled,
                true,
                ast_build_group_coscheduled,
                false
            );
            setter_is_inactive!(
                set_ast_build_prefer_pdiv,
                false,
                ast_build_prefer_pdiv,
                true
            );
            setter_is_inactive!(
                set_ast_build_scale_strides,
                false,
                ast_build_scale_strides,
                true
            );
            setter_is_inactive!(set_ast_print_macro_once, true, ast_print_macro_once, false);
            setter_is_inactive!(
                set_ast_print_outermost_block,
                false,
                ast_print_outermost_block,
                true
            );
            setter_is_inactive!(
                set_coalesce_bounded_wrapping,
                false,
                coalesce_bounded_wrapping,
                true
            );
            setter_is_inactive!(
                set_coalesce_preserve_locals,
                true,
                coalesce_preserve_locals,
                false
            );
            setter_is_inactive!(set_gbr_only_first, true, gbr_only_first, false);
            setter_is_inactive!(set_pip_symmetry, false, pip_symmetry, true);
            setter_is_inactive!(
                set_schedule_carry_self_first,
                false,
                schedule_carry_self_first,
                true
            );
            setter_is_inactive!(
                set_schedule_maximize_band_depth,
                true,
                schedule_maximize_band_depth,
                false
            );
            setter_is_inactive!(
                set_schedule_maximize_coincidence,
                true,
                schedule_maximize_coincidence,
                false
            );
            setter_is_inactive!(
                set_schedule_outer_coincidence,
                true,
                schedule_outer_coincidence,
                false
            );
            setter_is_inactive!(
                set_schedule_separate_components,
                false,
                schedule_separate_components,
                true
            );
            setter_is_inactive!(
                set_schedule_serialize_sccs,
                true,
                schedule_serialize_sccs,
                false
            );
            setter_is_inactive!(
                set_schedule_split_scaled,
                false,
                schedule_split_scaled,
                true
            );
            setter_is_inactive!(
                set_schedule_treat_coalescing,
                false,
                schedule_treat_coalescing,
                true
            );
            setter_is_inactive!(
                set_schedule_whole_component,
                true,
                schedule_whole_component,
                false
            );
            setter_is_inactive!(
                set_tile_scale_tile_loops,
                false,
                tile_scale_tile_loops,
                true
            );
            setter_is_inactive!(
                set_tile_shift_point_loops,
                false,
                tile_shift_point_loops,
                true
            );
            setter_is_inactive!(
                set_ast_build_separation_bounds,
                SeparationBounds::Implicit,
                ast_build_separation_bounds,
                SeparationBounds::Explicit
            );
            #[cfg(feature = "polynomial")]
            setter_is_inactive!(
                set_bound_algorithm,
                BoundAlgorithm::Range,
                bound_algorithm,
                BoundAlgorithm::Bernstein
            );
            setter_is_inactive!(
                set_schedule_algorithm,
                ScheduleAlgorithm::Feautrier,
                schedule_algorithm,
                ScheduleAlgorithm::Isl
            );
            setter_is_inactive!(
                set_schedule_max_coefficient,
                3,
                schedule_max_coefficient,
                -1
            );
            setter_is_inactive!(
                set_schedule_max_constant_term,
                4,
                schedule_max_constant_term,
                -1
            );
            setter_is_inactive!(set_ast_iterator_type, "long", ast_iterator_type, "int");
        });

        Context::with(|left| {
            Context::with(|right| {
                assert!(left.schedule_separate_components());
                assert!(right.schedule_separate_components());
            });
        });
    }
}

pub(crate) type Invariant<'id> = PhantomData<Cell<&'id ()>>;

pub(crate) struct CtxInner {
    identity: u64,
    options: ContextOptions,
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
                options: options,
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
        self.0.inner.options.ast_always_print_block
    }

    pub fn set_ast_always_print_block(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_always_print_block
        )))
    }

    #[must_use]
    pub fn ast_build_allow_else(&self) -> bool {
        self.0.inner.options.ast_build_allow_else
    }

    pub fn set_ast_build_allow_else(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_build_allow_else
        )))
    }

    #[must_use]
    pub fn ast_build_allow_or(&self) -> bool {
        self.0.inner.options.ast_build_allow_or
    }

    pub fn set_ast_build_allow_or(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(set_ast_build_allow_or)))
    }

    #[must_use]
    pub fn ast_build_atomic_upper_bound(&self) -> bool {
        self.0.inner.options.ast_build_atomic_upper_bound
    }

    pub fn set_ast_build_atomic_upper_bound(
        &self,
        _value: bool,
    ) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_build_atomic_upper_bound
        )))
    }

    #[must_use]
    pub fn ast_build_detect_min_max(&self) -> bool {
        self.0.inner.options.ast_build_detect_min_max
    }

    pub fn set_ast_build_detect_min_max(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_build_detect_min_max
        )))
    }

    #[must_use]
    pub fn ast_build_exploit_nested_bounds(&self) -> bool {
        self.0.inner.options.ast_build_exploit_nested_bounds
    }

    pub fn set_ast_build_exploit_nested_bounds(
        &self,
        _value: bool,
    ) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_build_exploit_nested_bounds
        )))
    }

    #[must_use]
    pub fn ast_build_group_coscheduled(&self) -> bool {
        self.0.inner.options.ast_build_group_coscheduled
    }

    pub fn set_ast_build_group_coscheduled(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_build_group_coscheduled
        )))
    }

    #[must_use]
    pub fn ast_build_prefer_pdiv(&self) -> bool {
        self.0.inner.options.ast_build_prefer_pdiv
    }

    pub fn set_ast_build_prefer_pdiv(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_build_prefer_pdiv
        )))
    }

    #[must_use]
    pub fn ast_build_scale_strides(&self) -> bool {
        self.0.inner.options.ast_build_scale_strides
    }

    pub fn set_ast_build_scale_strides(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_build_scale_strides
        )))
    }

    #[must_use]
    pub fn ast_print_macro_once(&self) -> bool {
        self.0.inner.options.ast_print_macro_once
    }

    pub fn set_ast_print_macro_once(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_print_macro_once
        )))
    }

    #[must_use]
    pub fn ast_print_outermost_block(&self) -> bool {
        self.0.inner.options.ast_print_outermost_block
    }

    pub fn set_ast_print_outermost_block(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_print_outermost_block
        )))
    }

    #[must_use]
    pub fn coalesce_bounded_wrapping(&self) -> bool {
        self.0.inner.options.coalesce_bounded_wrapping
    }

    pub fn set_coalesce_bounded_wrapping(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_coalesce_bounded_wrapping
        )))
    }

    #[must_use]
    pub fn coalesce_preserve_locals(&self) -> bool {
        self.0.inner.options.coalesce_preserve_locals
    }

    pub fn set_coalesce_preserve_locals(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_coalesce_preserve_locals
        )))
    }

    #[must_use]
    pub fn gbr_only_first(&self) -> bool {
        self.0.inner.options.gbr_only_first
    }

    pub fn set_gbr_only_first(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(set_gbr_only_first)))
    }

    #[must_use]
    pub fn pip_symmetry(&self) -> bool {
        self.0.inner.options.pip_symmetry
    }

    pub fn set_pip_symmetry(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(set_pip_symmetry)))
    }

    #[must_use]
    pub fn schedule_carry_self_first(&self) -> bool {
        self.0.inner.options.schedule_carry_self_first
    }

    pub fn set_schedule_carry_self_first(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_carry_self_first
        )))
    }

    #[must_use]
    pub fn schedule_maximize_band_depth(&self) -> bool {
        self.0.inner.options.schedule_maximize_band_depth
    }

    pub fn set_schedule_maximize_band_depth(
        &self,
        _value: bool,
    ) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_maximize_band_depth
        )))
    }

    #[must_use]
    pub fn schedule_maximize_coincidence(&self) -> bool {
        self.0.inner.options.schedule_maximize_coincidence
    }

    pub fn set_schedule_maximize_coincidence(
        &self,
        _value: bool,
    ) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_maximize_coincidence
        )))
    }

    #[must_use]
    pub fn schedule_outer_coincidence(&self) -> bool {
        self.0.inner.options.schedule_outer_coincidence
    }

    pub fn set_schedule_outer_coincidence(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_outer_coincidence
        )))
    }

    #[must_use]
    pub fn schedule_separate_components(&self) -> bool {
        self.0.inner.options.schedule_separate_components
    }

    pub fn set_schedule_separate_components(
        &self,
        _value: bool,
    ) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_separate_components
        )))
    }

    #[must_use]
    pub fn schedule_serialize_sccs(&self) -> bool {
        self.0.inner.options.schedule_serialize_sccs
    }

    pub fn set_schedule_serialize_sccs(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_serialize_sccs
        )))
    }

    #[must_use]
    pub fn schedule_split_scaled(&self) -> bool {
        self.0.inner.options.schedule_split_scaled
    }

    pub fn set_schedule_split_scaled(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_split_scaled
        )))
    }

    #[must_use]
    pub fn schedule_treat_coalescing(&self) -> bool {
        self.0.inner.options.schedule_treat_coalescing
    }

    pub fn set_schedule_treat_coalescing(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_treat_coalescing
        )))
    }

    #[must_use]
    pub fn schedule_whole_component(&self) -> bool {
        self.0.inner.options.schedule_whole_component
    }

    pub fn set_schedule_whole_component(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_whole_component
        )))
    }

    #[must_use]
    pub fn tile_scale_tile_loops(&self) -> bool {
        self.0.inner.options.tile_scale_tile_loops
    }

    pub fn set_tile_scale_tile_loops(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_tile_scale_tile_loops
        )))
    }

    #[must_use]
    pub fn tile_shift_point_loops(&self) -> bool {
        self.0.inner.options.tile_shift_point_loops
    }

    pub fn set_tile_shift_point_loops(&self, _value: bool) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_tile_shift_point_loops
        )))
    }

    #[must_use]
    pub fn ast_build_separation_bounds(&self) -> SeparationBounds {
        self.0.inner.options.ast_build_separation_bounds
    }

    pub fn set_ast_build_separation_bounds(
        &self,
        _value: SeparationBounds,
    ) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_ast_build_separation_bounds
        )))
    }

    #[cfg(feature = "polynomial")]
    #[must_use]
    pub fn bound_algorithm(&self) -> BoundAlgorithm {
        self.0.inner.options.bound_algorithm
    }

    #[cfg(feature = "polynomial")]
    pub fn set_bound_algorithm(&self, _value: BoundAlgorithm) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(set_bound_algorithm)))
    }

    #[must_use]
    pub fn schedule_algorithm(&self) -> ScheduleAlgorithm {
        self.0.inner.options.schedule_algorithm
    }

    pub fn set_schedule_algorithm(
        &self,
        _value: ScheduleAlgorithm,
    ) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(set_schedule_algorithm)))
    }

    #[must_use]
    pub fn schedule_max_coefficient(&self) -> i32 {
        self.0.inner.options.schedule_max_coefficient
    }

    pub fn set_schedule_max_coefficient(&self, _value: i32) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_max_coefficient
        )))
    }

    #[must_use]
    pub fn schedule_max_constant_term(&self) -> i32 {
        self.0.inner.options.schedule_max_constant_term
    }

    pub fn set_schedule_max_constant_term(&self, _value: i32) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(
            set_schedule_max_constant_term
        )))
    }

    #[must_use]
    pub fn ast_iterator_type(&self) -> &str {
        &self.0.inner.options.ast_iterator_type
    }

    pub fn set_ast_iterator_type(
        &self,
        _value: impl Into<String>,
    ) -> Result<(), InactiveOptionError> {
        Err(InactiveOptionError::new(stringify!(set_ast_iterator_type)))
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
                QPolynomial::constant(LocalSpace::from(ctx.set_space(0, 1)), ctx.val(1))
            });
        });

        let expected = 6 + usize::from(cfg!(feature = "polynomial"));
        let after = lifecycle_counts();
        assert_eq!(after.0 - before.0, expected);
        assert_eq!(after.1 - before.1, expected);
    }
}
