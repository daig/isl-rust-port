use crate::id::IdTable;
use crate::{IslError, IslResult};
use core::fmt;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_CONTEXT_ID: AtomicU64 = AtomicU64::new(1);

// The lower bits identify the active generation even before cancellation.
const ABORTED_BIT: u64 = 1 << 63;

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

/// Algorithm used to compute polynomial bounds.
#[cfg(feature = "polynomial")]
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum BoundAlgorithm {
    Bernstein = 0,
    Range = 1,
}

/// Strategy for handling the parametric integer programming context tableau.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum PipContext {
    Gbr = 0,
    Lexmin = 1,
}

/// Frequency of generalized basis reduction.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum GbrMode {
    Never = 0,
    Once = 1,
    Always = 2,
}

/// Algorithm used to compute transitive closures.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ClosureAlgorithm {
    Isl = 0,
    Box = 1,
}

/// Algorithm used to compute convex hulls.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ConvexHullAlgorithm {
    Wrap = 0,
    FourierMotzkin = 1,
}

/// Action to take when an isl error is detected.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum OnError {
    Warn = 0,
    Continue = 1,
    Abort = 2,
}

/// Recursion used for Bernstein expansion.
#[cfg(feature = "polynomial")]
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum BernsteinRecurse {
    None = 0,
    Factors = 1,
    Intervals = 2,
    Full = 3,
}

macro_rules! define_context_options {
    ($( $(#[$attribute:meta])* $field:ident: $type:ty = $default:expr, $with:ident, $set:ident; )*) => {
        /// Context configuration with defaults matching C isl.
        ///
        /// Use the builders before creating a context, or change the options on a live context.
        /// Changes made through any context handle are visible through its clones.
        ///
        /// ```
        /// use isl::{Context, ContextOptions};
        ///
        /// let options = ContextOptions::default().with_schedule_serialize_sccs(true);
        /// let ctx = Context::with_options(options);
        /// assert!(ctx.schedule_serialize_sccs());
        /// ctx.set_schedule_serialize_sccs(false);
        /// assert!(!ctx.schedule_serialize_sccs());
        /// ```
        #[derive(Clone, Debug, Eq, PartialEq)]
        #[allow(clippy::struct_excessive_bools, reason = "C isl exposes independent boolean options")]
        pub struct ContextOptions {
            $(
                $(#[$attribute])*
                $field: $type,
            )*
            ast_iterator_type: String,
            max_operations: u64,
        }

        impl Default for ContextOptions {
            fn default() -> Self {
                Self {
                    $(
                        $(#[$attribute])*
                        $field: $default,
                    )*
                    ast_iterator_type: String::from("int"),
                    max_operations: 0,
                }
            }
        }

        impl ContextOptions {
            $(
                $(#[$attribute])*
                #[must_use]
                pub fn $field(&self) -> $type {
                    self.$field
                }

                $(#[$attribute])*
                #[must_use]
                pub fn $with(mut self, value: $type) -> Self {
                    self.$field = value;
                    self
                }
            )*
        }

        impl Context {
            $(
                $(#[$attribute])*
                #[must_use]
                pub fn $field(&self) -> $type {
                    self.0.inner.options.borrow().$field()
                }

                $(#[$attribute])*
                pub fn $set(&self, value: $type) {
                    self.0.inner.options.borrow_mut().$field = value;
                }
            )*
        }
    };
}

define_context_options! {
    ast_always_print_block: bool = false, with_ast_always_print_block, set_ast_always_print_block;
    ast_build_allow_else: bool = true, with_ast_build_allow_else, set_ast_build_allow_else;
    ast_build_allow_or: bool = true, with_ast_build_allow_or, set_ast_build_allow_or;
    ast_build_atomic_upper_bound: bool = true, with_ast_build_atomic_upper_bound, set_ast_build_atomic_upper_bound;
    ast_build_detect_min_max: bool = false, with_ast_build_detect_min_max, set_ast_build_detect_min_max;
    ast_build_exploit_nested_bounds: bool = true, with_ast_build_exploit_nested_bounds, set_ast_build_exploit_nested_bounds;
    ast_build_group_coscheduled: bool = false, with_ast_build_group_coscheduled, set_ast_build_group_coscheduled;
    ast_build_prefer_pdiv: bool = true, with_ast_build_prefer_pdiv, set_ast_build_prefer_pdiv;
    ast_build_scale_strides: bool = true, with_ast_build_scale_strides, set_ast_build_scale_strides;
    ast_print_macro_once: bool = false, with_ast_print_macro_once, set_ast_print_macro_once;
    ast_print_outermost_block: bool = true, with_ast_print_outermost_block, set_ast_print_outermost_block;
    coalesce_bounded_wrapping: bool = true, with_coalesce_bounded_wrapping, set_coalesce_bounded_wrapping;
    coalesce_preserve_locals: bool = false, with_coalesce_preserve_locals, set_coalesce_preserve_locals;
    gbr_only_first: bool = false, with_gbr_only_first, set_gbr_only_first;
    pip_symmetry: bool = true, with_pip_symmetry, set_pip_symmetry;
    schedule_carry_self_first: bool = true, with_schedule_carry_self_first, set_schedule_carry_self_first;
    schedule_maximize_band_depth: bool = false, with_schedule_maximize_band_depth, set_schedule_maximize_band_depth;
    schedule_maximize_coincidence: bool = false, with_schedule_maximize_coincidence, set_schedule_maximize_coincidence;
    schedule_outer_coincidence: bool = false, with_schedule_outer_coincidence, set_schedule_outer_coincidence;
    schedule_separate_components: bool = true, with_schedule_separate_components, set_schedule_separate_components;
    schedule_serialize_sccs: bool = false, with_schedule_serialize_sccs, set_schedule_serialize_sccs;
    schedule_split_scaled: bool = true, with_schedule_split_scaled, set_schedule_split_scaled;
    schedule_treat_coalescing: bool = true, with_schedule_treat_coalescing, set_schedule_treat_coalescing;
    schedule_whole_component: bool = false, with_schedule_whole_component, set_schedule_whole_component;
    tile_scale_tile_loops: bool = true, with_tile_scale_tile_loops, set_tile_scale_tile_loops;
    tile_shift_point_loops: bool = true, with_tile_shift_point_loops, set_tile_shift_point_loops;
    ast_build_separation_bounds: SeparationBounds = SeparationBounds::Explicit, with_ast_build_separation_bounds, set_ast_build_separation_bounds;
    #[cfg(feature = "polynomial")]
    bound_algorithm: BoundAlgorithm = BoundAlgorithm::Bernstein, with_bound_algorithm, set_bound_algorithm;
    schedule_algorithm: ScheduleAlgorithm = ScheduleAlgorithm::Isl, with_schedule_algorithm, set_schedule_algorithm;
    schedule_max_coefficient: i32 = -1, with_schedule_max_coefficient, set_schedule_max_coefficient;
    schedule_max_constant_term: i32 = -1, with_schedule_max_constant_term, set_schedule_max_constant_term;
    pip_context: PipContext = PipContext::Gbr, with_pip_context, set_pip_context;
    gbr: GbrMode = GbrMode::Always, with_gbr, set_gbr;
    closure: ClosureAlgorithm = ClosureAlgorithm::Isl, with_closure, set_closure;
    convex_hull: ConvexHullAlgorithm = ConvexHullAlgorithm::Wrap, with_convex_hull, set_convex_hull;
    schedule_parametric: bool = true, with_schedule_parametric, set_schedule_parametric;
    on_error: OnError = OnError::Warn, with_on_error, set_on_error;
    #[cfg(feature = "polynomial")]
    bernstein_recurse: BernsteinRecurse = BernsteinRecurse::Factors, with_bernstein_recurse, set_bernstein_recurse;
    #[cfg(feature = "polynomial")]
    bernstein_triangulate: bool = true, with_bernstein_triangulate, set_bernstein_triangulate;
    print_stats: bool = false, with_print_stats, set_print_stats;
}

impl ContextOptions {
    #[must_use]
    pub fn ast_iterator_type(&self) -> &str {
        &self.ast_iterator_type
    }

    #[must_use]
    pub fn with_ast_iterator_type(mut self, value: impl Into<String>) -> Self {
        self.ast_iterator_type = value.into();
        self
    }

    /// Returns the initial operation limit. Zero means unlimited.
    #[must_use]
    pub fn max_operations(&self) -> u64 {
        self.max_operations
    }

    /// Sets the initial operation limit. Zero means unlimited.
    #[must_use]
    pub fn with_max_operations(mut self, limit: u64) -> Self {
        self.max_operations = limit;
        self
    }
}

#[cfg(test)]
mod options_tests {
    use super::*;

    #[test]
    fn builders_and_setters_update_the_same_options() {
        macro_rules! check_options {
            ($( $(#[$attribute:meta])* $field:ident, $with:ident, $set:ident, $default:expr, $value:expr; )*) => {
                $(
                    $(#[$attribute])*
                    {
                        let defaults = ContextOptions::default();
                        assert_eq!(defaults.$field(), $default);
                        let configured = defaults.$with($value);
                        assert_eq!(configured.$field(), $value);
                        Context::with_configured(configured, |ctx| {
                            let alias = ctx.clone();
                            assert_eq!(alias.$field(), $value);
                            ctx.$set($default);
                            assert_eq!(alias.$field(), $default);
                            Context::with(|independent| {
                                alias.$set($value);
                                assert_eq!(ctx.$field(), $value);
                                assert_eq!(independent.$field(), $default);
                            });
                        });
                    }
                )*
            };
        }

        check_options! {
            ast_always_print_block, with_ast_always_print_block, set_ast_always_print_block, false, true;
            ast_build_allow_else, with_ast_build_allow_else, set_ast_build_allow_else, true, false;
            ast_build_allow_or, with_ast_build_allow_or, set_ast_build_allow_or, true, false;
            ast_build_atomic_upper_bound, with_ast_build_atomic_upper_bound, set_ast_build_atomic_upper_bound, true, false;
            ast_build_detect_min_max, with_ast_build_detect_min_max, set_ast_build_detect_min_max, false, true;
            ast_build_exploit_nested_bounds, with_ast_build_exploit_nested_bounds, set_ast_build_exploit_nested_bounds, true, false;
            ast_build_group_coscheduled, with_ast_build_group_coscheduled, set_ast_build_group_coscheduled, false, true;
            ast_build_prefer_pdiv, with_ast_build_prefer_pdiv, set_ast_build_prefer_pdiv, true, false;
            ast_build_scale_strides, with_ast_build_scale_strides, set_ast_build_scale_strides, true, false;
            ast_print_macro_once, with_ast_print_macro_once, set_ast_print_macro_once, false, true;
            ast_print_outermost_block, with_ast_print_outermost_block, set_ast_print_outermost_block, true, false;
            coalesce_bounded_wrapping, with_coalesce_bounded_wrapping, set_coalesce_bounded_wrapping, true, false;
            coalesce_preserve_locals, with_coalesce_preserve_locals, set_coalesce_preserve_locals, false, true;
            gbr_only_first, with_gbr_only_first, set_gbr_only_first, false, true;
            pip_symmetry, with_pip_symmetry, set_pip_symmetry, true, false;
            schedule_carry_self_first, with_schedule_carry_self_first, set_schedule_carry_self_first, true, false;
            schedule_maximize_band_depth, with_schedule_maximize_band_depth, set_schedule_maximize_band_depth, false, true;
            schedule_maximize_coincidence, with_schedule_maximize_coincidence, set_schedule_maximize_coincidence, false, true;
            schedule_outer_coincidence, with_schedule_outer_coincidence, set_schedule_outer_coincidence, false, true;
            schedule_separate_components, with_schedule_separate_components, set_schedule_separate_components, true, false;
            schedule_serialize_sccs, with_schedule_serialize_sccs, set_schedule_serialize_sccs, false, true;
            schedule_split_scaled, with_schedule_split_scaled, set_schedule_split_scaled, true, false;
            schedule_treat_coalescing, with_schedule_treat_coalescing, set_schedule_treat_coalescing, true, false;
            schedule_whole_component, with_schedule_whole_component, set_schedule_whole_component, false, true;
            tile_scale_tile_loops, with_tile_scale_tile_loops, set_tile_scale_tile_loops, true, false;
            tile_shift_point_loops, with_tile_shift_point_loops, set_tile_shift_point_loops, true, false;
            ast_build_separation_bounds, with_ast_build_separation_bounds, set_ast_build_separation_bounds, SeparationBounds::Explicit, SeparationBounds::Implicit;
            #[cfg(feature = "polynomial")]
            bound_algorithm, with_bound_algorithm, set_bound_algorithm, BoundAlgorithm::Bernstein, BoundAlgorithm::Range;
            schedule_algorithm, with_schedule_algorithm, set_schedule_algorithm, ScheduleAlgorithm::Isl, ScheduleAlgorithm::Feautrier;
            schedule_max_coefficient, with_schedule_max_coefficient, set_schedule_max_coefficient, -1, 3;
            schedule_max_constant_term, with_schedule_max_constant_term, set_schedule_max_constant_term, -1, 4;
            ast_iterator_type, with_ast_iterator_type, set_ast_iterator_type, "int", "long";
            pip_context, with_pip_context, set_pip_context, PipContext::Gbr, PipContext::Lexmin;
            gbr, with_gbr, set_gbr, GbrMode::Always, GbrMode::Once;
            closure, with_closure, set_closure, ClosureAlgorithm::Isl, ClosureAlgorithm::Box;
            convex_hull, with_convex_hull, set_convex_hull, ConvexHullAlgorithm::Wrap, ConvexHullAlgorithm::FourierMotzkin;
            schedule_parametric, with_schedule_parametric, set_schedule_parametric, true, false;
            on_error, with_on_error, set_on_error, OnError::Warn, OnError::Continue;
            #[cfg(feature = "polynomial")]
            bernstein_recurse, with_bernstein_recurse, set_bernstein_recurse, BernsteinRecurse::Factors, BernsteinRecurse::Full;
            #[cfg(feature = "polynomial")]
            bernstein_triangulate, with_bernstein_triangulate, set_bernstein_triangulate, true, false;
            print_stats, with_print_stats, set_print_stats, false, true;
            max_operations, with_max_operations, set_max_operations, 0, 42;
        }
    }
}

pub(crate) struct CtxInner {
    identity: u64,
    options: RefCell<ContextOptions>,
    operations: Cell<u64>,
    max_operations: Cell<u64>,
    current_gen: Cell<u64>,
    abort_state: Arc<AtomicU64>,
}

struct ContextState {
    inner: CtxInner,
    ids: RefCell<IdTable>,
}

#[cfg(test)]
impl Drop for ContextState {
    fn drop(&mut self) {
        CONTEXT_DROPS.with(|drops| drops.set(drops.get() + 1));
    }
}

/// Shared state and options for one independent isl object universe.
///
/// Every object retains a strong path to its context. Contexts and objects can
/// be stored in owned, `'static` data structures on their creating thread.
#[derive(Clone)]
pub struct Context(Rc<ContextState>);

impl Context {
    /// Creates a fresh context with default options.
    #[must_use]
    pub fn new() -> Self {
        Self::with_options(ContextOptions::default())
    }

    /// Creates a fresh context initialized with `options`.
    #[must_use]
    pub fn with_options(options: ContextOptions) -> Self {
        let state = ContextState {
            inner: CtxInner {
                identity: NEXT_CONTEXT_ID.fetch_add(1, Ordering::Relaxed),
                operations: Cell::new(0),
                max_operations: Cell::new(options.max_operations),
                current_gen: Cell::new(1),
                abort_state: Arc::new(AtomicU64::new(1)),
                options: RefCell::new(options),
            },
            ids: RefCell::new(IdTable::default()),
        };
        let context = Self(crate::cow::new(state));
        #[cfg(test)]
        CONTEXT_ALLOCATIONS.with(|allocations| allocations.set(allocations.get() + 1));
        context
    }

    /// Runs `f` with a fresh context using default options.
    pub fn with<R>(f: impl FnOnce(Context) -> R) -> R {
        f(Self::new())
    }

    /// Runs `f` with a fresh context initialized with `options`.
    pub fn with_configured<R>(options: ContextOptions, f: impl FnOnce(Context) -> R) -> R {
        f(Self::with_options(options))
    }

    pub(crate) fn ids(&self) -> &RefCell<IdTable> {
        &self.0.ids
    }

    /// Returns whether both handles refer to the same context.
    #[inline]
    #[must_use]
    pub fn same_context(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    #[inline]
    #[track_caller]
    pub(crate) fn assert_same(&self, other: &Self) {
        assert!(
            self.same_context(other),
            "cannot combine isl objects from different contexts"
        );
    }

    #[must_use]
    pub fn ast_iterator_type(&self) -> String {
        self.0.inner.options.borrow().ast_iterator_type.clone()
    }

    pub fn set_ast_iterator_type(&self, value: impl Into<String>) {
        let value = value.into();
        self.0.inner.options.borrow_mut().ast_iterator_type = value;
    }

    /// Aborts checked operations until this context is resumed.
    pub fn abort(&self) {
        let inner = &self.0.inner;
        inner
            .abort_state
            .store(inner.current_gen.get() | ABORTED_BIT, Ordering::Release);
    }

    /// Returns whether checked operations are currently aborted.
    #[must_use]
    pub fn is_aborted(&self) -> bool {
        self.0.inner.abort_state.load(Ordering::Acquire) & ABORTED_BIT != 0
    }

    /// Clears the abort flag and invalidates tokens issued before this call.
    ///
    /// To start with a fresh operation count, call [`Self::reset_operations`].
    ///
    /// # Panics
    ///
    /// Panics if the generation counter is exhausted.
    pub fn resume(&self) {
        let inner = &self.0.inner;
        let next = inner.current_gen.get() + 1;
        assert!(next < ABORTED_BIT, "generation overflow");
        inner.current_gen.set(next);
        inner.abort_state.store(next, Ordering::Release);
    }

    /// Creates a token that can abort this context until the next [`Self::resume`].
    #[must_use]
    pub fn cancel_token(&self) -> CancelToken {
        CancelToken {
            context_id: self.0.inner.identity,
            target_gen: self.0.inner.current_gen.get(),
            abort_state: Arc::clone(&self.0.inner.abort_state),
        }
    }

    /// Returns the operation limit. Zero means unlimited.
    #[must_use]
    pub fn max_operations(&self) -> u64 {
        self.0.inner.max_operations.get()
    }

    /// Sets the operation limit. Zero means unlimited.
    pub fn set_max_operations(&self, limit: u64) {
        self.0.inner.max_operations.set(limit);
        self.0.inner.options.borrow_mut().max_operations = limit;
    }

    /// Returns the number of operations recorded since the last reset.
    #[must_use]
    pub fn operations(&self) -> u64 {
        self.0.inner.operations.get()
    }

    /// Resets the operation count to zero.
    pub fn reset_operations(&self) {
        self.0.inner.operations.set(0);
    }

    /// Runs `f` with a fresh operation count and a temporary limit.
    ///
    /// A limit of zero means unlimited. When the scope exits, the previous limit is
    /// restored and the scoped count is added to the previous count with saturation.
    /// Nested scopes each get their own limit and contribute their count to the caller.
    ///
    /// # Errors
    ///
    /// Returns any error from `f`.
    pub fn with_max_operations<T>(
        &self,
        max_operations: u64,
        f: impl FnOnce(&Self) -> IslResult<T>,
    ) -> IslResult<T> {
        let _budget = OperationBudget {
            ctx: self,
            max_operations: self.max_operations(),
            operations: self.operations(),
        };
        self.reset_operations();
        self.set_max_operations(max_operations);
        f(self)
    }

    /// Records one operation if the context is active and its quota allows it.
    ///
    /// Exactly `max_operations` operations are allowed per reset when the limit is nonzero.
    /// A failed check leaves the count unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`IslError::Aborted`] if the context is aborted or
    /// [`IslError::QuotaExceeded`] if the current count is at or above the limit.
    pub fn check(&self) -> IslResult<()> {
        self.check_tick()
    }

    #[inline]
    pub(crate) fn record_op(&self) {
        let operations = &self.0.inner.operations;
        operations.set(operations.get().saturating_add(1));
    }

    #[inline]
    pub(crate) fn check_tick(&self) -> IslResult<()> {
        if self.is_aborted() {
            return Err(IslError::Aborted);
        }
        let max_operations = self.max_operations();
        if max_operations != 0 && self.operations() >= max_operations {
            return Err(IslError::QuotaExceeded { max_operations });
        }
        self.record_op();
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn strong_count(&self) -> usize {
        Rc::strong_count(&self.0)
    }
}

impl Default for Context {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Context")
            .field("identity", &self.0.inner.identity)
            .finish_non_exhaustive()
    }
}

struct OperationBudget<'ctx> {
    ctx: &'ctx Context,
    max_operations: u64,
    operations: u64,
}

impl Drop for OperationBudget<'_> {
    fn drop(&mut self) {
        self.ctx.set_max_operations(self.max_operations);
        let total = self.operations.saturating_add(self.ctx.operations());
        self.ctx.0.inner.operations.set(total);
    }
}

/// A cloneable, cross-thread cancellation signal for one context generation.
#[derive(Clone)]
pub struct CancelToken {
    context_id: u64,
    target_gen: u64,
    abort_state: Arc<AtomicU64>,
}

impl CancelToken {
    /// Aborts the context if this token still targets its active generation.
    pub fn cancel(&self) {
        let _ = self.abort_state.compare_exchange(
            self.target_gen,
            self.target_gen | ABORTED_BIT,
            Ordering::AcqRel,
            Ordering::Acquire,
        );
    }

    /// Returns whether the generation targeted by this token is currently aborted.
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.abort_state.load(Ordering::Acquire) == (self.target_gen | ABORTED_BIT)
    }
}

impl fmt::Debug for CancelToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CancelToken")
            .field("context_id", &self.context_id)
            .field("target_gen", &self.target_gen)
            .field("is_cancelled", &self.is_cancelled())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AstNode, Schedule, Set, SetSpace, UnionSet};
    #[cfg(feature = "polynomial")]
    use crate::{LocalSpace, QPolynomial};

    #[test]
    fn operation_accounting_does_not_borrow_options() {
        Context::with(|ctx| {
            ctx.set_max_operations(2);
            let options = ctx.0.inner.options.borrow_mut();
            assert_eq!(options.max_operations(), 2);
            assert_eq!(ctx.max_operations(), 2);
            assert_eq!(ctx.val(1).to_i64(), Some(1));
            assert_eq!(ctx.check(), Ok(()));
            assert_eq!(
                ctx.check(),
                Err(IslError::QuotaExceeded { max_operations: 2 })
            );
            assert_eq!(ctx.operations(), 2);
        });
    }

    fn assert_single_context_path<T>(ctx: Context, build: impl FnOnce(&Context) -> T) {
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
    fn context_allocates_one_inner_and_tears_down_normally() {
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
                Schedule::from_domain(UnionSet::empty(ctx.params_space(0))).root()
            });
        });
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| ctx.ast_block(Vec::<AstNode>::new()));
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

macro_rules! context_readers {
    ($( $(#[$attribute:meta])* $ty:ident, $try:ident, $read:ident; )*) => {
        impl Context {
            $(
                $(#[$attribute])*
                #[doc = concat!("Parse a [`", stringify!($ty), "`](crate::", stringify!($ty), ") in this context.")]
                ///
                /// # Errors
                ///
                /// Returns an error for invalid input, trailing tokens, unsupported syntax,
                /// cancellation, or exhaustion of the operation quota.
                pub fn $try(&self, input: &str) -> IslResult<crate::$ty> {
                    crate::$ty::try_read_from_str(self, input)
                }

                $(#[$attribute])*
                #[doc = concat!("Parse a [`", stringify!($ty), "`](crate::", stringify!($ty), ") in this context.")]
                ///
                /// # Panics
                ///
                /// Panics if the input cannot be parsed or the context interrupts parsing.
                #[must_use]
                pub fn $read(&self, input: &str) -> crate::$ty {
                    crate::$ty::read_from_str(self, input)
                }
            )*
        }
    };
}

context_readers! {
    Val, try_read_val, read_val;
    Space, try_read_space, read_space;
    BasicSet, try_read_basic_set, read_basic_set;
    BasicMap, try_read_basic_map, read_basic_map;
    Set, try_read_set, read_set;
    Map, try_read_map, read_map;
    UnionSet, try_read_union_set, read_union_set;
    UnionMap, try_read_union_map, read_union_map;
    Aff, try_read_aff, read_aff;
    PwAff, try_read_pw_aff, read_pw_aff;
    MultiAff, try_read_multi_aff, read_multi_aff;
    PwMultiAff, try_read_pw_multi_aff, read_pw_multi_aff;
    MultiPwAff, try_read_multi_pw_aff, read_multi_pw_aff;
    UnionPwAff, try_read_union_pw_aff, read_union_pw_aff;
    UnionPwMultiAff, try_read_union_pw_multi_aff, read_union_pw_multi_aff;
    MultiUnionPwAff, try_read_multi_union_pw_aff, read_multi_union_pw_aff;
    Schedule, try_read_schedule, read_schedule;
    ScheduleConstraints, try_read_schedule_constraints, read_schedule_constraints;
    UnionAccessInfo, try_read_union_access_info, read_union_access_info;
    #[cfg(feature = "polynomial")]
    QPolynomial, try_read_qpolynomial, read_qpolynomial;
    #[cfg(feature = "polynomial")]
    PwQPolynomial, try_read_pw_qpolynomial, read_pw_qpolynomial;
    #[cfg(feature = "polynomial")]
    PwQPolynomialFold, try_read_pw_qpolynomial_fold, read_pw_qpolynomial_fold;
    #[cfg(feature = "polynomial")]
    UnionPwQPolynomial, try_read_union_pw_qpolynomial, read_union_pw_qpolynomial;
    #[cfg(feature = "polynomial")]
    UnionPwQPolynomialFold, try_read_union_pw_qpolynomial_fold, read_union_pw_qpolynomial_fold;
}

#[cfg(feature = "stream")]
impl Context {
    /// Opens an incremental [`Stream`](crate::Stream) over a string in this context.
    #[must_use]
    pub fn stream_str<'a>(&self, input: &'a str) -> crate::Stream<'a> {
        crate::Stream::new_str(self, input)
    }
}
