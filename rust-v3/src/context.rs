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
        /// Context::with_options(options, |ctx| {
        ///     assert!(ctx.schedule_serialize_sccs());
        ///     ctx.set_schedule_serialize_sccs(false);
        ///     assert!(!ctx.schedule_serialize_sccs());
        /// });
        /// ```
        #[derive(Clone, Debug, Eq, PartialEq)]
        #[allow(clippy::struct_excessive_bools, reason = "C isl exposes independent boolean options")]
        pub struct ContextOptions {
            $(
                $(#[$attribute])*
                $field: $type,
            )*
            ast_iterator_type: String,
        }

        impl Default for ContextOptions {
            fn default() -> Self {
                Self {
                    $(
                        $(#[$attribute])*
                        $field: $default,
                    )*
                    ast_iterator_type: String::from("int"),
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

        impl Context<'_> {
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
    // A zero operation limit means unlimited.
    max_operations: u64 = 0, with_max_operations, set_max_operations;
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
                        Context::with_options(configured, |ctx| {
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

    #[must_use]
    pub(crate) fn same(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    #[must_use]
    pub fn ast_iterator_type(&self) -> String {
        self.0.inner.options.borrow().ast_iterator_type.clone()
    }

    pub fn set_ast_iterator_type(&self, value: impl Into<String>) {
        let value = value.into();
        self.0.inner.options.borrow_mut().ast_iterator_type = value;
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
                Schedule::from_domain(UnionSet::empty(ctx.params_space(0))).root()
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
