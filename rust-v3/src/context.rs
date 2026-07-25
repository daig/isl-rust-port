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
    schedule_serialize_sccs: bool,
    ast_build_atomic_upper_bound: bool,
}

impl ContextOptions {
    #[must_use]
    pub fn with_schedule_serialize_sccs(mut self, value: bool) -> Self {
        self.schedule_serialize_sccs = value;
        self
    }

    #[must_use]
    pub fn with_ast_build_atomic_upper_bound(mut self, value: bool) -> Self {
        self.ast_build_atomic_upper_bound = value;
        self
    }
}

impl Default for ContextOptions {
    fn default() -> Self {
        Self {
            schedule_serialize_sccs: false,
            ast_build_atomic_upper_bound: true,
        }
    }
}

#[cfg(test)]
mod options_tests {
    use super::{Context, ContextOptions};

    #[test]
    fn default_and_withers_round_trip_through_context() {
        let opts = ContextOptions::default()
            .with_schedule_serialize_sccs(true)
            .with_ast_build_atomic_upper_bound(false);
        let observed = Context::with_options(opts, |ctx| {
            (
                ctx.schedule_serialize_sccs(),
                ctx.ast_build_atomic_upper_bound(),
            )
        });
        assert_eq!(observed, (true, false));
        assert_eq!(
            ContextOptions::default(),
            ContextOptions {
                schedule_serialize_sccs: false,
                ast_build_atomic_upper_bound: true,
            }
        );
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
    pub fn schedule_serialize_sccs(&self) -> bool {
        self.0.inner.options.borrow().schedule_serialize_sccs
    }

    pub fn set_schedule_serialize_sccs(&self, value: bool) {
        self.0.inner.options.borrow_mut().schedule_serialize_sccs = value;
    }

    #[must_use]
    pub fn ast_build_atomic_upper_bound(&self) -> bool {
        self.0.inner.options.borrow().ast_build_atomic_upper_bound
    }

    pub fn set_ast_build_atomic_upper_bound(&self, value: bool) {
        self.0
            .inner
            .options
            .borrow_mut()
            .ast_build_atomic_upper_bound = value;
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
    use crate::{AstNode, Dyn, Schedule, Set, SetSpace, UnionSet};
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
                Set::<Dyn>::universe(SetSpace::<Dyn>::try_from_space(ctx.set_space(0, 1)).unwrap())
            });
        });
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| UnionSet::<Dyn>::empty(ctx.params_space(0)));
        });
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| {
                Schedule::from_domain(UnionSet::<Dyn>::empty(ctx.params_space(0)))
            });
        });
        Context::with(|ctx| {
            assert_single_context_path(ctx, |ctx| {
                Schedule::from_domain(UnionSet::<Dyn>::empty(ctx.params_space(0)))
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
                QPolynomial::<Dyn>::constant(
                    LocalSpace::from_space(ctx.set_space(0, 1)),
                    ctx.val(1),
                )
            });
        });

        let expected = 6 + usize::from(cfg!(feature = "polynomial"));
        let after = lifecycle_counts();
        assert_eq!(after.0 - before.0, expected);
        assert_eq!(after.1 - before.1, expected);
    }
}
