//! Lexical operation quotas and cooperative cancellation.

use std::cell::{Cell, RefCell};
use std::fmt;
use std::marker::PhantomData;
#[cfg(panic = "unwind")]
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use super::Context;

/// The reason an operation scope was cancelled.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CancelKind {
    /// The scope consumed all of its operation checkpoints.
    QuotaExceeded {
        /// The configured checkpoint limit.
        limit: u64,
    },
    /// A cancellation token was triggered.
    TokenCancelled,
}

impl fmt::Display for CancelKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::QuotaExceeded { limit } => {
                write!(f, "operation quota of {limit} checkpoints exceeded")
            }
            Self::TokenCancelled => f.write_str("operation cancelled"),
        }
    }
}

/// A recoverable cancellation raised by a lexical operation scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cancelled {
    /// The reason the operation stopped.
    pub kind: CancelKind,
}

impl fmt::Display for Cancelled {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.kind.fmt(f)
    }
}

impl std::error::Error for Cancelled {}

/// Distinguishes operation cancellation from a caller-defined error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScopeError<E> {
    /// The operation quota or cancellation token stopped the operation.
    Cancelled(Cancelled),
    /// The scoped closure returned its own error.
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

impl<E: std::error::Error + 'static> std::error::Error for ScopeError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Cancelled(error) => Some(error),
            Self::User(error) => Some(error),
        }
    }
}

/// A cloneable, thread-safe, sticky cancellation signal.
#[derive(Clone)]
pub struct CancelToken {
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    fn new() -> Self {
        Self {
            cancelled: Arc::new(AtomicBool::new(false)),
        }
    }

    /// Permanently marks this token and all of its clones as cancelled.
    #[inline]
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Release);
    }

    /// Returns whether this token has been cancelled.
    #[inline]
    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }
}

/// A lexical capability that binds lazy work to an active cancellation scope.
pub struct CancelScope<'scope> {
    context: &'scope Context,
    invariant: PhantomData<Cell<&'scope ()>>,
}

struct OperationFrame {
    baseline: u64,
    limit: Option<u64>,
    token: Option<CancelToken>,
}

pub(super) struct OperationState {
    checkpoints: Cell<u64>,
    aborted: Cell<bool>,
    frames: RefCell<Vec<OperationFrame>>,
}

impl OperationState {
    pub(super) fn new() -> Self {
        Self {
            checkpoints: Cell::new(0),
            aborted: Cell::new(false),
            frames: RefCell::new(Vec::new()),
        }
    }

    fn identity(&self) -> usize {
        std::ptr::from_ref(self).addr()
    }

    #[cfg(panic = "unwind")]
    fn push(&self, limit: Option<u64>, token: Option<&CancelToken>) -> FrameGuard<'_> {
        let mut frames = self.frames.borrow_mut();
        let depth = frames.len();
        frames.push(OperationFrame {
            baseline: self.checkpoints.get(),
            limit,
            token: token.cloned(),
        });
        FrameGuard { state: self, depth }
    }

    fn checkpoint(&self) {
        assert!(!self.aborted.get(), "Context operation was aborted");
        let current = self.checkpoints.get();
        let cancellation = {
            let frames = self.frames.borrow();
            if let Some((depth, _)) = frames
                .iter()
                .enumerate()
                .rev()
                .find(|(_, frame)| frame.token.as_ref().is_some_and(CancelToken::is_cancelled))
            {
                Some((depth, CancelKind::TokenCancelled))
            } else {
                frames
                    .iter()
                    .enumerate()
                    .filter_map(|(depth, frame)| {
                        let limit = frame.limit?;
                        let elapsed = current.wrapping_sub(frame.baseline);
                        Some((limit.saturating_sub(elapsed), depth, limit))
                    })
                    .min_by(|left, right| left.0.cmp(&right.0).then_with(|| right.1.cmp(&left.1)))
                    .and_then(|(remaining, depth, limit)| {
                        (remaining == 0).then_some((depth, CancelKind::QuotaExceeded { limit }))
                    })
            }
        };

        if let Some((depth, kind)) = cancellation {
            #[cfg(panic = "unwind")]
            resume_unwind(Box::new(CancelSignal {
                state: self.identity(),
                depth,
                cancelled: Cancelled { kind },
            }));

            #[cfg(not(panic = "unwind"))]
            {
                let _ = depth;
                let _ = kind;
                unreachable!("cancellation frames are unavailable with panic=abort");
            }
        }

        self.checkpoints.set(current.wrapping_add(1));
    }
}

#[cfg(panic = "unwind")]
struct FrameGuard<'state> {
    state: &'state OperationState,
    depth: usize,
}

#[cfg(panic = "unwind")]
impl Drop for FrameGuard<'_> {
    fn drop(&mut self) {
        let mut frames = self.state.frames.borrow_mut();
        assert_eq!(
            frames.len(),
            self.depth + 1,
            "operation frames must be restored in lexical order"
        );
        frames.pop();
    }
}

#[cfg(panic = "unwind")]
struct CancelSignal {
    state: usize,
    depth: usize,
    cancelled: Cancelled,
}

/// An eager or lazy operation's checkpoint capability.
pub(crate) struct Operation<'ctx> {
    state: &'ctx OperationState,
}

impl Operation<'_> {
    /// Accounts for one bounded unit of work and observes active tokens.
    #[inline]
    pub(crate) fn checkpoint(&self) {
        self.state.checkpoint();
    }
}

impl Context {
    /// Marks this Context aborted, exactly like `isl_ctx_abort`.
    #[inline]
    pub fn abort(&self) {
        self.inner.operations.aborted.set(true);
    }

    /// Returns whether this Context has been marked aborted.
    #[inline]
    pub fn is_aborted(&self) -> bool {
        self.inner.operations.aborted.get()
    }

    /// Creates a cancellation token that may be signalled from another thread.
    #[inline]
    pub fn cancel_token(&self) -> CancelToken {
        CancelToken::new()
    }

    /// Runs a closure under a lexical operation-checkpoint quota.
    #[cfg(panic = "unwind")]
    pub(crate) fn with_checkpoint_budget<T>(
        &self,
        limit: u64,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> T,
    ) -> Result<T, Cancelled> {
        self.run_scope(Some(limit), None, f)
    }

    /// Runs a fallible closure under a lexical operation-checkpoint quota.
    #[cfg(panic = "unwind")]
    pub(crate) fn try_with_checkpoint_budget<T, E>(
        &self,
        limit: u64,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>> {
        match self.run_scope(Some(limit), None, f) {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(error)) => Err(ScopeError::User(error)),
            Err(error) => Err(ScopeError::Cancelled(error)),
        }
    }

    /// Runs a closure while observing a cancellation token.
    #[cfg(panic = "unwind")]
    pub fn with_cancellation<T>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> T,
    ) -> Result<T, Cancelled> {
        self.run_scope(None, Some(token), f)
    }

    /// Runs a fallible closure while observing a cancellation token.
    #[cfg(panic = "unwind")]
    pub fn try_with_cancellation<T, E>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>> {
        match self.run_scope(None, Some(token), f) {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(error)) => Err(ScopeError::User(error)),
            Err(error) => Err(ScopeError::Cancelled(error)),
        }
    }

    #[cfg(panic = "unwind")]
    fn run_scope<T>(
        &self,
        limit: Option<u64>,
        token: Option<&CancelToken>,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> T,
    ) -> Result<T, Cancelled> {
        let frame = self.inner.operations.push(limit, token);
        let state = frame.state.identity();
        let depth = frame.depth;
        let scope = CancelScope {
            context: self,
            invariant: PhantomData,
        };
        let result = catch_unwind(AssertUnwindSafe(|| f(&scope)));
        drop(frame);

        match result {
            Ok(value) => Ok(value),
            Err(payload) => match payload.downcast::<CancelSignal>() {
                Ok(signal) if signal.state == state && signal.depth == depth => {
                    Err(signal.cancelled)
                }
                Ok(signal) => resume_unwind(signal),
                Err(payload) => resume_unwind(payload),
            },
        }
    }

    /// Starts an ordinary operation that observes every active Context scope.
    #[inline]
    pub(crate) fn operation(&self) -> Operation<'_> {
        Operation {
            state: &self.inner.operations,
        }
    }

    /// Starts lazy bounded work tied to the supplied lexical scope.
    #[inline]
    pub(crate) fn operation_with_quota<'scope>(
        &self,
        scope: &'scope CancelScope<'scope>,
    ) -> Operation<'scope> {
        assert!(
            self.same_context(scope.context),
            "cancellation scope belongs to a different Context"
        );
        Operation {
            state: &scope.context.inner.operations,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::thread;

    use allocation_counter::measure;

    use static_assertions::{assert_impl_all, assert_not_impl_any};

    use super::*;

    assert_impl_all!(CancelToken: Send, Sync);
    assert_not_impl_any!(CancelScope<'static>: Send, Sync);

    fn checkpoints(context: &Context, count: usize) {
        let operation = context.operation();
        for _ in 0..count {
            operation.checkpoint();
        }
    }

    #[test]
    fn quota_allows_exactly_the_configured_checkpoint_count() {
        let context = Context::new();
        let result = context.with_checkpoint_budget(2, |_| checkpoints(&context, 3));
        assert_eq!(
            result,
            Err(Cancelled {
                kind: CancelKind::QuotaExceeded { limit: 2 }
            })
        );
        assert_eq!(
            context.with_checkpoint_budget(2, |_| checkpoints(&context, 2)),
            Ok(())
        );
        assert_eq!(
            context.with_checkpoint_budget(0, |_| checkpoints(&context, 1)),
            Err(Cancelled {
                kind: CancelKind::QuotaExceeded { limit: 0 }
            })
        );
    }

    #[test]
    fn nested_work_charges_parents_and_cancels_the_owning_frame() {
        let context = Context::new();
        let outer = context.with_checkpoint_budget(2, |_| {
            checkpoints(&context, 1);
            let _: Result<(), Cancelled> =
                context.with_checkpoint_budget(10, |_| checkpoints(&context, 2));
        });
        assert_eq!(
            outer,
            Err(Cancelled {
                kind: CancelKind::QuotaExceeded { limit: 2 }
            })
        );

        let parent = context.with_checkpoint_budget(4, |_| {
            let child = context.with_checkpoint_budget(1, |_| checkpoints(&context, 2));
            assert_eq!(
                child,
                Err(Cancelled {
                    kind: CancelKind::QuotaExceeded { limit: 1 }
                })
            );
            checkpoints(&context, 2);
        });
        assert_eq!(parent, Ok(()));
    }

    #[test]
    fn token_is_cross_thread_and_sticky() {
        let context = Context::new();
        let token = context.cancel_token();
        let signal = token.clone();
        thread::spawn(move || signal.cancel()).join().unwrap();
        assert!(token.is_cancelled());

        let first = context.with_cancellation(&token, |_| checkpoints(&context, 1));
        let second = context.with_cancellation(&token, |_| checkpoints(&context, 1));
        let expected = Err(Cancelled {
            kind: CancelKind::TokenCancelled,
        });
        assert_eq!(first, expected);
        assert_eq!(second, expected);
    }

    #[test]
    fn outer_token_cancellation_crosses_nested_quota_frames() {
        let context = Context::new();
        let token = context.cancel_token();
        let outer = context.with_cancellation(&token, |_| {
            token.cancel();
            let _: Result<(), Cancelled> =
                context.with_checkpoint_budget(0, |_| checkpoints(&context, 1));
        });
        assert_eq!(
            outer,
            Err(Cancelled {
                kind: CancelKind::TokenCancelled
            })
        );
    }

    #[test]
    fn successful_checkpoints_and_token_clones_do_not_allocate() {
        let context = Context::new();
        let scoped = context.with_checkpoint_budget(8, |_| {
            let operation = context.operation();
            let allocations = measure(|| {
                for _ in 0..8 {
                    black_box(&operation).checkpoint();
                }
            });
            assert_eq!(allocations.count_total, 0);
        });
        assert_eq!(scoped, Ok(()));

        let token = context.cancel_token();
        let allocations = measure(|| {
            black_box(token.clone());
        });
        assert_eq!(allocations.count_total, 0);
    }

    #[test]
    fn fallible_scopes_preserve_user_errors() {
        let context = Context::new();
        let user = context.try_with_checkpoint_budget(1, |_| Err::<(), _>("user"));
        assert_eq!(user, Err(ScopeError::User("user")));

        let cancelled = context.try_with_checkpoint_budget(1, |_| {
            checkpoints(&context, 2);
            Err::<(), _>("unreachable")
        });
        assert_eq!(
            cancelled,
            Err(ScopeError::Cancelled(Cancelled {
                kind: CancelKind::QuotaExceeded { limit: 1 }
            }))
        );
    }

    #[test]
    fn every_exit_path_restores_the_frame_stack() {
        let context = Context::new();
        assert_eq!(
            context.try_with_checkpoint_budget(1, |_| Err::<(), _>("user")),
            Err(ScopeError::User("user"))
        );
        assert_eq!(
            context.with_checkpoint_budget(1, |_| checkpoints(&context, 1)),
            Ok(())
        );

        let panic = catch_unwind(AssertUnwindSafe(|| {
            let _ = context.with_checkpoint_budget(1, |_| panic!("caller panic"));
        }));
        let panic = panic.unwrap_err();
        assert_eq!(panic.downcast_ref::<&str>().copied(), Some("caller panic"));
        assert_eq!(
            context.with_checkpoint_budget(1, |_| checkpoints(&context, 1)),
            Ok(())
        );

        let cancelled = context.with_checkpoint_budget(1, |_| checkpoints(&context, 2));
        assert!(cancelled.is_err());
        assert_eq!(
            context.with_checkpoint_budget(1, |_| checkpoints(&context, 1)),
            Ok(())
        );
    }

    #[test]
    fn quota_bound_operations_require_the_matching_context() {
        let context = Context::new();
        let result = context.with_checkpoint_budget(1, |scope| {
            context.operation_with_quota(scope).checkpoint();
        });
        assert_eq!(result, Ok(()));

        let other = Context::new();
        let panic = catch_unwind(AssertUnwindSafe(|| {
            let _ = context.with_checkpoint_budget(1, |scope| {
                other.operation_with_quota(scope).checkpoint();
            });
        }));
        assert!(panic.is_err());
        assert_eq!(
            other.with_checkpoint_budget(1, |_| checkpoints(&other, 1)),
            Ok(())
        );
    }
}
