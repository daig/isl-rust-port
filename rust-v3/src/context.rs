use crate::id::IdInner;
use core::fmt;
use core::marker::PhantomData;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::panic::panic_any;
#[cfg(panic = "unwind")]
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::{Rc, Weak};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

static NEXT_CONTEXT_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Debug)]
pub(crate) struct ContextOptions {
    pub(crate) schedule_serialize_sccs: bool,
    pub(crate) ast_build_atomic_upper_bound: bool,
}

impl Default for ContextOptions {
    fn default() -> Self {
        Self {
            schedule_serialize_sccs: false,
            ast_build_atomic_upper_bound: true,
        }
    }
}

pub(crate) struct CtxInner {
    pub(crate) identity: u64,
    pub(crate) ids: RefCell<HashMap<Rc<str>, Weak<IdInner>>>,
    options: RefCell<ContextOptions>,
    aborted: Cell<bool>,
    frames: RefCell<Vec<OperationFrame>>,
    #[cfg(panic = "unwind")]
    next_scope: Cell<u64>,
}

#[derive(Clone)]
struct OperationFrame {
    id: u64,
    limit: Option<u64>,
    operations: u64,
    token: Option<Arc<AtomicBool>>,
}

/// Shared state and options for one independent isl object universe.
#[derive(Clone)]
pub struct Context(pub(crate) Rc<CtxInner>);

impl Context {
    #[must_use]
    pub fn new() -> Self {
        Self(crate::cow::new(CtxInner {
            identity: NEXT_CONTEXT_ID.fetch_add(1, Ordering::Relaxed),
            ids: RefCell::new(HashMap::new()),
            options: RefCell::new(ContextOptions::default()),
            aborted: Cell::new(false),
            frames: RefCell::new(Vec::new()),
            #[cfg(panic = "unwind")]
            next_scope: Cell::new(1),
        }))
    }

    #[must_use]
    pub(crate) fn same(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    #[track_caller]
    pub(crate) fn assert_same(&self, other: &Self) {
        assert!(self.same(other), "objects belong to different contexts");
    }

    #[must_use]
    pub fn schedule_serialize_sccs(&self) -> bool {
        self.0.options.borrow().schedule_serialize_sccs
    }

    pub fn set_schedule_serialize_sccs(&self, value: bool) {
        self.0.options.borrow_mut().schedule_serialize_sccs = value;
    }

    #[must_use]
    pub fn ast_build_atomic_upper_bound(&self) -> bool {
        self.0.options.borrow().ast_build_atomic_upper_bound
    }

    pub fn set_ast_build_atomic_upper_bound(&self, value: bool) {
        self.0.options.borrow_mut().ast_build_atomic_upper_bound = value;
    }

    pub fn abort(&self) {
        self.0.aborted.set(true);
    }

    #[must_use]
    pub fn is_aborted(&self) -> bool {
        self.0.aborted.get()
    }

    #[must_use]
    pub fn cancel_token(&self) -> CancelToken {
        CancelToken {
            #[cfg(panic = "unwind")]
            context_id: self.0.identity,
            cancelled: Arc::new(AtomicBool::new(false)),
        }
    }

    #[cfg(panic = "unwind")]
    #[track_caller]
    /// # Errors
    ///
    /// Returns [`Cancelled`] when the operation limit is reached.
    pub fn with_max_operations<T>(
        &self,
        limit: u64,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> T,
    ) -> Result<T, Cancelled> {
        self.run_scope(Some(limit), None, f)
    }

    #[cfg(panic = "unwind")]
    #[track_caller]
    /// # Errors
    ///
    /// Returns [`ScopeError::Cancelled`] when the operation limit is reached, or [`ScopeError::User`] when `f` returns an error.
    pub fn try_with_max_operations<T, E>(
        &self,
        limit: u64,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>> {
        match self.run_scope(Some(limit), None, f) {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(error)) => Err(ScopeError::User(error)),
            Err(cancelled) => Err(ScopeError::Cancelled(cancelled)),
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
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> T,
    ) -> Result<T, Cancelled> {
        assert_eq!(
            self.0.identity, token.context_id,
            "cancellation token belongs to a different context"
        );
        self.run_scope(None, Some(Arc::clone(&token.cancelled)), f)
    }

    #[cfg(panic = "unwind")]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `token` was created by another context.
    ///
    /// # Errors
    ///
    /// Returns [`ScopeError::Cancelled`] when `token` is cancelled, or [`ScopeError::User`] when `f` returns an error.
    pub fn try_with_cancellation<T, E>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>> {
        assert_eq!(
            self.0.identity, token.context_id,
            "cancellation token belongs to a different context"
        );
        match self.run_scope(None, Some(Arc::clone(&token.cancelled)), f) {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(error)) => Err(ScopeError::User(error)),
            Err(cancelled) => Err(ScopeError::Cancelled(cancelled)),
        }
    }

    #[cfg(panic = "unwind")]
    fn run_scope<T>(
        &self,
        limit: Option<u64>,
        token: Option<Arc<AtomicBool>>,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> T,
    ) -> Result<T, Cancelled> {
        let id = self.0.next_scope.get();
        self.0
            .next_scope
            .set(id.checked_add(1).expect("scope id overflow"));
        self.0.frames.borrow_mut().push(OperationFrame {
            id,
            limit,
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
        assert!(!self.0.aborted.get(), "context is aborted");
        let cancelled = {
            let mut frames = self.0.frames.borrow_mut();
            for frame in frames.iter_mut() {
                frame.operations = frame
                    .operations
                    .checked_add(1)
                    .expect("operation count overflow");
            }
            frames.iter().find_map(|frame| {
                if frame
                    .token
                    .as_ref()
                    .is_some_and(|token| token.load(Ordering::Acquire))
                {
                    Some((
                        frame.id,
                        Cancelled {
                            kind: CancelKind::TokenCancelled,
                        },
                    ))
                } else if frame.limit.is_some_and(|limit| frame.operations > limit) {
                    Some((
                        frame.id,
                        Cancelled {
                            kind: CancelKind::QuotaExceeded {
                                limit: frame.limit.expect("checked operation limit"),
                            },
                        },
                    ))
                } else {
                    None
                }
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

impl Default for Context {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Context")
            .field("identity", &self.0.identity)
            .finish_non_exhaustive()
    }
}

#[cfg(panic = "unwind")]
struct FrameGuard<'a> {
    ctx: &'a Context,
    id: u64,
}

#[cfg(panic = "unwind")]
impl Drop for FrameGuard<'_> {
    fn drop(&mut self) {
        let popped = self.ctx.0.frames.borrow_mut().pop();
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
    QuotaExceeded { limit: u64 },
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
            CancelKind::QuotaExceeded { limit } => {
                write!(f, "operation quota of {limit} exceeded")
            }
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
pub struct CancelScope<'scope> {
    ctx: &'scope Context,
    id: u64,
    invariant: PhantomData<&'scope mut &'scope ()>,
}

impl CancelScope<'_> {
    #[must_use]
    pub fn context(&self) -> &Context {
        self.ctx
    }

    /// # Panics
    ///
    /// Panics if this scope is no longer active.
    pub fn checkpoint(&self) {
        let active = self
            .ctx
            .0
            .frames
            .borrow()
            .iter()
            .any(|frame| frame.id == self.id);
        assert!(active, "cancellation scope is no longer active");
        self.ctx.checkpoint();
    }
}

impl fmt::Debug for CancelScope<'_> {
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
    use crate::Id;

    #[test]
    fn weak_id_interning_does_not_cycle_context_ownership() {
        let ctx = Context::new();
        assert_eq!(ctx.strong_count(), 1);
        let id = Id::new(&ctx, "name");
        assert_eq!(ctx.strong_count(), 2);
        assert!(
            ctx.0
                .ids
                .borrow()
                .get("name")
                .and_then(Weak::upgrade)
                .is_some()
        );
        drop(id);
        assert_eq!(ctx.strong_count(), 1);
        assert!(
            ctx.0
                .ids
                .borrow()
                .get("name")
                .and_then(Weak::upgrade)
                .is_none()
        );
    }
}
