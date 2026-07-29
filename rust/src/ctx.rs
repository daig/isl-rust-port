use crate::id::IdInner;
use std::cell::{Cell, Ref, RefCell};
use std::collections::HashMap;
use std::fmt;
use std::marker::PhantomData;
use std::panic::{AssertUnwindSafe, catch_unwind, panic_any, resume_unwind};
use std::rc::{Rc, Weak};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};
use thiserror::Error;

#[derive(Clone)]
pub struct Context {
    pub(crate) inner: Rc<CtxInner>,
}

macro_rules! context_scalar_options {
    ($(($field:ident, $setter:ident, $getter:ident, $type:ty, $default:expr)),+ $(,)?) => {
        struct ContextOptions {
            $($field: Cell<$type>,)+
            ast_iterator_type: RefCell<String>,
        }

        impl Default for ContextOptions {
            fn default() -> Self {
                Self {
                    $($field: Cell::new($default),)+
                    ast_iterator_type: RefCell::new("int".to_owned()),
                }
            }
        }

        impl Context {
            $(
                pub fn $setter(&self, value: $type) {
                    self.inner.options.$field.set(value);
                }

                #[must_use]
                pub fn $getter(&self) -> $type {
                    self.inner.options.$field.get()
                }
            )+

            pub fn set_ast_iterator_type(&self, value: impl Into<String>) {
                *self.inner.options.ast_iterator_type.borrow_mut() = value.into();
            }

            #[must_use]
            pub fn ast_iterator_type(&self) -> Ref<'_, str> {
                Ref::map(self.inner.options.ast_iterator_type.borrow(), String::as_str)
            }
        }
    };
}

context_scalar_options! {
    (ast_always_print_block, set_ast_always_print_block, ast_always_print_block, bool, false),
    (ast_build_allow_else, set_ast_build_allow_else, ast_build_allow_else, bool, true),
    (ast_build_allow_or, set_ast_build_allow_or, ast_build_allow_or, bool, true),
    (ast_build_atomic_upper_bound, set_ast_build_atomic_upper_bound, ast_build_atomic_upper_bound, bool, true),
    (ast_build_detect_min_max, set_ast_build_detect_min_max, ast_build_detect_min_max, bool, false),
    (ast_build_exploit_nested_bounds, set_ast_build_exploit_nested_bounds, ast_build_exploit_nested_bounds, bool, true),
    (ast_build_group_coscheduled, set_ast_build_group_coscheduled, ast_build_group_coscheduled, bool, false),
    (ast_build_prefer_pdiv, set_ast_build_prefer_pdiv, ast_build_prefer_pdiv, bool, true),
    (ast_build_scale_strides, set_ast_build_scale_strides, ast_build_scale_strides, bool, true),
    (ast_build_separation_bounds, set_ast_build_separation_bounds, ast_build_separation_bounds, i32, 0),
    (ast_print_macro_once, set_ast_print_macro_once, ast_print_macro_once, bool, false),
    (ast_print_outermost_block, set_ast_print_outermost_block, ast_print_outermost_block, bool, true),
    (bound, set_bound, bound, i32, 0),
    (coalesce_bounded_wrapping, set_coalesce_bounded_wrapping, coalesce_bounded_wrapping, bool, true),
    (coalesce_preserve_locals, set_coalesce_preserve_locals, coalesce_preserve_locals, bool, false),
    (gbr_only_first, set_gbr_only_first, gbr_only_first, bool, false),
    (on_error, set_on_error, on_error, i32, 0),
    (pip_symmetry, set_pip_symmetry, pip_symmetry, bool, true),
    (schedule_algorithm, set_schedule_algorithm, schedule_algorithm, i32, 0),
    (schedule_carry_self_first, set_schedule_carry_self_first, schedule_carry_self_first, bool, true),
    (schedule_max_coefficient, set_schedule_max_coefficient, schedule_max_coefficient, i32, -1),
    (schedule_max_constant_term, set_schedule_max_constant_term, schedule_max_constant_term, i32, -1),
    (schedule_maximize_band_depth, set_schedule_maximize_band_depth, schedule_maximize_band_depth, bool, false),
    (schedule_maximize_coincidence, set_schedule_maximize_coincidence, schedule_maximize_coincidence, bool, false),
    (schedule_outer_coincidence, set_schedule_outer_coincidence, schedule_outer_coincidence, bool, false),
    (schedule_separate_components, set_schedule_separate_components, schedule_separate_components, bool, true),
    (schedule_split_scaled, set_schedule_split_scaled, schedule_split_scaled, bool, true),
    (schedule_treat_coalescing, set_schedule_treat_coalescing, schedule_treat_coalescing, bool, true),
    (tile_scale_tile_loops, set_tile_scale_tile_loops, tile_scale_tile_loops, bool, true),
    (tile_shift_point_loops, set_tile_shift_point_loops, tile_shift_point_loops, bool, true),
}

pub(crate) struct CtxInner {
    pub(crate) ids: RefCell<HashMap<String, Weak<IdInner>>>,
    frames: RefCell<Vec<CancelFrame>>,
    aborted: Cell<bool>,
    schedule_serialize_sccs: Cell<bool>,
    schedule_whole_component: Cell<bool>,
    options: ContextOptions,
    _thread_confined: PhantomData<Rc<()>>,
}

enum CancelFrame {
    Quota { limit: u64, used: u64 },
    Token(Arc<AtomicBool>),
}

impl Default for Context {
    fn default() -> Self {
        Self::new()
    }
}

impl Context {
    #[must_use]
    pub fn new() -> Self {
        Self {
            inner: Rc::new(CtxInner {
                ids: RefCell::new(HashMap::new()),
                frames: RefCell::new(Vec::new()),
                aborted: Cell::new(false),
                schedule_serialize_sccs: Cell::new(false),
                schedule_whole_component: Cell::new(true),
                options: ContextOptions::default(),
                _thread_confined: PhantomData,
            }),
        }
    }

    pub fn parse<T: Parse>(&self, source: &str) -> Result<T, ParseError> {
        T::parse(self, source)
    }

    #[must_use]
    pub fn cancel_token(&self) -> CancelToken {
        CancelToken {
            cancelled: Arc::new(AtomicBool::new(false)),
        }
    }
    pub fn abort(&self) {
        self.inner.aborted.set(true);
    }

    pub fn resume(&self) {
        self.inner.aborted.set(false);
    }

    #[must_use]
    pub fn is_aborted(&self) -> bool {
        self.inner.aborted.get()
    }

    pub fn set_schedule_serialize_sccs(&self, on: bool) {
        self.inner.schedule_serialize_sccs.set(on);
    }

    #[must_use]
    pub fn schedule_serialize_sccs(&self) -> bool {
        self.inner.schedule_serialize_sccs.get()
    }

    pub fn set_schedule_whole_component(&self, on: bool) {
        self.inner.schedule_whole_component.set(on);
    }

    #[must_use]
    pub fn schedule_whole_component(&self) -> bool {
        self.inner.schedule_whole_component.get()
    }

    pub(crate) fn assert_same(&self, other: &Context) {
        assert!(
            Rc::ptr_eq(&self.inner, &other.inner),
            "isl objects belong to different Context values"
        );
    }

    #[must_use]
    pub(crate) fn same(&self, other: &Context) -> bool {
        Rc::ptr_eq(&self.inner, &other.inner)
    }

    pub(crate) fn tick(&self, amount: u64) {
        if self.inner.aborted.get() {
            panic_any(CancellationPanic(Cancelled {
                kind: CancelKind::ContextAborted,
            }));
        }
        let mut frames = self.inner.frames.borrow_mut();
        for frame in frames.iter_mut() {
            match frame {
                CancelFrame::Token(cancelled) if cancelled.load(Ordering::Acquire) => {
                    panic_any(CancellationPanic(Cancelled {
                        kind: CancelKind::TokenCancelled,
                    }));
                }
                CancelFrame::Quota { limit, used } => {
                    *used = used.saturating_add(amount);
                    if *used > *limit {
                        panic_any(CancellationPanic(Cancelled {
                            kind: CancelKind::QuotaExceeded { limit: *limit },
                        }));
                    }
                }
                CancelFrame::Token(_) => {}
            }
        }
    }

    #[cfg(panic = "unwind")]
    pub fn with_max_operations<T>(
        &self,
        limit: u64,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> T,
    ) -> Result<T, Cancelled> {
        self.run_scope(CancelFrame::Quota { limit, used: 0 }, |scope| Ok(f(scope)))
            .map_err(|error: ScopeError<std::convert::Infallible>| match error {
                ScopeError::Cancelled(cancelled) => cancelled,
                ScopeError::User(never) => match never {},
            })
    }

    #[cfg(panic = "unwind")]
    pub fn try_with_max_operations<T, E>(
        &self,
        limit: u64,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>> {
        self.run_scope(CancelFrame::Quota { limit, used: 0 }, f)
    }

    #[cfg(panic = "unwind")]
    pub fn with_cancellation<T>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> T,
    ) -> Result<T, Cancelled> {
        self.run_scope(CancelFrame::Token(token.cancelled.clone()), |scope| {
            Ok(f(scope))
        })
        .map_err(|error: ScopeError<std::convert::Infallible>| match error {
            ScopeError::Cancelled(cancelled) => cancelled,
            ScopeError::User(never) => match never {},
        })
    }

    #[cfg(panic = "unwind")]
    pub fn try_with_cancellation<T, E>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>> {
        self.run_scope(CancelFrame::Token(token.cancelled.clone()), f)
    }

    #[cfg(panic = "unwind")]
    fn run_scope<T, E>(
        &self,
        frame: CancelFrame,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'scope>) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>> {
        self.inner.frames.borrow_mut().push(frame);
        let scope = CancelScope {
            ctx: self,
            _invariant: PhantomData,
        };
        let result = catch_unwind(AssertUnwindSafe(|| f(&scope)));
        self.inner.frames.borrow_mut().pop();
        match result {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(error)) => Err(ScopeError::User(error)),
            Err(payload) => match payload.downcast::<CancellationPanic>() {
                Ok(cancelled) => Err(ScopeError::Cancelled(cancelled.0)),
                Err(payload) => resume_unwind(payload),
            },
        }
    }
}

impl fmt::Debug for Context {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Context")
            .field("identity", &Rc::as_ptr(&self.inner))
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Debug)]
pub struct CancelToken {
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

pub struct CancelScope<'scope> {
    ctx: &'scope Context,
    _invariant: PhantomData<&'scope mut &'scope ()>,
}

impl CancelScope<'_> {
    pub fn check(&self) {
        self.ctx.tick(0);
    }

    pub fn consume(&self, operations: u64) {
        self.ctx.tick(operations);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CancelKind {
    QuotaExceeded { limit: u64 },
    TokenCancelled,
    ContextAborted,
}

#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
#[error("isl computation cancelled: {kind:?}")]
pub struct Cancelled {
    pub kind: CancelKind,
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum ScopeError<E> {
    #[error(transparent)]
    Cancelled(#[from] Cancelled),
    #[error("user callback failed")]
    User(E),
}

#[derive(Debug)]
struct CancellationPanic(Cancelled);

pub trait Parse: Sized {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError>;
}

#[derive(Clone, Debug, Error, PartialEq, Eq)]
#[error("parse error at byte {offset}: {message}")]
pub struct ParseError {
    pub offset: usize,
    pub message: String,
    pub expected: Vec<String>,
}

impl ParseError {
    #[must_use]
    pub fn new(offset: usize, message: impl Into<String>) -> Self {
        Self {
            offset,
            message: message.into(),
            expected: Vec::new(),
        }
    }

    #[must_use]
    pub fn expected(mut self, expected: impl Into<String>) -> Self {
        self.expected.push(expected.into());
        self
    }
}
