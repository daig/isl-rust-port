//! Context identity, options, and scoped operation state.

use std::rc::Rc;

pub mod cancel;
pub mod options;

pub use cancel::{CancelKind, CancelScope, CancelToken, Cancelled, ScopeError};
#[cfg(feature = "polynomial")]
pub use options::BoundAlgorithm;
pub use options::ScheduleAlgorithm;

use crate::id::IdInterner;

use cancel::OperationState;
use options::ContextOptions;

/// Owns one context-local isl object universe and its mutable runtime policy.
#[derive(Clone)]
pub struct Context {
    pub(super) inner: Rc<ContextInner>,
}

pub(super) struct ContextInner {
    options: ContextOptions,
    ids: IdInterner,
    operations: OperationState,
}

impl Context {
    /// Creates an independent context with the documented default options.
    pub fn new() -> Self {
        Self {
            inner: Rc::new(ContextInner {
                options: ContextOptions::new(),
                ids: IdInterner::new(),
                operations: OperationState::new(),
            }),
        }
    }

    #[inline]
    pub(crate) fn same_context(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.inner, &other.inner)
    }

    #[inline]
    pub(crate) fn id_interner(&self) -> &IdInterner {
        &self.inner.ids
    }
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    use super::*;

    assert_not_impl_any!(Context: Send, Sync);

    #[test]
    fn clone_preserves_identity_without_allocating() {
        let context = Context::new();
        let allocations = measure(|| {
            let clone = black_box(context.clone());
            assert!(context.same_context(&clone));
        });
        assert_eq!(allocations.count_total, 0);
    }

    #[test]
    fn separately_created_contexts_are_incompatible() {
        let first = Context::new();
        let second = Context::new();
        assert!(!first.same_context(&second));
    }
}
