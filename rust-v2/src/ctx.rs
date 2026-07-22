//! Context identity, options, and scoped operation state.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::rc::Rc;

pub mod cancel;
pub mod options;

pub use cancel::{CancelKind, CancelScope, CancelToken, Cancelled, ScopeError};
#[cfg(feature = "polynomial")]
pub use options::BoundAlgorithm;
pub use options::ScheduleAlgorithm;

use crate::id::IdInterner;
use crate::private::int::Integer;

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
    exact: ExactState,
}

struct ExactState {
    zero: Integer,
    one: Integer,
    normalize_gcd: RefCell<Integer>,
}
impl Context {
    /// Creates an independent context with the documented default options.
    pub fn new() -> Self {
        Self {
            inner: Rc::new(ContextInner {
                options: ContextOptions::new(),
                ids: IdInterner::new(),
                operations: OperationState::new(),
                exact: ExactState {
                    zero: Integer::zero(),
                    one: Integer::one(),
                    normalize_gcd: RefCell::new(Integer::zero()),
                },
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

    #[inline]
    pub(crate) fn exact_zero(&self) -> &Integer {
        &self.inner.exact.zero
    }

    #[inline]
    pub(crate) fn exact_one(&self) -> &Integer {
        &self.inner.exact.one
    }

    pub(crate) fn normalize_rational(&self, numerator: &mut Integer, denominator: &mut Integer) {
        assert!(
            !denominator.is_zero(),
            "cannot normalize a zero denominator"
        );
        if denominator.sign() == Ordering::Less {
            denominator.neg_assign();
            numerator.neg_assign();
        }

        let mut gcd = self.inner.exact.normalize_gcd.borrow_mut();
        gcd.set_gcd(numerator, denominator);
        if gcd.is_one() {
            return;
        }
        numerator.div_exact_assign(&gcd);
        denominator.div_exact_assign(&gcd);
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
