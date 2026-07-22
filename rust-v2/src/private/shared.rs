//! Copy-on-write handle substrate.

use std::marker::PhantomData;
use std::rc::{Rc, Weak};

/// Defines the payload-specific cache policy for a shared mutation.
///
/// Implementations clone semantic state and explicitly preserve or clear each
/// cache according to the owning representation's frozen validity table.
pub(crate) trait CloneForWrite: Sized {
    /// Produces the payload installed before mutating a shared handle.
    fn clone_for_write(&self) -> Self;
}

struct Payload<P>(P);

impl<P: CloneForWrite> Clone for Payload<P> {
    #[inline]
    fn clone(&self) -> Self {
        Self(self.0.clone_for_write())
    }
}

/// The sole private handle mechanism for opaque isl values.
#[must_use]
pub(crate) struct CowHandle<P> {
    payload: Rc<Payload<P>>,
    invariant: PhantomData<fn(P) -> P>,
}

/// A non-owning handle used by context-local interners.
#[must_use]
pub(crate) struct WeakHandle<P> {
    payload: Weak<Payload<P>>,
    invariant: PhantomData<fn(P) -> P>,
}

impl<P> CowHandle<P> {
    /// Allocates a handle containing `payload`.
    #[inline]
    pub(crate) fn new(payload: P) -> Self {
        Self {
            payload: Rc::new(Payload(payload)),
            invariant: PhantomData,
        }
    }

    /// Borrows the semantic payload without exposing its `Rc`.
    #[inline]
    pub(crate) fn get(&self) -> &P {
        &self.payload.0
    }

    /// Returns whether two handles name the same payload allocation.
    #[inline]
    pub(crate) fn ptr_eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.payload, &other.payload)
    }
    /// Returns the stable address used for identity hashing.
    #[inline]
    pub(crate) fn identity(&self) -> *const () {
        Rc::as_ptr(&self.payload).cast()
    }

    /// Creates a non-owning handle for an interner.
    #[inline]
    pub(crate) fn downgrade(&self) -> WeakHandle<P> {
        WeakHandle {
            payload: Rc::downgrade(&self.payload),
            invariant: PhantomData,
        }
    }
}
impl<P: CloneForWrite> CowHandle<P> {
    /// Returns a mutable payload, cloning it exactly once when shared.
    ///
    /// `Rc::make_mut` also dissociates weak handles when this is the only
    /// strong handle. That path moves rather than clones `P`, so weak interning
    /// never invokes the cache-clone policy spuriously.
    #[inline]
    pub(crate) fn make_mut(&mut self) -> &mut P {
        &mut Rc::make_mut(&mut self.payload).0
    }
}

impl<P> Clone for CowHandle<P> {
    /// Increments one non-atomic reference count without cloning `P`.
    #[inline]
    fn clone(&self) -> Self {
        Self {
            payload: Rc::clone(&self.payload),
            invariant: PhantomData,
        }
    }
}

impl<P> WeakHandle<P> {
    /// Upgrades a live allocation or returns `None` after its last owner drops.
    #[inline]
    pub(crate) fn upgrade(&self) -> Option<CowHandle<P>> {
        self.payload.upgrade().map(|payload| CowHandle {
            payload,
            invariant: PhantomData,
        })
    }
    /// Returns whether the allocation has no remaining strong owner.
    #[inline]
    pub(crate) fn is_expired(&self) -> bool {
        self.payload.strong_count() == 0
    }

    /// Returns whether two weak handles refer to the same allocation.
    #[inline]
    pub(crate) fn ptr_eq(&self, other: &Self) -> bool {
        Weak::ptr_eq(&self.payload, &other.payload)
    }
}

impl<P> Clone for WeakHandle<P> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            payload: self.payload.clone(),
            invariant: PhantomData,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::hint::black_box;

    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    use super::*;

    struct TestPayload {
        value: i32,
        cache: Cell<Option<i32>>,
        clone_count: Rc<Cell<usize>>,
        context: Option<Rc<DropProbe>>,
    }

    impl CloneForWrite for TestPayload {
        fn clone_for_write(&self) -> Self {
            self.clone_count.set(self.clone_count.get() + 1);
            Self {
                value: self.value,
                cache: Cell::new(None),
                clone_count: Rc::clone(&self.clone_count),
                context: self.context.clone(),
            }
        }
    }

    struct DropProbe(Rc<Cell<usize>>);

    impl Drop for DropProbe {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    fn payload(value: i32, clone_count: &Rc<Cell<usize>>) -> TestPayload {
        TestPayload {
            value,
            cache: Cell::new(Some(value * 2)),
            clone_count: Rc::clone(clone_count),
            context: None,
        }
    }

    assert_not_impl_any!(CowHandle<TestPayload>: Send, Sync);
    assert_not_impl_any!(WeakHandle<TestPayload>: Send, Sync);

    #[test]
    fn clone_and_unique_mutation_allocate_nothing() {
        let clone_count = Rc::new(Cell::new(0));
        let handle = CowHandle::new(payload(3, &clone_count));

        let clone_allocations = measure(|| {
            let clone = black_box(handle.clone());
            black_box(clone.get().value);
        });
        assert_eq!(clone_allocations.count_total, 0);
        assert_eq!(clone_count.get(), 0);

        let mut unique = CowHandle::new(payload(5, &clone_count));
        let mutation_allocations = measure(|| {
            unique.make_mut().value = 8;
        });
        assert_eq!(mutation_allocations.count_total, 0);
        assert_eq!(unique.get().value, 8);
        assert_eq!(clone_count.get(), 0);
    }

    #[test]
    fn shared_write_clones_once_then_reuses_detached_storage() {
        let clone_count = Rc::new(Cell::new(0));
        let original = CowHandle::new(payload(7, &clone_count));
        let mut branch = original.clone();
        assert!(original.ptr_eq(&branch));

        let first_write_allocations = measure(|| {
            let branch_payload = branch.make_mut();
            branch_payload.value = 11;
            assert_eq!(branch_payload.cache.get(), None);
        });
        assert_eq!(first_write_allocations.count_total, 1);
        assert_eq!(clone_count.get(), 1);
        assert!(!original.ptr_eq(&branch));
        assert_eq!(original.get().value, 7);
        assert_eq!(original.get().cache.get(), Some(14));
        assert_eq!(branch.get().value, 11);

        let second_write_allocations = measure(|| {
            branch.make_mut().value = 13;
        });
        assert_eq!(second_write_allocations.count_total, 0);
        assert_eq!(clone_count.get(), 1);
        assert_eq!(branch.get().value, 13);
    }

    #[test]
    fn weak_handles_upgrade_only_while_the_payload_is_owned() {
        let clone_count = Rc::new(Cell::new(0));
        let handle = CowHandle::new(payload(17, &clone_count));
        let weak = handle.downgrade();
        let weak_clone = weak.clone();
        assert!(weak.ptr_eq(&weak_clone));

        let upgraded = weak.upgrade().unwrap();
        assert!(handle.ptr_eq(&upgraded));
        drop(handle);
        assert!(weak.upgrade().is_some());
        drop(upgraded);
        assert!(weak.upgrade().is_none());
        assert!(weak_clone.upgrade().is_none());
        assert_eq!(clone_count.get(), 0);
    }

    #[test]
    fn handles_retain_payload_owned_context_until_the_last_owner() {
        let drops = Rc::new(Cell::new(0));
        let context = Rc::new(DropProbe(Rc::clone(&drops)));
        let clone_count = Rc::new(Cell::new(0));
        let handle = CowHandle::new(TestPayload {
            value: 1,
            cache: Cell::new(None),
            clone_count,
            context: Some(Rc::clone(&context)),
        });
        drop(context);

        let clone = handle.clone();
        drop(handle);
        assert_eq!(drops.get(), 0);
        drop(clone);
        assert_eq!(drops.get(), 1);
    }
    #[test]
    fn immutable_non_clone_payloads_use_the_same_handle() {
        struct ImmutablePayload {
            value: i32,
        }

        let handle = CowHandle::new(ImmutablePayload { value: 23 });
        let weak = handle.downgrade();
        let clone = handle.clone();
        assert_eq!(handle.get().value, 23);
        assert!(handle.ptr_eq(&clone));
        assert_eq!(handle.identity(), clone.identity());
        assert!(!weak.is_expired());
        drop(handle);
        drop(clone);
        assert!(weak.is_expired());
    }
}
