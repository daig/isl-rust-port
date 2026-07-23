//! Transactional storage for concrete tuple-typed handles.

use std::marker::PhantomData;

use crate::private::shared::{CloneForWrite, CowHandle};
use crate::{MapSpace, SetSpace, TupleSpec};

/// Private storage for a checked set space and one descriptor-erased payload.
#[must_use]
pub(crate) struct TypedSetHandle<S: TupleSpec, P> {
    space: SetSpace<S>,
    payload: CowHandle<P>,
    invariant: PhantomData<fn(S, P) -> (S, P)>,
}

/// Private storage for a checked map space and one descriptor-erased payload.
#[must_use]
pub(crate) struct TypedMapHandle<D: TupleSpec, R: TupleSpec, P> {
    space: MapSpace<D, R>,
    payload: CowHandle<P>,
    invariant: PhantomData<fn(D, R, P) -> (D, R, P)>,
}

impl<S: TupleSpec, P> TypedSetHandle<S, P> {
    pub(crate) fn new_checked(
        space: SetSpace<S>,
        payload: P,
        validate: impl FnOnce(&SetSpace<S>, &P),
    ) -> Self {
        validate(&space, &payload);
        Self {
            space,
            payload: CowHandle::new(payload),
            invariant: PhantomData,
        }
    }

    pub(crate) fn space(&self) -> &SetSpace<S> {
        &self.space
    }

    pub(crate) fn payload(&self) -> &P {
        self.payload.get()
    }

    pub(crate) fn same_payload_allocation(&self, other: &Self) -> bool {
        self.payload.ptr_eq(&other.payload)
    }

    pub(crate) fn from_parts(
        space: SetSpace<S>,
        payload: CowHandle<P>,
        validate: impl FnOnce(&SetSpace<S>, &P),
    ) -> Self {
        validate(&space, payload.get());
        Self {
            space,
            payload,
            invariant: PhantomData,
        }
    }

    pub(crate) fn into_parts(self) -> (SetSpace<S>, CowHandle<P>) {
        (self.space, self.payload)
    }

    pub(crate) fn transaction<T: TupleSpec>(
        mut self,
        update: impl FnOnce(&SetSpace<S>, &mut P) -> SetSpace<T>,
        validate: impl FnOnce(&SetSpace<T>, &P),
    ) -> TypedSetHandle<T, P>
    where
        P: CloneForWrite,
    {
        let space = update(&self.space, self.payload.make_mut());
        validate(&space, self.payload.get());
        TypedSetHandle {
            space,
            payload: self.payload,
            invariant: PhantomData,
        }
    }

    pub(crate) fn retag<T: TupleSpec>(
        self,
        space: SetSpace<T>,
        validate: impl FnOnce(&SetSpace<T>, &P),
    ) -> TypedSetHandle<T, P> {
        validate(&space, self.payload.get());
        TypedSetHandle {
            space,
            payload: self.payload,
            invariant: PhantomData,
        }
    }
}

impl<S: TupleSpec, P> Clone for TypedSetHandle<S, P> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            payload: self.payload.clone(),
            invariant: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec, P> TypedMapHandle<D, R, P> {
    pub(crate) fn new_checked(
        space: MapSpace<D, R>,
        payload: P,
        validate: impl FnOnce(&MapSpace<D, R>, &P),
    ) -> Self {
        validate(&space, &payload);
        Self {
            space,
            payload: CowHandle::new(payload),
            invariant: PhantomData,
        }
    }

    pub(crate) fn space(&self) -> &MapSpace<D, R> {
        &self.space
    }

    pub(crate) fn payload(&self) -> &P {
        self.payload.get()
    }

    pub(crate) fn same_payload_allocation(&self, other: &Self) -> bool {
        self.payload.ptr_eq(&other.payload)
    }

    pub(crate) fn from_parts(
        space: MapSpace<D, R>,
        payload: CowHandle<P>,
        validate: impl FnOnce(&MapSpace<D, R>, &P),
    ) -> Self {
        validate(&space, payload.get());
        Self {
            space,
            payload,
            invariant: PhantomData,
        }
    }

    pub(crate) fn into_parts(self) -> (MapSpace<D, R>, CowHandle<P>) {
        (self.space, self.payload)
    }

    pub(crate) fn transaction<A: TupleSpec, B: TupleSpec>(
        mut self,
        update: impl FnOnce(&MapSpace<D, R>, &mut P) -> MapSpace<A, B>,
        validate: impl FnOnce(&MapSpace<A, B>, &P),
    ) -> TypedMapHandle<A, B, P>
    where
        P: CloneForWrite,
    {
        let space = update(&self.space, self.payload.make_mut());
        validate(&space, self.payload.get());
        TypedMapHandle {
            space,
            payload: self.payload,
            invariant: PhantomData,
        }
    }

    pub(crate) fn retag<A: TupleSpec, B: TupleSpec>(
        self,
        space: MapSpace<A, B>,
        validate: impl FnOnce(&MapSpace<A, B>, &P),
    ) -> TypedMapHandle<A, B, P> {
        validate(&space, self.payload.get());
        TypedMapHandle {
            space,
            payload: self.payload,
            invariant: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec, P> Clone for TypedMapHandle<D, R, P> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            payload: self.payload.clone(),
            invariant: PhantomData,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use crate::private::shared::CloneForWrite;
    use crate::{Context, Dyn};

    use super::*;

    struct Payload {
        width: usize,
        clones: Cell<usize>,
    }

    impl CloneForWrite for Payload {
        fn clone_for_write(&self) -> Self {
            Self {
                width: self.width,
                clones: Cell::new(self.clones.get() + 1),
            }
        }
    }

    #[test]
    fn set_transaction_commits_space_and_payload_together() {
        let context = Context::new();
        let space = SetSpace::anonymous(&context, 0, 2);
        let handle = TypedSetHandle::<Dyn, _>::new_checked(
            space,
            Payload {
                width: 2,
                clones: Cell::new(0),
            },
            |space, payload| {
                assert_eq!(
                    space.as_space().tuple_dim(crate::SpaceTuple::Set),
                    payload.width
                );
            },
        );
        let updated = handle.transaction(
            |space, payload| {
                payload.width = 3;
                SetSpace::anonymous(space.as_space().ctx(), 0, 3)
            },
            |space, payload| {
                assert_eq!(
                    space.as_space().tuple_dim(crate::SpaceTuple::Set),
                    payload.width
                );
            },
        );
        assert_eq!(updated.payload().width, 3);
    }
}
