use crate::Context;
use core::any::Any;
use core::fmt;
use core::hash::{Hash, Hasher};
use std::borrow::Cow;
use std::rc::{Rc, Weak};

#[derive(Clone, Eq, Hash, PartialEq)]
pub(crate) struct IdKey {
    name: Option<Rc<str>>,
    token: Option<usize>,
}

pub(crate) struct IdInner<'id> {
    ctx: Context<'id>,
    name: Option<Rc<str>>,
    payload: Option<Rc<dyn Any>>,
}

/// A context-free ownership and identity token for an ID user payload.
pub struct IdUser<T: Any>(Rc<T>);

impl<T: Any> IdUser<T> {
    #[must_use]
    pub fn new(payload: T) -> Self {
        Self(Rc::new(payload))
    }

    #[must_use]
    pub fn payload(&self) -> &T {
        &self.0
    }

    fn key(&self) -> usize {
        Rc::as_ptr(&self.0).cast::<()>() as usize
    }

    fn erased(&self) -> Rc<dyn Any> {
        self.0.clone()
    }
}

impl<T: Any> Clone for IdUser<T> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<T: Any> PartialEq for IdUser<T> {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl<T: Any> Eq for IdUser<T> {}

impl<T: Any> Hash for IdUser<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Rc::as_ptr(&self.0).cast::<()>().hash(state);
    }
}

impl<T: Any> fmt::Debug for IdUser<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IdUser").finish_non_exhaustive()
    }
}

/// An interned or payload-bearing identifier with allocation identity.
#[derive(Clone)]
pub struct Id<'id>(pub(crate) Rc<IdInner<'id>>);

impl<'id> Id<'id> {
    fn intern(
        ctx: &Context<'id>,
        name: Option<Rc<str>>,
        token: Option<usize>,
        payload: Option<Rc<dyn Any>>,
    ) -> Self {
        ctx.checkpoint();
        let key = IdKey {
            name: name.clone(),
            token,
        };
        let mut ids = ctx.0.ids.borrow_mut();
        if let Some(existing) = ids.get(&key).and_then(Weak::upgrade) {
            return Self(existing);
        }

        ids.retain(|_, weak| weak.strong_count() != 0);
        let inner = crate::cow::new(IdInner {
            ctx: ctx.clone(),
            name,
            payload,
        });
        ids.insert(key, Rc::downgrade(&inner));
        Self(inner)
    }

    fn anonymous(ctx: &Context<'id>) -> Self {
        ctx.checkpoint();
        Self(crate::cow::new(IdInner {
            ctx: ctx.clone(),
            name: None,
            payload: None,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        &self.0.ctx
    }

    #[must_use]
    pub fn name(&self) -> Option<&str> {
        self.0.name.as_deref()
    }

    #[must_use]
    pub fn user<T: Any>(&self) -> Option<&T> {
        self.0.payload.as_deref()?.downcast_ref()
    }
}

impl<'left, 'right> PartialEq<Id<'right>> for Id<'left> {
    fn eq(&self, other: &Id<'right>) -> bool {
        std::ptr::eq(
            Rc::as_ptr(&self.0).cast::<()>(),
            Rc::as_ptr(&other.0).cast::<()>(),
        )
    }
}

impl Eq for Id<'_> {}

impl Hash for Id<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Rc::as_ptr(&self.0).cast::<()>().hash(state);
    }
}

impl fmt::Debug for Id<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Id")
            .field("name", &self.name())
            .field("has_user", &self.0.payload.is_some())
            .finish_non_exhaustive()
    }
}

impl<'id> Context<'id> {
    #[must_use]
    pub fn id<'name>(&self, name: impl IntoName<'name>) -> Id<'id> {
        Id::intern(self, Some(Rc::from(name.into_name().as_ref())), None, None)
    }

    #[must_use]
    pub fn anonymous_id(&self) -> Id<'id> {
        Id::anonymous(self)
    }

    #[must_use]
    pub fn id_with_user<'name, T: Any>(
        &self,
        name: impl IntoName<'name>,
        user: &IdUser<T>,
    ) -> Id<'id> {
        Id::intern(
            self,
            Some(Rc::from(name.into_name().as_ref())),
            Some(user.key()),
            Some(user.erased()),
        )
    }

    #[must_use]
    pub fn anonymous_id_with_user<T: Any>(&self, user: &IdUser<T>) -> Id<'id> {
        Id::intern(self, None, Some(user.key()), Some(user.erased()))
    }
}

/// A context-resolved identifier argument.
#[derive(Clone, Debug)]
pub enum IdArg<'id, 'name> {
    Id(Id<'id>),
    Name(Cow<'name, str>),
}

mod private {
    pub trait Sealed {}

    impl<'id> Sealed for super::Id<'id> {}
    impl<'id> Sealed for &super::Id<'id> {}
    impl Sealed for &str {}
    impl Sealed for String {}
    impl Sealed for &String {}
    impl Sealed for std::borrow::Cow<'_, str> {}
}

/// Converts an ID or name into a value resolved by the receiving context.
pub trait IntoIdArg<'id, 'name>: private::Sealed {
    fn into_id_arg(self) -> IdArg<'id, 'name>;
}

impl<'id, 'name> IntoIdArg<'id, 'name> for Id<'id> {
    fn into_id_arg(self) -> IdArg<'id, 'name> {
        IdArg::Id(self)
    }
}

impl<'id, 'name> IntoIdArg<'id, 'name> for &Id<'id> {
    fn into_id_arg(self) -> IdArg<'id, 'name> {
        IdArg::Id(self.clone())
    }
}

impl<'id, 'name> IntoIdArg<'id, 'name> for &'name str {
    fn into_id_arg(self) -> IdArg<'id, 'name> {
        IdArg::Name(Cow::Borrowed(self))
    }
}

impl<'id, 'name> IntoIdArg<'id, 'name> for String {
    fn into_id_arg(self) -> IdArg<'id, 'name> {
        IdArg::Name(Cow::Owned(self))
    }
}

impl<'id, 'name> IntoIdArg<'id, 'name> for &'name String {
    fn into_id_arg(self) -> IdArg<'id, 'name> {
        IdArg::Name(Cow::Borrowed(self.as_str()))
    }
}

impl<'id, 'name> IntoIdArg<'id, 'name> for Cow<'name, str> {
    fn into_id_arg(self) -> IdArg<'id, 'name> {
        IdArg::Name(self)
    }
}

/// Converts string-like values while preserving an available borrow.
pub trait IntoName<'name>: private::Sealed {
    fn into_name(self) -> Cow<'name, str>;
}

impl<'name> IntoName<'name> for &'name str {
    fn into_name(self) -> Cow<'name, str> {
        Cow::Borrowed(self)
    }
}

impl<'name> IntoName<'name> for String {
    fn into_name(self) -> Cow<'name, str> {
        Cow::Owned(self)
    }
}

impl<'name> IntoName<'name> for &'name String {
    fn into_name(self) -> Cow<'name, str> {
        Cow::Borrowed(self.as_str())
    }
}

impl<'name> IntoName<'name> for Cow<'name, str> {
    fn into_name(self) -> Cow<'name, str> {
        self
    }
}

impl<'id> IdArg<'id, '_> {
    #[must_use]
    pub(crate) fn resolve(self, ctx: &Context<'id>) -> Id<'id> {
        match self {
            Self::Id(id) => id,
            Self::Name(name) => ctx.id(name),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct DropProbe(Arc<AtomicUsize>);

    impl Drop for DropProbe {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[test]
    fn token_interning_is_context_local_and_weak_table_is_cycle_free() {
        let drops = Arc::new(AtomicUsize::new(0));
        let token = IdUser::new(DropProbe(Arc::clone(&drops)));

        Context::with(|left| {
            let first = left.id_with_user("payload", &token);
            let repeated = left.id_with_user("payload", &token);
            assert_eq!(first, repeated);

            Context::with(|right| {
                let foreign = right.id_with_user("payload", &token);
                assert_ne!(first, foreign);
            });

            drop(first);
            drop(repeated);
            assert_eq!(drops.load(Ordering::Relaxed), 0);
        });

        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(token);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn dead_intern_entries_are_replaced_without_owning_ids() {
        Context::with(|ctx| {
            let first = ctx.id("temporary");
            let weak = Rc::downgrade(&first.0);
            drop(first);
            assert!(weak.upgrade().is_none());

            let replacement = ctx.id("temporary");
            assert_eq!(replacement.name(), Some("temporary"));
            assert_eq!(ctx.0.ids.borrow().len(), 1);
        });
    }
}
