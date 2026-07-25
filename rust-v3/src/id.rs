use crate::Context;
use core::any::Any;
use core::fmt;
use core::hash::{Hash, Hasher};
use std::borrow::Cow;
use std::collections::HashMap;
use std::rc::{Rc, Weak};

#[cfg(test)]
use std::cell::Cell;

#[cfg(test)]
thread_local! {
    static KEY_PROBES: Cell<usize> = const { Cell::new(0) };
    static NAME_ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    static ID_ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

#[inline]
fn record_key_probe() {
    #[cfg(test)]
    KEY_PROBES.with(|probes| probes.set(probes.get() + 1));
}

#[inline]
fn record_name_allocation() {
    #[cfg(test)]
    NAME_ALLOCATIONS.with(|allocations| allocations.set(allocations.get() + 1));
}

#[inline]
fn record_id_allocation() {
    #[cfg(test)]
    ID_ALLOCATIONS.with(|allocations| allocations.set(allocations.get() + 1));
}

#[derive(Default)]
pub(crate) struct IdTable<'id> {
    plain: HashMap<Rc<str>, Weak<IdInner<'id>>>,
    named_users: HashMap<usize, HashMap<Rc<str>, Weak<IdInner<'id>>>>,
    anonymous_users: HashMap<usize, Weak<IdInner<'id>>>,
}

impl<'id> IdTable<'id> {
    fn plain(&self, name: &str) -> Option<Rc<IdInner<'id>>> {
        record_key_probe();
        self.plain.get(name).and_then(Weak::upgrade)
    }

    fn user(&self, name: Option<&str>, token: usize) -> Option<Rc<IdInner<'id>>> {
        record_key_probe();
        match name {
            Some(name) => self.named_users.get(&token).and_then(|ids| {
                record_key_probe();
                ids.get(name).and_then(Weak::upgrade)
            }),
            None => self.anonymous_users.get(&token).and_then(Weak::upgrade),
        }
    }

    fn insert(&mut self, inner: &Rc<IdInner<'id>>) {
        let weak = Rc::downgrade(inner);
        match (inner.name.as_ref(), inner.token) {
            (Some(name), None) => {
                record_key_probe();
                self.plain.insert(Rc::clone(name), weak);
            }
            (Some(name), Some(token)) => {
                record_key_probe();
                let ids = self.named_users.entry(token).or_default();
                record_key_probe();
                ids.insert(Rc::clone(name), weak);
            }
            (None, Some(token)) => {
                record_key_probe();
                self.anonymous_users.insert(token, weak);
            }
            (None, None) => {}
        }
    }

    fn remove(&mut self, name: Option<&str>, token: Option<usize>, inner: *const IdInner<'id>) {
        match (name, token) {
            (Some(name), None) => {
                record_key_probe();
                if self
                    .plain
                    .get(name)
                    .is_some_and(|weak| weak.as_ptr() == inner)
                {
                    self.plain.remove(name);
                }
            }
            (Some(name), Some(token)) => {
                record_key_probe();
                let remove_bucket = self.named_users.get_mut(&token).is_some_and(|ids| {
                    record_key_probe();
                    if ids.get(name).is_some_and(|weak| weak.as_ptr() == inner) {
                        ids.remove(name);
                    }
                    ids.is_empty()
                });
                if remove_bucket {
                    self.named_users.remove(&token);
                }
            }
            (None, Some(token)) => {
                record_key_probe();
                if self
                    .anonymous_users
                    .get(&token)
                    .is_some_and(|weak| weak.as_ptr() == inner)
                {
                    self.anonymous_users.remove(&token);
                }
            }
            (None, None) => {}
        }
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.plain.len()
            + self.named_users.values().map(HashMap::len).sum::<usize>()
            + self.anonymous_users.len()
    }
}

pub(crate) struct IdInner<'id> {
    ctx: Context<'id>,
    name: Option<Rc<str>>,
    token: Option<usize>,
    payload: Option<Rc<dyn Any>>,
}

impl Drop for IdInner<'_> {
    fn drop(&mut self) {
        let inner = std::ptr::from_ref(self);
        if let Ok(mut ids) = self.ctx.0.ids.try_borrow_mut() {
            ids.remove(self.name.as_deref(), self.token, inner);
        }
    }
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
    fn allocate(
        ctx: &Context<'id>,
        name: Option<Rc<str>>,
        token: Option<usize>,
        payload: Option<Rc<dyn Any>>,
    ) -> Self {
        ctx.checkpoint();
        record_id_allocation();
        Self(crate::cow::new(IdInner {
            ctx: ctx.clone(),
            name,
            token,
            payload,
        }))
    }

    fn owned_name(name: Cow<'_, str>) -> Rc<str> {
        record_name_allocation();
        match name {
            Cow::Borrowed(name) => Rc::from(name),
            Cow::Owned(name) => Rc::from(name),
        }
    }

    fn intern_plain(ctx: &Context<'id>, name: Cow<'_, str>) -> Self {
        if let Some(existing) = ctx.0.ids.borrow().plain(name.as_ref()) {
            return Self(existing);
        }

        let id = Self::allocate(ctx, Some(Self::owned_name(name)), None, None);
        ctx.0.ids.borrow_mut().insert(&id.0);
        id
    }

    fn intern_user(
        ctx: &Context<'id>,
        name: Option<Cow<'_, str>>,
        user: usize,
        payload: impl FnOnce() -> Rc<dyn Any>,
    ) -> Self {
        if let Some(existing) = ctx.0.ids.borrow().user(name.as_deref(), user) {
            return Self(existing);
        }

        let name = name.map(Self::owned_name);
        let id = Self::allocate(ctx, name, Some(user), Some(payload()));
        ctx.0.ids.borrow_mut().insert(&id.0);
        id
    }

    fn anonymous(ctx: &Context<'id>) -> Self {
        Self::allocate(ctx, None, None, None)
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
        Id::intern_plain(self, name.into_name())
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
        Id::intern_user(self, Some(name.into_name()), user.key(), || user.erased())
    }

    #[must_use]
    pub fn anonymous_id_with_user<T: Any>(&self, user: &IdUser<T>) -> Id<'id> {
        Id::intern_user(self, None, user.key(), || user.erased())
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
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    fn reset_cost_counts() {
        KEY_PROBES.with(|probes| probes.set(0));
        NAME_ALLOCATIONS.with(|allocations| allocations.set(0));
        ID_ALLOCATIONS.with(|allocations| allocations.set(0));
    }

    fn cost_counts() -> (usize, usize, usize) {
        (
            KEY_PROBES.with(Cell::get),
            NAME_ALLOCATIONS.with(Cell::get),
            ID_ALLOCATIONS.with(Cell::get),
        )
    }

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

    #[test]
    fn live_hits_borrow_names_and_allocate_no_intern_storage() {
        Context::with(|ctx| {
            let live = ctx.id("stable");
            let table_len = ctx.0.ids.borrow().len();

            reset_cost_counts();
            for _ in 0..10_000 {
                assert_eq!(ctx.id("stable"), live);
            }

            assert_eq!(cost_counts(), (10_000, 0, 0));
            assert_eq!(ctx.0.ids.borrow().len(), table_len);
        });
    }

    #[test]
    fn collision_free_construction_and_lookup_have_linear_probe_counts() {
        const COUNT: usize = 2_048;

        Context::with(|ctx| {
            reset_cost_counts();
            let ids = (0..COUNT)
                .map(|index| ctx.id(format!("id-{index}")))
                .collect::<Vec<_>>();
            assert_eq!(cost_counts(), (COUNT * 2, COUNT, COUNT));

            reset_cost_counts();
            for id in &ids {
                assert_eq!(ctx.id(id.name().expect("named ID")), *id);
            }
            assert_eq!(cost_counts(), (COUNT, 0, 0));
        });
    }

    #[test]
    fn user_token_hits_do_not_clone_names_or_payload_storage() {
        Context::with(|ctx| {
            let user = IdUser::new(String::from("payload"));
            let named = ctx.id_with_user("named", &user);
            let anonymous = ctx.anonymous_id_with_user(&user);

            reset_cost_counts();
            assert_eq!(ctx.id_with_user("named", &user), named);
            assert_eq!(ctx.anonymous_id_with_user(&user), anonymous);
            assert_eq!(cost_counts(), (3, 0, 0));
        });
    }

    #[test]
    fn a_borrowed_table_during_last_drop_leaves_one_replaceable_weak_entry() {
        Context::with(|ctx| {
            let first = ctx.id("reentrant");
            let weak = Rc::downgrade(&first.0);
            let table = ctx.0.ids.borrow();
            drop(first);
            assert!(weak.upgrade().is_none());
            assert_eq!(table.len(), 1);
            drop(table);

            let replacement = ctx.id("reentrant");
            assert_eq!(replacement.name(), Some("reentrant"));
            assert_eq!(ctx.0.ids.borrow().len(), 1);
        });
    }
}
