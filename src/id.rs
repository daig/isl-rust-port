use crate::Context;
use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::num::NonZeroU64;
use core::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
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

/// Application data indexed by token identity, independent of identifier names.
#[derive(Clone, Debug)]
pub struct IdMap<V>(HashMap<IdToken, V>);
impl<V> Default for IdMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> IdMap<V> {
    #[must_use]
    pub fn new() -> Self {
        Self(HashMap::new())
    }

    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self(HashMap::with_capacity(capacity))
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn insert_token(&mut self, value: V) -> IdToken {
        let token = IdToken::fresh();
        self.0.insert(token, value);
        token
    }

    pub fn bind<'name>(&mut self, ctx: &Context, name: impl IntoName<'name>, value: V) -> Id {
        ctx.id_with_token(name, self.insert_token(value))
    }

    pub fn bind_anonymous(&mut self, ctx: &Context, value: V) -> Id {
        ctx.anonymous_id_with_token(self.insert_token(value))
    }

    /// # Panics
    /// Panics if the identifier has no token.
    #[track_caller]
    pub fn insert_for_id(&mut self, id: &Id, value: V) -> Option<V> {
        self.0
            .insert(id.token().expect("identifier has no token"), value)
    }

    #[must_use]
    pub fn get_by_token(&self, token: IdToken) -> Option<&V> {
        self.0.get(&token)
    }

    #[must_use]
    pub fn get(&self, id: &Id) -> Option<&V> {
        self.get_by_token(id.token()?)
    }

    pub fn get_mut(&mut self, id: &Id) -> Option<&mut V> {
        self.0.get_mut(&id.token()?)
    }

    pub fn remove(&mut self, id: &Id) -> Option<V> {
        self.0.remove(&id.token()?)
    }

    #[must_use]
    pub fn contains(&self, id: &Id) -> bool {
        self.get(id).is_some()
    }
}
#[derive(Default)]
pub(crate) struct IdTable {
    plain: HashMap<Rc<str>, Weak<IdInner>>,
    named_tokens: HashMap<IdToken, HashMap<Rc<str>, Weak<IdInner>>>,
    anonymous_tokens: HashMap<IdToken, Weak<IdInner>>,
}

impl IdTable {
    fn plain(&self, name: &str) -> Option<Rc<IdInner>> {
        record_key_probe();
        self.plain.get(name).and_then(Weak::upgrade)
    }

    fn token(&self, name: Option<&str>, token: IdToken) -> Option<Rc<IdInner>> {
        record_key_probe();
        match name {
            Some(name) => self.named_tokens.get(&token).and_then(|ids| {
                record_key_probe();
                ids.get(name).and_then(Weak::upgrade)
            }),
            None => self.anonymous_tokens.get(&token).and_then(Weak::upgrade),
        }
    }

    fn insert(&mut self, inner: &Rc<IdInner>) {
        let weak = Rc::downgrade(inner);
        match (inner.name.as_ref(), inner.token) {
            (Some(name), None) => {
                record_key_probe();
                self.plain.insert(Rc::clone(name), weak);
            }
            (Some(name), Some(token)) => {
                record_key_probe();
                let ids = self.named_tokens.entry(token).or_default();
                record_key_probe();
                ids.insert(Rc::clone(name), weak);
            }
            (None, Some(token)) => {
                record_key_probe();
                self.anonymous_tokens.insert(token, weak);
            }
            (None, None) => {}
        }
    }

    fn remove(&mut self, name: Option<&str>, token: Option<IdToken>, inner: *const IdInner) {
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
                let remove_bucket = self.named_tokens.get_mut(&token).is_some_and(|ids| {
                    record_key_probe();
                    if ids.get(name).is_some_and(|weak| weak.as_ptr() == inner) {
                        ids.remove(name);
                    }
                    ids.is_empty()
                });
                if remove_bucket {
                    self.named_tokens.remove(&token);
                }
            }
            (None, Some(token)) => {
                record_key_probe();
                if self
                    .anonymous_tokens
                    .get(&token)
                    .is_some_and(|weak| weak.as_ptr() == inner)
                {
                    self.anonymous_tokens.remove(&token);
                }
            }
            (None, None) => {}
        }
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.plain.len()
            + self.named_tokens.values().map(HashMap::len).sum::<usize>()
            + self.anonymous_tokens.len()
    }
}

pub(crate) struct IdInner {
    ctx: Context,
    name: Option<Rc<str>>,
    token: Option<IdToken>,
    allocation: NonZeroU64,
}

impl Drop for IdInner {
    fn drop(&mut self) {
        let inner = std::ptr::from_ref(self);
        if let Ok(mut ids) = self.ctx.ids().try_borrow_mut() {
            ids.remove(self.name.as_deref(), self.token, inner);
        }
    }
}

static NEXT_ID_TOKEN: AtomicU64 = AtomicU64::new(1);
static NEXT_ID_ALLOCATION: AtomicU64 = AtomicU64::new(1);

fn next_identity(counter: &AtomicU64, exhausted: &str) -> NonZeroU64 {
    // AtomicU64::try_update requires Rust 1.95; the crate supports Rust 1.88.
    let mut value = counter.load(AtomicOrdering::Relaxed);
    loop {
        let next = value
            .checked_add(1)
            .unwrap_or_else(|| panic!("{exhausted}"));
        match counter.compare_exchange_weak(
            value,
            next,
            AtomicOrdering::Relaxed,
            AtomicOrdering::Relaxed,
        ) {
            Ok(previous) => {
                return NonZeroU64::new(previous).expect("identity counter starts nonzero");
            }
            Err(actual) => value = actual,
        }
    }
}

/// An opaque, context-free identity token for owner-scoped ID data.
#[repr(transparent)]
#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub struct IdToken(NonZeroU64);

impl IdToken {
    /// Mints an identity token that is never reused during this process.
    ///
    /// # Panics
    ///
    /// Panics if the process exhausts the token identity space.
    #[must_use]
    pub fn fresh() -> Self {
        Self(next_identity(
            &NEXT_ID_TOKEN,
            "IdToken identity space exhausted",
        ))
    }
}

impl fmt::Debug for IdToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("IdToken(..)")
    }
}

/// An interned identifier with allocation identity and an optional owner token.
#[derive(Clone)]
pub struct Id(pub(crate) Rc<IdInner>);

impl Id {
    fn allocate(ctx: &Context, name: Option<Rc<str>>, token: Option<IdToken>) -> Self {
        ctx.record_op();
        record_id_allocation();
        Self(crate::cow::new(IdInner {
            ctx: ctx.clone(),
            name,
            token,
            allocation: next_identity(
                &NEXT_ID_ALLOCATION,
                "Id allocation identity space exhausted",
            ),
        }))
    }

    fn owned_name(name: Cow<'_, str>) -> Rc<str> {
        record_name_allocation();
        match name {
            Cow::Borrowed(name) => Rc::from(name),
            Cow::Owned(name) => Rc::from(name),
        }
    }

    fn intern_plain(ctx: &Context, name: Cow<'_, str>) -> Self {
        if let Some(existing) = ctx.ids().borrow().plain(name.as_ref()) {
            return Self(existing);
        }

        let id = Self::allocate(ctx, Some(Self::owned_name(name)), None);
        ctx.ids().borrow_mut().insert(&id.0);
        id
    }

    fn intern_token(ctx: &Context, name: Option<Cow<'_, str>>, token: IdToken) -> Self {
        if let Some(existing) = ctx.ids().borrow().token(name.as_deref(), token) {
            return Self(existing);
        }

        let name = name.map(Self::owned_name);
        let id = Self::allocate(ctx, name, Some(token));
        ctx.ids().borrow_mut().insert(&id.0);
        id
    }

    fn anonymous(ctx: &Context) -> Self {
        Self::allocate(ctx, None, None)
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0.ctx
    }

    #[must_use]
    pub fn name(&self) -> Option<&str> {
        self.0.name.as_deref()
    }

    #[must_use]
    pub fn token(&self) -> Option<IdToken> {
        self.0.token
    }

    pub(crate) fn allocation_key(&self) -> NonZeroU64 {
        self.0.allocation
    }

    /// Compare identifiers using the order of `isl_id_cmp`.
    ///
    /// Named identifiers precede anonymous ones, with names compared lexicographically.
    /// For equal names, a missing token precedes any token, and tokens are ordered by
    /// creation. Distinct Rust identifiers that still tie are ordered by allocation.
    #[must_use]
    pub fn cmp_c(&self, other: &Id) -> Ordering {
        let by_name = match (self.name(), other.name()) {
            (Some(left), Some(right)) => left.cmp(right),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => Ordering::Equal,
        };
        by_name
            .then_with(|| {
                self.token()
                    .map(|token| token.0)
                    .cmp(&other.token().map(|token| token.0))
            })
            .then_with(|| self.0.allocation.cmp(&other.0.allocation))
    }
}

impl PartialEq for Id {
    fn eq(&self, other: &Id) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Id {}

impl Hash for Id {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.name(), self.token()).hash(state);
        if self.name().is_none() && self.token().is_none() {
            self.0.allocation.hash(state);
        }
    }
}

impl fmt::Debug for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Id")
            .field("name", &self.name())
            .field("has_token", &self.0.token.is_some())
            .finish_non_exhaustive()
    }
}

impl Context {
    #[must_use]
    pub fn id<'name>(&self, name: impl IntoName<'name>) -> Id {
        Id::intern_plain(self, name.into_name())
    }

    #[must_use]
    pub fn anonymous_id(&self) -> Id {
        Id::anonymous(self)
    }

    #[must_use]
    pub fn id_with_token<'name>(&self, name: impl IntoName<'name>, token: IdToken) -> Id {
        Id::intern_token(self, Some(name.into_name()), token)
    }

    #[must_use]
    pub fn anonymous_id_with_token(&self, token: IdToken) -> Id {
        Id::intern_token(self, None, token)
    }
}

/// A context-resolved identifier argument.
#[derive(Clone, Debug)]
pub enum IdArg<'a> {
    Id(Id),
    Name(Cow<'a, str>),
}

mod private {
    pub trait Sealed {}

    impl Sealed for super::IdArg<'_> {}
    impl Sealed for super::Id {}
    impl Sealed for &super::Id {}
    impl Sealed for &str {}
    impl Sealed for String {}
    impl Sealed for &String {}
    impl Sealed for std::borrow::Cow<'_, str> {}
}

/// Converts an ID or name into a value resolved by the receiving context.
pub trait IntoIdArg<'name>: private::Sealed {
    fn into_id_arg(self) -> IdArg<'name>;
}

impl<'a> IntoIdArg<'a> for IdArg<'a> {
    fn into_id_arg(self) -> IdArg<'a> {
        self
    }
}

impl<'name> IntoIdArg<'name> for Id {
    fn into_id_arg(self) -> IdArg<'name> {
        IdArg::Id(self)
    }
}

impl<'name> IntoIdArg<'name> for &Id {
    fn into_id_arg(self) -> IdArg<'name> {
        IdArg::Id(self.clone())
    }
}

impl<'name> IntoIdArg<'name> for &'name str {
    fn into_id_arg(self) -> IdArg<'name> {
        IdArg::Name(Cow::Borrowed(self))
    }
}

impl<'name> IntoIdArg<'name> for String {
    fn into_id_arg(self) -> IdArg<'name> {
        IdArg::Name(Cow::Owned(self))
    }
}

impl<'name> IntoIdArg<'name> for &'name String {
    fn into_id_arg(self) -> IdArg<'name> {
        IdArg::Name(Cow::Borrowed(self.as_str()))
    }
}

impl<'name> IntoIdArg<'name> for Cow<'name, str> {
    fn into_id_arg(self) -> IdArg<'name> {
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

impl IdArg<'_> {
    #[must_use]
    #[track_caller]
    pub(crate) fn resolve(self, ctx: &Context) -> Id {
        match self {
            Self::Id(id) => {
                id.ctx().assert_same(ctx);
                id
            }
            Self::Name(name) => ctx.id(name),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{HashMap, HashSet};
    use std::mem::size_of;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread;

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
    fn token_values_are_opaque_copyable_hash_keys_with_a_niche() {
        let first = IdToken::fresh();
        let copied = first;
        let second = IdToken::fresh();
        assert_eq!(first, copied);
        assert_ne!(first, second);
        assert_eq!(format!("{first:?}"), "IdToken(..)");
        assert_eq!(size_of::<Option<IdToken>>(), size_of::<IdToken>());

        let mut owners = HashMap::new();
        owners.insert(first, "first");
        owners.insert(second, "second");
        assert_eq!(owners[&copied], "first");
        assert_eq!(owners.len(), 2);
    }

    #[test]
    fn concurrent_token_minting_has_no_duplicates() {
        const THREADS: usize = 8;
        const TOKENS_PER_THREAD: usize = 512;
        let tokens = (0..THREADS)
            .map(|_| {
                thread::spawn(|| {
                    (0..TOKENS_PER_THREAD)
                        .map(|_| IdToken::fresh())
                        .collect::<Vec<_>>()
                })
            })
            .flat_map(|thread| thread.join().expect("token minting thread"))
            .collect::<HashSet<_>>();
        assert_eq!(tokens.len(), THREADS * TOKENS_PER_THREAD);
    }

    #[test]
    fn token_interning_is_context_local_and_weak_table_is_cycle_free() {
        let token = IdToken::fresh();

        Context::with(|left| {
            let first = left.id_with_token("payload", token);
            let repeated = left.id_with_token("payload", token);
            let renamed = left.id_with_token("renamed", token);
            let plain = left.id("payload");
            let anonymous = left.anonymous_id_with_token(token);
            assert_eq!(first, repeated);
            assert_ne!(first, renamed);
            assert_ne!(first, plain);
            assert_eq!(first.token(), Some(token));
            assert_eq!(renamed.token(), Some(token));
            assert_eq!(anonymous, left.anonymous_id_with_token(token));
            assert_ne!(left.anonymous_id(), left.anonymous_id());

            Context::with(|right| {
                let foreign = right.id_with_token("payload", token);
                assert_ne!(first, foreign);
                assert_eq!(foreign.token(), Some(token));
            });

            let weak = Rc::downgrade(&first.0);
            drop(first);
            drop(repeated);
            assert!(weak.upgrade().is_none());
            let replacement = left.id_with_token("payload", token);
            assert_eq!(replacement.token(), Some(token));
        });
    }

    #[test]
    fn registry_alone_owns_payload_lifecycle() {
        let drops = Arc::new(AtomicUsize::new(0));
        let token = IdToken::fresh();
        let mut owners = HashMap::new();
        owners.insert(token, DropProbe(Arc::clone(&drops)));

        Context::with(|ctx| {
            let id = ctx.id_with_token("payload", token);
            assert!(owners.contains_key(&id.token().expect("tokenized ID")));
            assert_eq!(drops.load(Ordering::Relaxed), 0);
            owners.remove(&token);
            assert_eq!(drops.load(Ordering::Relaxed), 1);
            assert_eq!(id.name(), Some("payload"));
            assert_eq!(id.token(), Some(token));
            assert!(!owners.contains_key(&token));
        });

        drop(owners);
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
            assert_eq!(ctx.ids().borrow().len(), 1);
        });
    }

    #[test]
    fn live_hits_borrow_names_and_allocate_no_intern_storage() {
        Context::with(|ctx| {
            let live = ctx.id("stable");
            let table_len = ctx.ids().borrow().len();

            reset_cost_counts();
            for _ in 0..10_000 {
                assert_eq!(ctx.id("stable"), live);
            }

            assert_eq!(cost_counts(), (10_000, 0, 0));
            assert_eq!(ctx.ids().borrow().len(), table_len);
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
    fn token_hits_do_not_clone_names_or_allocate_intern_storage() {
        Context::with(|ctx| {
            let token = IdToken::fresh();
            let named = ctx.id_with_token("named", token);
            let anonymous = ctx.anonymous_id_with_token(token);

            reset_cost_counts();
            assert_eq!(ctx.id_with_token("named", token), named);
            assert_eq!(ctx.anonymous_id_with_token(token), anonymous);
            assert_eq!(cost_counts(), (3, 0, 0));
        });
    }

    #[test]
    fn a_borrowed_table_during_last_drop_leaves_one_replaceable_weak_entry() {
        Context::with(|ctx| {
            let first = ctx.id("reentrant");
            let weak = Rc::downgrade(&first.0);
            let table = ctx.ids().borrow();
            drop(first);
            assert!(weak.upgrade().is_none());
            assert_eq!(table.len(), 1);
            drop(table);

            let replacement = ctx.id("reentrant");
            assert_eq!(replacement.name(), Some("reentrant"));
            assert_eq!(ctx.ids().borrow().len(), 1);
        });
    }
}
