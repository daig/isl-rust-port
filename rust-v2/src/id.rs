//! Interned identifiers and typed user payloads.

use std::any::Any;
use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::private;
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::shared::{CowHandle, WeakHandle};
use crate::{Context, Parse, ParseError};

/// An identifier or a name to resolve in an operation's Context.
pub enum IdArg<'a> {
    /// An existing identifier whose Context identity must match.
    Id(Id),
    /// A name to intern in the target Context.
    Name(Cow<'a, str>),
}

/// Converts an identifier or string into a context-resolved identifier argument.
pub trait IntoIdArg<'a>: private::Sealed {
    /// Converts this value without resolving a name or changing identifier identity.
    fn into_id_arg(self) -> IdArg<'a>;
}

/// Converts an owned or borrowed string into an identifier name.
pub trait IntoName<'a>: private::Sealed {
    /// Preserves a borrowed name when possible and otherwise moves the owned string.
    fn into_name(self) -> Cow<'a, str>;
}

/// A context-owned identifier with allocation identity equality.
pub struct Id {
    handle: CowHandle<IdData>,
}

/// A reusable typed identity token for payload-bearing [`Id`] values.
///
/// Reusing the same token reproduces C's `void *user` identity interning
/// without exposing a raw pointer.
pub struct IdUser<T: Any> {
    value: Rc<T>,
}

pub(crate) struct IdData {
    context: Context,
    name: Option<Box<str>>,
    user: Option<Rc<dyn Any>>,
}

pub(crate) struct IdInterner {
    names: RefCell<HashMap<Box<str>, WeakHandle<IdData>>>,
    anonymous: RefCell<Option<WeakHandle<IdData>>>,
    users: RefCell<HashMap<UserKey, WeakHandle<IdData>>>,
    accesses_until_sweep: Cell<usize>,
}

#[derive(PartialEq, Eq, Hash)]
struct UserKey {
    name: Option<Box<str>>,
    identity: usize,
}

impl<T: Any> IdUser<T> {
    /// Creates one reusable payload identity token.
    pub fn new(value: T) -> Self {
        Self {
            value: Rc::new(value),
        }
    }

    /// Borrows the typed payload.
    pub fn get(&self) -> &T {
        &self.value
    }

    fn identity(&self) -> usize {
        Rc::as_ptr(&self.value).cast::<()>().addr()
    }

    fn erased(&self) -> Rc<dyn Any> {
        self.value.clone()
    }
}

impl IdInterner {
    pub(crate) fn new() -> Self {
        Self {
            names: RefCell::new(HashMap::new()),
            anonymous: RefCell::new(None),
            users: RefCell::new(HashMap::new()),
            accesses_until_sweep: Cell::new(16),
        }
    }

    fn intern<'a>(&self, context: &Context, name: Cow<'a, str>) -> Id {
        assert!(
            !name.as_bytes().contains(&0),
            "identifier names cannot contain NUL"
        );
        let mut names = self.names.borrow_mut();
        if let Some(handle) = names.get(name.as_ref()).and_then(WeakHandle::upgrade) {
            return Id { handle };
        }

        let handle = Id::named_data(context, name);
        let weak = handle.handle.downgrade();
        let spelling = handle
            .name()
            .expect("named IdData must retain its spelling");
        if let Some(entry) = names.get_mut(spelling) {
            *entry = weak;
            return handle;
        }

        self.sweep_if_due(&mut names);
        names.insert(Box::<str>::from(spelling), weak);
        handle
    }

    fn intern_user<'a, T: Any>(
        &self,
        context: &Context,
        name: Option<Cow<'a, str>>,
        user: &IdUser<T>,
    ) -> Id {
        if let Some(name) = &name {
            assert!(
                !name.as_bytes().contains(&0),
                "identifier names cannot contain NUL"
            );
        }
        let key = UserKey {
            name: name.as_deref().map(|name| Box::<str>::from(name)),
            identity: user.identity(),
        };
        let mut users = self.users.borrow_mut();
        if let Some(handle) = users.get(&key).and_then(WeakHandle::upgrade) {
            return Id { handle };
        }

        users.retain(|_, handle| !handle.is_expired());
        let handle = Id::user_data(context, key.name.clone(), user.erased());
        users.insert(key, handle.handle.downgrade());
        handle
    }

    fn intern_anonymous(&self, context: &Context) -> Id {
        if let Some(handle) = self
            .anonymous
            .borrow()
            .as_ref()
            .and_then(WeakHandle::upgrade)
        {
            return Id { handle };
        }
        let handle = Id::anonymous_data(context);
        *self.anonymous.borrow_mut() = Some(handle.handle.downgrade());
        handle
    }

    fn sweep_if_due(&self, names: &mut HashMap<Box<str>, WeakHandle<IdData>>) {
        let remaining = self.accesses_until_sweep.get();
        if remaining > 1 {
            self.accesses_until_sweep.set(remaining - 1);
            return;
        }

        names.retain(|_, handle| !handle.is_expired());
        self.accesses_until_sweep.set(names.len().max(16));
    }
}

impl Id {
    /// Parses the first identifier token and ignores trailing input, as C does.
    pub fn parse_prefix(ctx: &Context, text: &str) -> Result<Id, ParseError> {
        private::syntax::parse_prefix(text, "identifier", |parser| {
            Self::parse_from_parser(ctx, parser)
        })
    }

    /// Returns the interned identifier for `name` in `ctx`.
    pub fn new<'a>(ctx: &Context, name: impl IntoName<'a>) -> Id {
        ctx.id_interner().intern(ctx, name.into_name())
    }

    /// Returns the anonymous identifier interned by `(ctx, NULL, NULL)`.
    pub fn anonymous(ctx: &Context) -> Id {
        ctx.id_interner().intern_anonymous(ctx)
    }

    /// Returns the identifier interned by `(ctx, name, user identity)`.
    pub fn with_user<'a, T: Any>(ctx: &Context, name: impl IntoName<'a>, user: &IdUser<T>) -> Id {
        ctx.id_interner()
            .intern_user(ctx, Some(name.into_name()), user)
    }

    /// Returns the anonymous identifier interned by `(ctx, user identity)`.
    pub fn anonymous_with_user<T: Any>(ctx: &Context, user: &IdUser<T>) -> Id {
        ctx.id_interner().intern_user(ctx, None, user)
    }

    /// Creates a fresh named typed payload identity and its identifier.
    pub fn with_fresh_user<'a, T: Any>(ctx: &Context, name: impl IntoName<'a>, payload: T) -> Id {
        Self::with_user(ctx, name, &IdUser::new(payload))
    }

    /// Creates a fresh anonymous typed payload identity and its identifier.
    pub fn anonymous_with_fresh_user<T: Any>(ctx: &Context, payload: T) -> Id {
        Self::anonymous_with_user(ctx, &IdUser::new(payload))
    }

    fn named_data<'a>(context: &Context, name: Cow<'a, str>) -> Self {
        Self {
            handle: CowHandle::new(IdData {
                context: context.clone(),
                name: Some(name.into_owned().into_boxed_str()),
                user: None,
            }),
        }
    }

    fn anonymous_data(context: &Context) -> Self {
        Self {
            handle: CowHandle::new(IdData {
                context: context.clone(),
                name: None,
                user: None,
            }),
        }
    }

    fn user_data(context: &Context, name: Option<Box<str>>, user: Rc<dyn Any>) -> Self {
        Self {
            handle: CowHandle::new(IdData {
                context: context.clone(),
                name,
                user: Some(user),
            }),
        }
    }

    /// Returns the Context that owns this identifier universe.
    #[inline]
    pub fn ctx(&self) -> &Context {
        &self.handle.get().context
    }

    /// Writes the C `isl_id_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns the exact 32-bit `isl_id_get_hash` value.
    pub fn hash32(&self) -> u32 {
        let mut hash = 2_166_136_261_u32;
        if let Some(name) = self.name() {
            for &byte in name.as_bytes() {
                hash = hash.wrapping_mul(16_777_619);
                hash ^= (byte as std::os::raw::c_char as i32) as u32;
            }
            return hash;
        }

        let user = self
            .handle
            .get()
            .user
            .as_deref()
            .map(|value| std::ptr::from_ref(value).cast::<()>().addr())
            .unwrap_or(0);
        for byte in user.to_ne_bytes() {
            hash = hash.wrapping_mul(16_777_619);
            hash ^= (byte as std::os::raw::c_char as i32) as u32;
        }
        hash
    }

    /// Returns the identifier spelling, or `None` for an anonymous identifier.
    #[inline]
    pub fn name(&self) -> Option<&str> {
        self.handle.get().name.as_deref()
    }

    /// Borrows the user payload when its concrete type is `T`.
    #[inline]
    pub fn user<T: Any>(&self) -> Option<&T> {
        self.handle.get().user.as_deref()?.downcast_ref()
    }

    pub(crate) fn structural_cmp(&self, other: &Id) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        match (self.name(), other.name()) {
            (None, Some(_)) => return Ordering::Greater,
            (Some(_), None) => return Ordering::Less,
            (Some(left), Some(right)) => {
                let ordering = left.cmp(right);
                if ordering != Ordering::Equal {
                    return ordering;
                }
            }
            (None, None) => {}
        }
        {
            let user = |id: &Id| {
                id.handle
                    .get()
                    .user
                    .as_deref()
                    .map(|value| std::ptr::from_ref(value).cast::<()>())
                    .unwrap_or(std::ptr::null())
            };
            let ordering = user(self).cmp(&user(other));
            if ordering == Ordering::Equal {
                Ordering::Greater
            } else {
                ordering
            }
        }
    }

    pub(crate) fn parse_from_parser(
        ctx: &Context,
        parser: &mut crate::private::syntax::parser::Parser<'_>,
    ) -> Result<Id, ParseError> {
        let (name, _) = parser.expect_name()?;
        Ok(Self::new(ctx, name))
    }
}

impl Parse for Id {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        private::syntax::parse_complete(text, "identifier", |parser| {
            Self::parse_from_parser(ctx, parser)
        })
    }
}

impl Clone for Id {
    /// Increments one non-atomic reference count without cloning the payload.
    #[inline]
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl PartialEq for Id {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.handle.ptr_eq(&other.handle)
    }
}

impl Eq for Id {}

impl Hash for Id {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u32(self.hash32());
    }
}

impl DefaultFormat for Id {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        if let Some(name) = self.name() {
            sink.write_display(name)?;
        }
        if let Some(user) = self.handle.get().user.as_deref() {
            let identity = std::ptr::from_ref(user).cast::<()>();
            sink.write_display(&format_args!("@{identity:p}"))?;
        }
        Ok(())
    }
}

impl fmt::Display for Id {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl fmt::Debug for Id {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Id(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

impl<'a> IdArg<'a> {
    pub(crate) fn resolve(self, context: &Context) -> Id {
        match self {
            Self::Id(id) => {
                assert!(
                    context.same_context(id.ctx()),
                    "identifier belongs to a different Context"
                );
                id
            }
            Self::Name(name) => Id::new(context, name),
        }
    }
}

impl private::Sealed for Id {}
impl private::Sealed for &Id {}
impl private::Sealed for &str {}
impl private::Sealed for &String {}
impl private::Sealed for String {}
impl private::Sealed for Cow<'_, str> {}

impl<'a> IntoIdArg<'a> for Id {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Id(self)
    }
}

impl<'a> IntoIdArg<'a> for &'a Id {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Id(self.clone())
    }
}

impl<'a> IntoIdArg<'a> for &'a str {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Name(Cow::Borrowed(self))
    }
}

impl<'a> IntoIdArg<'a> for &'a String {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Name(Cow::Borrowed(self.as_str()))
    }
}

impl<'a> IntoIdArg<'a> for String {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Name(Cow::Owned(self))
    }
}

impl<'a> IntoIdArg<'a> for Cow<'a, str> {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Name(self)
    }
}

impl<'a> IntoName<'a> for &'a str {
    fn into_name(self) -> Cow<'a, str> {
        Cow::Borrowed(self)
    }
}

impl<'a> IntoName<'a> for &'a String {
    fn into_name(self) -> Cow<'a, str> {
        Cow::Borrowed(self.as_str())
    }
}

impl<'a> IntoName<'a> for String {
    fn into_name(self) -> Cow<'a, str> {
        Cow::Owned(self)
    }
}

impl<'a> IntoName<'a> for Cow<'a, str> {
    fn into_name(self) -> Cow<'a, str> {
        self
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::Hasher as _;
    use std::hint::black_box;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::rc::Rc;

    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    use super::*;

    assert_not_impl_any!(Id: Send, Sync);

    fn resolved<'a>(context: &Context, value: impl IntoIdArg<'a>) -> Id {
        value.into_id_arg().resolve(context)
    }

    fn hash(id: &Id) -> u64 {
        let mut hasher = DefaultHasher::new();
        id.hash(&mut hasher);
        hasher.finish()
    }

    #[test]
    fn null_payload_names_are_weakly_interned_per_context() {
        let first_context = Context::new();
        let second_context = Context::new();
        let first = Id::new(&first_context, "S");
        let again = Id::new(&first_context, String::from("S"));
        let other_context = Id::new(&second_context, "S");
        let other_name = Id::new(&first_context, "T");

        assert_eq!(first, again);
        assert_eq!(hash(&first), hash(&again));
        assert_ne!(first, other_context);
        assert_ne!(first, other_name);
        assert_eq!(first.name(), Some("S"));
        assert!(first.user::<u32>().is_none());
        assert!(first_context.same_context(first.ctx()));
    }

    #[test]
    fn clone_and_intern_hits_allocate_nothing() {
        let context = Context::new();
        let id = Id::new(&context, "name");
        let clone_allocations = measure(|| {
            black_box(id.clone());
        });
        assert_eq!(clone_allocations.count_total, 0);

        let hit_allocations = measure(|| {
            let hit = black_box(Id::new(&context, "name"));
            assert_eq!(hit, id);
        });
        assert_eq!(hit_allocations.count_total, 0);
    }

    #[test]
    fn user_payload_ids_intern_by_reusable_identity_and_downcast_by_type() {
        let context = Context::new();
        let first_user = IdUser::new(17_u32);
        let second_user = IdUser::new(17_u32);
        let anonymous_user = IdUser::new(String::from("payload"));
        let first = Id::with_user(&context, "S", &first_user);
        let again = Id::with_user(&context, "S", &first_user);
        let second = Id::with_user(&context, "S", &second_user);
        let anonymous = Id::anonymous_with_user(&context, &anonymous_user);

        assert_eq!(first, again);
        assert_ne!(first, second);
        assert_eq!(first.hash32(), second.hash32());
        assert_eq!(first.name(), Some("S"));
        assert_eq!(first.user::<u32>(), Some(&17));
        assert!(first.user::<u64>().is_none());
        assert_eq!(anonymous.name(), None);
        assert_eq!(
            anonymous.user::<String>().map(String::as_str),
            Some("payload")
        );
    }

    #[test]
    fn payload_drops_exactly_once_after_the_last_clone() {
        struct DropProbe(Rc<Cell<usize>>);

        impl Drop for DropProbe {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }

        let context = Context::new();
        let drops = Rc::new(Cell::new(0));
        let user = IdUser::new(DropProbe(Rc::clone(&drops)));
        let id = Id::anonymous_with_user(&context, &user);
        let clone = id.clone();
        drop(id);
        assert_eq!(drops.get(), 0);
        drop(clone);
        assert_eq!(drops.get(), 0);
        drop(user);
        assert_eq!(drops.get(), 1);
    }

    #[test]
    fn id_retains_its_context_until_the_last_owner_drops() {
        let context = Context::new();
        let weak_context = Rc::downgrade(&context.inner);
        let id = Id::anonymous_with_fresh_user(&context, ());
        drop(context);
        assert!(weak_context.upgrade().is_some());
        drop(id);
        assert!(weak_context.upgrade().is_none());
    }

    #[test]
    fn every_documented_argument_conversion_resolves_once() {
        let context = Context::new();
        let owned = String::from("S");
        let borrowed_cow = Cow::Borrowed("S");
        let owned_cow = Cow::Owned(String::from("S"));
        let expected = Id::new(&context, "S");

        assert_eq!(resolved(&context, "S"), expected);
        assert_eq!(resolved(&context, &owned), expected);
        assert_eq!(resolved(&context, owned.clone()), expected);
        assert_eq!(resolved(&context, borrowed_cow), expected);
        assert_eq!(resolved(&context, owned_cow), expected);
        assert_eq!(resolved(&context, &expected), expected);
        assert_eq!(resolved(&context, expected.clone()), expected);
    }

    #[test]
    fn resolving_an_id_from_another_context_panics() {
        let first = Context::new();
        let second = Context::new();
        let id = Id::new(&first, "S");
        let panic = catch_unwind(AssertUnwindSafe(|| resolved(&second, id)));
        let payload = panic.unwrap_err();
        assert_eq!(
            payload.downcast_ref::<&str>().copied(),
            Some("identifier belongs to a different Context")
        );
    }

    #[test]
    fn formatting_includes_the_exact_payload_identity_suffix() {
        let context = Context::new();
        let named_user = IdUser::new(9_u8);
        let anonymous_user = IdUser::new(9_u8);
        let named = Id::with_user(&context, "statement", &named_user);
        let anonymous = Id::anonymous_with_user(&context, &anonymous_user);
        let named_text = format!("statement@{:p}", Rc::as_ptr(&named_user.value));
        let anonymous_text = format!("@{:p}", Rc::as_ptr(&anonymous_user.value));
        assert_eq!(named.to_string(), named_text);
        assert_eq!(format!("{named:?}"), format!("Id({named_text})"));
        assert_eq!(anonymous.to_string(), anonymous_text);
        assert_eq!(format!("{anonymous:?}"), format!("Id({anonymous_text})"));
    }

    #[test]
    fn context_bound_parse_interns_names_and_rejects_trailing_input() {
        let context = Context::new();
        let parsed: Id = context.parse("  statement # comment\n").unwrap();
        assert_eq!(parsed, Id::new(&context, "statement"));

        let quoted: Id = context.parse("\"name with spaces\"").unwrap();
        assert_eq!(quoted.name(), Some("name with spaces"));

        let error = context.parse::<Id>("first second").unwrap_err();
        assert_eq!(error.kind(), &crate::ParseErrorKind::TrailingInput);
        assert_eq!(error.span().byte_range(), 6..12);
        assert_eq!(error.contexts(), ["identifier"]);
    }

    #[test]
    fn dead_interner_entries_are_swept_opportunistically() {
        let context = Context::new();
        let ids: Vec<_> = (0..32)
            .map(|index| Id::new(&context, format!("dead-{index}")))
            .collect();
        assert_eq!(context.id_interner().names.borrow().len(), 32);
        drop(ids);
        assert!(
            context
                .id_interner()
                .names
                .borrow()
                .values()
                .all(WeakHandle::is_expired)
        );

        for index in 0..32 {
            drop(Id::new(&context, format!("fresh-{index}")));
        }
        assert!(context.id_interner().names.borrow().len() < 32);
    }
}
