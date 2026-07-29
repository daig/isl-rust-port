use crate::ctx::{Context, Parse, ParseError};
use std::any::Any;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

#[derive(Clone)]
#[must_use]
pub struct Id {
    pub(crate) inner: Rc<IdInner>,
}

pub(crate) struct IdInner {
    pub(crate) ctx: Context,
    pub(crate) name: String,
    user: Option<Rc<dyn Any>>,
}

impl Id {
    #[must_use]
    pub fn new(ctx: &Context, name: impl Into<String>) -> Self {
        let name = name.into();
        if let Some(existing) = ctx
            .inner
            .ids
            .borrow()
            .get(&name)
            .and_then(std::rc::Weak::upgrade)
        {
            return Self { inner: existing };
        }
        let inner = Rc::new(IdInner {
            ctx: ctx.clone(),
            name: name.clone(),
            user: None,
        });
        ctx.inner
            .ids
            .borrow_mut()
            .insert(name, Rc::downgrade(&inner));
        Self { inner }
    }

    #[must_use]
    pub fn with_user<T: Any>(ctx: &Context, name: impl Into<String>, user: T) -> Self {
        Self {
            inner: Rc::new(IdInner {
                ctx: ctx.clone(),
                name: name.into(),
                user: Some(Rc::new(user)),
            }),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.inner.ctx
    }

    #[must_use]
    pub fn name(&self) -> &str {
        &self.inner.name
    }

    #[must_use]
    pub fn user<T: Any>(&self) -> Option<&T> {
        self.inner.user.as_deref()?.downcast_ref()
    }

    #[must_use]
    pub fn has_user(&self) -> bool {
        self.inner.user.is_some()
    }
}

impl Parse for Id {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let source = source.trim();
        if source.is_empty() {
            return Err(ParseError::new(0, "identifier cannot be empty"));
        }
        if !source
            .chars()
            .all(|character| character == '_' || character.is_alphanumeric())
        {
            return Err(ParseError::new(0, "invalid identifier"));
        }
        Ok(Self::new(ctx, source))
    }
}

impl PartialEq for Id {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.inner, &other.inner)
    }
}

impl Eq for Id {}

impl Hash for Id {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::ptr::hash(Rc::as_ptr(&self.inner), state);
    }
}

impl fmt::Display for Id {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.name())
    }
}

impl fmt::Debug for Id {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Id")
            .field("name", &self.name())
            .field("has_user", &self.has_user())
            .finish()
    }
}

pub enum IdArg<'a> {
    Id(&'a Id),
    Name(&'a str),
    Anonymous,
}

pub trait IntoIdArg {
    fn into_id(self, ctx: &Context) -> Option<Id>;
}

impl IntoIdArg for Id {
    fn into_id(self, ctx: &Context) -> Option<Id> {
        ctx.assert_same(self.ctx());
        Some(self)
    }
}

impl IntoIdArg for &Id {
    fn into_id(self, ctx: &Context) -> Option<Id> {
        ctx.assert_same(self.ctx());
        Some(self.clone())
    }
}

impl IntoIdArg for &str {
    fn into_id(self, ctx: &Context) -> Option<Id> {
        Some(Id::new(ctx, self))
    }
}

impl IntoIdArg for String {
    fn into_id(self, ctx: &Context) -> Option<Id> {
        Some(Id::new(ctx, self))
    }
}

impl IntoIdArg for Option<Id> {
    fn into_id(self, ctx: &Context) -> Option<Id> {
        if let Some(id) = &self {
            ctx.assert_same(id.ctx());
        }
        self
    }
}

impl IntoIdArg for () {
    fn into_id(self, _ctx: &Context) -> Option<Id> {
        None
    }
}
