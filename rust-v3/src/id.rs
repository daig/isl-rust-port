use crate::Context;
use core::any::Any;
use core::fmt;
use core::hash::{Hash, Hasher};
use std::borrow::Cow;
use std::rc::Rc;

pub(crate) struct IdInner {
    ctx: Context,
    name: Option<Rc<str>>,
    payload: Option<Box<dyn Any>>,
}

/// An interned or payload-bearing identifier with allocation identity.
#[derive(Clone)]
pub struct Id(pub(crate) Rc<IdInner>);

impl Id {
    #[must_use]
    pub fn new<'a>(ctx: &Context, name: impl IntoName<'a>) -> Self {
        let name: Rc<str> = Rc::from(name.into_name().as_ref());
        let mut ids = ctx.0.ids.borrow_mut();
        if let Some(existing) = ids.get(name.as_ref()).and_then(std::rc::Weak::upgrade) {
            return Self(existing);
        }

        ids.retain(|_, weak| weak.strong_count() != 0);
        let inner = crate::cow::new(IdInner {
            ctx: ctx.clone(),
            name: Some(Rc::clone(&name)),
            payload: None,
        });
        ids.insert(name, Rc::downgrade(&inner));
        Self(inner)
    }

    #[must_use]
    pub fn anonymous(ctx: &Context) -> Self {
        Self(crate::cow::new(IdInner {
            ctx: ctx.clone(),
            name: None,
            payload: None,
        }))
    }

    #[must_use]
    pub fn with_user<'a, T: Any>(ctx: &Context, name: impl IntoName<'a>, payload: T) -> Self {
        Self(crate::cow::new(IdInner {
            ctx: ctx.clone(),
            name: Some(Rc::from(name.into_name().as_ref())),
            payload: Some(Box::new(payload)),
        }))
    }

    #[must_use]
    pub fn anonymous_with_user<T: Any>(ctx: &Context, payload: T) -> Self {
        Self(crate::cow::new(IdInner {
            ctx: ctx.clone(),
            name: None,
            payload: Some(Box::new(payload)),
        }))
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
    pub fn user<T: Any>(&self) -> Option<&T> {
        self.0.payload.as_deref()?.downcast_ref()
    }

    #[must_use]
    pub(crate) fn same_context(&self, ctx: &Context) -> bool {
        self.0.ctx.same(ctx)
    }
}

impl PartialEq for Id {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Id {}

impl Hash for Id {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Rc::as_ptr(&self.0).cast::<()>().hash(state);
    }
}

impl fmt::Debug for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Id")
            .field("name", &self.name())
            .field("has_user", &self.0.payload.is_some())
            .finish_non_exhaustive()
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

    impl Sealed for super::Id {}
    impl Sealed for &super::Id {}
    impl Sealed for &str {}
    impl Sealed for String {}
    impl Sealed for &String {}
    impl Sealed for std::borrow::Cow<'_, str> {}
}

/// Converts an ID or name into a value resolved by the receiving context.
pub trait IntoIdArg<'a>: private::Sealed {
    fn into_id_arg(self) -> IdArg<'a>;
}

impl<'a> IntoIdArg<'a> for Id {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Id(self)
    }
}

impl<'a> IntoIdArg<'a> for &Id {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Id(self.clone())
    }
}

impl<'a> IntoIdArg<'a> for &'a str {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Name(Cow::Borrowed(self))
    }
}

impl<'a> IntoIdArg<'a> for String {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Name(Cow::Owned(self))
    }
}

impl<'a> IntoIdArg<'a> for &'a String {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Name(Cow::Borrowed(self.as_str()))
    }
}

impl<'a> IntoIdArg<'a> for Cow<'a, str> {
    fn into_id_arg(self) -> IdArg<'a> {
        IdArg::Name(self)
    }
}

/// Converts string-like values while preserving an available borrow.
pub trait IntoName<'a>: private::Sealed {
    fn into_name(self) -> Cow<'a, str>;
}

impl<'a> IntoName<'a> for &'a str {
    fn into_name(self) -> Cow<'a, str> {
        Cow::Borrowed(self)
    }
}

impl<'a> IntoName<'a> for String {
    fn into_name(self) -> Cow<'a, str> {
        Cow::Owned(self)
    }
}

impl<'a> IntoName<'a> for &'a String {
    fn into_name(self) -> Cow<'a, str> {
        Cow::Borrowed(self.as_str())
    }
}

impl<'a> IntoName<'a> for Cow<'a, str> {
    fn into_name(self) -> Cow<'a, str> {
        self
    }
}

impl IdArg<'_> {
    #[must_use]
    #[track_caller]
    pub(crate) fn resolve(self, ctx: &Context) -> Id {
        match self {
            Self::Id(id) => {
                assert!(
                    id.same_context(ctx),
                    "identifier belongs to a different context"
                );
                id
            }
            Self::Name(name) => Id::new(ctx, name),
        }
    }
}
