use crate::{Space, SpaceTuple};
use core::any::type_name;
use core::error::Error;
use core::fmt;
use core::marker::PhantomData;

/// No static claim about a tuple.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct Dyn;

/// An application-defined semantic role with dynamic identity and arity.
#[derive(Clone, Copy, Default, Eq, Hash, PartialEq)]
pub struct Role<R>(PhantomData<fn() -> R>);

/// A semantic role and statically known arity.
#[derive(Clone, Copy, Default, Eq, Hash, PartialEq)]
pub struct Fixed<R, const N: usize>(PhantomData<fn() -> R>);

/// An exact user-declared tuple schema.
#[derive(Clone, Copy, Default, Eq, Hash, PartialEq)]
pub struct Exact<S>(PhantomData<fn() -> S>);

/// A wrapped tuple composed of two tuple specifications.
#[derive(Clone, Copy, Default, Eq, Hash, PartialEq)]
pub struct Pair<A, B>(PhantomData<fn() -> (A, B)>);

/// A tuple position statically known to have no tuple identity.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct Anonymous;
/// Diagnostic returned when a checked tuple refinement does not match runtime metadata.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TupleMismatch {
    expected: &'static str,
    actual: String,
}

impl TupleMismatch {
    pub(crate) fn for_spec<S: TupleSpec>(space: &Space<'_>, tuple: SpaceTuple) -> Self {
        let arity = space.tuple_dim(tuple);
        let identity = if space.tuple_id(tuple).is_some() {
            "named"
        } else {
            "anonymous"
        };
        let nesting = if space.nested(tuple).is_some() {
            "nested"
        } else {
            "flat"
        };
        Self {
            expected: type_name::<S>(),
            actual: format!("{tuple:?} tuple with arity {arity:?}, {identity}, {nesting}"),
        }
    }
}

impl fmt::Display for TupleMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "tuple mismatch: expected {}, found {}",
            self.expected, self.actual
        )
    }
}

impl Error for TupleMismatch {}

impl<R> fmt::Debug for Role<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Role")
    }
}

impl<R, const N: usize> fmt::Debug for Fixed<R, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Fixed").field(&N).finish()
    }
}

impl<S> fmt::Debug for Exact<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Exact")
    }
}

impl<A, B> fmt::Debug for Pair<A, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Pair")
    }
}

/// Defines a nominal exact tuple schema checked against a runtime space.
pub trait TupleSchema: 'static {
    type Role: 'static;

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool;
}

mod private {
    pub trait Sealed {}

    impl Sealed for super::Dyn {}
    impl<R: 'static> Sealed for super::Role<R> {}
    impl<R: 'static, const N: usize> Sealed for super::Fixed<R, N> {}
    impl<S: super::TupleSchema> Sealed for super::Exact<S> {}
    impl<A: super::TupleSpec, B: super::TupleSpec> Sealed for super::Pair<A, B> {}
    impl Sealed for super::Anonymous {}
}

/// A sealed static claim about one runtime tuple position.
pub trait TupleSpec: private::Sealed + 'static {
    type Weakened: TupleSpec;

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool;
}

impl TupleSpec for Dyn {
    type Weakened = Self;

    fn matches(_space: &Space<'_>, _tuple: SpaceTuple) -> bool {
        true
    }
}

impl<R: 'static> TupleSpec for Role<R> {
    type Weakened = Self;

    fn matches(_space: &Space<'_>, _tuple: SpaceTuple) -> bool {
        true
    }
}

impl<R: 'static, const N: usize> TupleSpec for Fixed<R, N> {
    type Weakened = Role<R>;

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool {
        space.tuple_dim(tuple) == Some(N)
    }
}

impl<S: TupleSchema> TupleSpec for Exact<S> {
    type Weakened = Role<S::Role>;

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool {
        S::matches(space, tuple)
    }
}

impl<A: TupleSpec, B: TupleSpec> TupleSpec for Pair<A, B> {
    type Weakened = Pair<A::Weakened, B::Weakened>;

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool {
        let Some(nested) = space.nested(tuple) else {
            return false;
        };
        nested.is_map() && A::matches(nested, SpaceTuple::In) && B::matches(nested, SpaceTuple::Out)
    }
}

impl TupleSpec for Anonymous {
    type Weakened = Self;

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool {
        space.tuple_id(tuple).is_none()
    }
}
