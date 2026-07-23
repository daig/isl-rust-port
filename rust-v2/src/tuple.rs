//! Compile-time tuple descriptors and checked-refinement failures.

use std::fmt;
use std::marker::PhantomData;

use crate::private;
use crate::space::{Space, SpaceTuple};

/// A tuple whose role, identity, arity, and nested shape are all dynamic.
#[derive(Clone, Copy, Debug, Default)]
pub struct Dyn;

/// A tuple with application-defined semantic role `R`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Role<R: 'static>(PhantomData<fn(R) -> R>);

/// A tuple with semantic role `R` and statically known arity `N`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Fixed<R: 'static, const N: usize>(PhantomData<fn(R) -> R>);

/// A tuple matching the nominal schema `S`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Exact<S: TupleSchema>(PhantomData<fn(S) -> S>);

/// A wrapped tuple composed of `A` and `B`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Pair<A: TupleSpec, B: TupleSpec>(PhantomData<fn(A, B) -> (A, B)>);

/// A tuple known to have no tuple identifier or nested structure.
#[derive(Clone, Copy, Debug, Default)]
pub struct Anonymous;

/// The sealed vocabulary of compile-time tuple facts.
pub trait TupleSpec: private::TupleSpecSealed + 'static {
    /// The fact retained after arbitrary runtime dimension surgery.
    type Weakened: TupleSpec;
}

/// A user-defined nominal tuple schema checked against runtime space metadata.
pub trait TupleSchema: 'static {
    /// The broader semantic role retained when exact identity is widened.
    type Role: 'static;

    /// Returns whether `tuple` of `space` satisfies this exact schema.
    fn matches(space: &Space, tuple: SpaceTuple) -> bool;
}

/// A focused failure to refine a dynamic tuple witness.
pub struct TupleMismatch {
    expected: String,
    actual: String,
}

impl TupleMismatch {
    pub(crate) fn new(expected: impl Into<String>, actual: impl Into<String>) -> Self {
        Self {
            expected: expected.into(),
            actual: actual.into(),
        }
    }
}

impl fmt::Display for TupleMismatch {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "tuple mismatch: expected {}, found {}",
            self.expected, self.actual
        )
    }
}

impl fmt::Debug for TupleMismatch {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("TupleMismatch")
            .field("expected", &self.expected)
            .field("actual", &self.actual)
            .finish()
    }
}

impl std::error::Error for TupleMismatch {}

impl private::TupleSpecSealed for Dyn {
    fn matches(_space: &Space, _tuple: SpaceTuple) -> bool {
        true
    }

    fn description() -> String {
        String::from("a dynamic tuple")
    }
}

impl TupleSpec for Dyn {
    type Weakened = Dyn;
}

impl<R: 'static> private::TupleSpecSealed for Role<R> {
    fn matches(_space: &Space, _tuple: SpaceTuple) -> bool {
        true
    }

    fn description() -> String {
        format!("role {}", std::any::type_name::<R>())
    }
}

impl<R: 'static> TupleSpec for Role<R> {
    type Weakened = Role<R>;
}

impl<R: 'static, const N: usize> private::TupleSpecSealed for Fixed<R, N> {
    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_dim(tuple) == N
    }

    fn description() -> String {
        format!("role {} with arity {N}", std::any::type_name::<R>())
    }
}

impl<R: 'static, const N: usize> TupleSpec for Fixed<R, N> {
    type Weakened = Role<R>;
}

impl<S: TupleSchema> private::TupleSpecSealed for Exact<S> {
    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        S::matches(space, tuple)
    }

    fn description() -> String {
        format!("exact schema {}", std::any::type_name::<S>())
    }
}

impl<S: TupleSchema> TupleSpec for Exact<S> {
    type Weakened = Role<S::Role>;
}

impl<A: TupleSpec, B: TupleSpec> private::TupleSpecSealed for Pair<A, B> {
    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_pair_matches::<A, B>(tuple)
    }

    fn description() -> String {
        format!("pair ({}, {})", A::description(), B::description())
    }
}

impl<A: TupleSpec, B: TupleSpec> TupleSpec for Pair<A, B> {
    type Weakened = Dyn;
}

impl private::TupleSpecSealed for Anonymous {
    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        !space.has_tuple_id(tuple) && !space.tuple_is_nested(tuple)
    }

    fn description() -> String {
        String::from("an anonymous tuple")
    }
}

impl TupleSpec for Anonymous {
    type Weakened = Dyn;
}
