use crate::{Space, SpaceTuple};
use std::fmt;
use std::marker::PhantomData;

mod sealed {
    pub trait Sealed {}
}

pub trait TupleSpec: sealed::Sealed + 'static {
    type Weakened: TupleSpec;
    fn matches(space: &Space, tuple: SpaceTuple) -> bool;
    fn expectation() -> Option<TupleExpectation>;
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Dyn;
impl sealed::Sealed for Dyn {}
impl TupleSpec for Dyn {
    type Weakened = Dyn;

    fn matches(_space: &Space, _tuple: SpaceTuple) -> bool {
        true
    }

    fn expectation() -> Option<TupleExpectation> {
        None
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Anonymous;
impl sealed::Sealed for Anonymous {}
impl TupleSpec for Anonymous {
    type Weakened = Anonymous;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_is_anonymous(tuple)
    }

    fn expectation() -> Option<TupleExpectation> {
        Some(TupleExpectation::Anonymous)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Role<R: 'static>(PhantomData<R>);
impl<R: 'static> sealed::Sealed for Role<R> {}
impl<R: 'static> TupleSpec for Role<R> {
    type Weakened = Role<R>;

    fn matches(_space: &Space, _tuple: SpaceTuple) -> bool {
        true
    }

    fn expectation() -> Option<TupleExpectation> {
        None
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Fixed<R: 'static, const N: usize>(PhantomData<R>);
impl<R: 'static, const N: usize> sealed::Sealed for Fixed<R, N> {}
impl<R: 'static, const N: usize> TupleSpec for Fixed<R, N> {
    type Weakened = Role<R>;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_dim(tuple) == N
    }

    fn expectation() -> Option<TupleExpectation> {
        Some(TupleExpectation::FixedArity(N))
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Exact<S: TupleSchema>(PhantomData<S>);
impl<S: TupleSchema> sealed::Sealed for Exact<S> {}
impl<S: TupleSchema> TupleSpec for Exact<S> {
    type Weakened = Role<S::Role>;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        S::matches(space, tuple)
    }

    fn expectation() -> Option<TupleExpectation> {
        Some(TupleExpectation::ExactSchema(std::any::type_name::<S>()))
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Pair<A: TupleSpec, B: TupleSpec>(PhantomData<(A, B)>);
impl<A: TupleSpec, B: TupleSpec> sealed::Sealed for Pair<A, B> {}
impl<A: TupleSpec, B: TupleSpec> TupleSpec for Pair<A, B> {
    type Weakened = Pair<A::Weakened, B::Weakened>;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_pair(tuple).is_some_and(|(left, right)| {
            A::matches(&left, SpaceTuple::Set) && B::matches(&right, SpaceTuple::Set)
        })
    }

    fn expectation() -> Option<TupleExpectation> {
        Some(TupleExpectation::NestedPair)
    }
}

pub trait TupleSchema: 'static {
    type Role: 'static;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool;
}

pub trait FixedTupleSpec: TupleSpec {
    const ARITY: usize;
}

impl<R: 'static, const N: usize> FixedTupleSpec for Fixed<R, N> {
    const ARITY: usize = N;
}

pub trait ExactTupleSpec: TupleSpec {
    fn matches(space: &Space, tuple: SpaceTuple) -> bool;
}

impl<S: TupleSchema> ExactTupleSpec for Exact<S> {
    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        S::matches(space, tuple)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TupleExpectation {
    Anonymous,
    FixedArity(usize),
    ExactSchema(&'static str),
    NestedPair,
}
#[derive(Clone)]
pub struct TupleCheckError<T> {
    pub value: T,
    pub expected: TupleExpectation,
    pub actual_name: Option<String>,
    pub actual_arity: usize,
}

impl<T> fmt::Debug for TupleCheckError<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("TupleCheckError")
            .field("expected", &self.expected)
            .field("actual_name", &self.actual_name)
            .field("actual_arity", &self.actual_arity)
            .finish_non_exhaustive()
    }
}

impl<T> fmt::Display for TupleCheckError<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "tuple did not match {:?}: name={:?}, arity={}",
            self.expected, self.actual_name, self.actual_arity
        )
    }
}

impl<T: fmt::Debug> std::error::Error for TupleCheckError<T> {}
