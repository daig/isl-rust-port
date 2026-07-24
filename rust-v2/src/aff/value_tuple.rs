//! Concrete tuples of exact values and identity-bearing identifiers.

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Bound, RangeBounds};

use crate::private;
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::space::{parse_multi_space, write_multi_space};
use crate::{
    Context, Dyn, Id, IntoIdArg, IntoName, IntoVal, MapSpace, Pair, Parse, ParseError, SetSpace,
    Space, SpaceDim, SpaceTuple, TupleSpec, Val,
};

/// An exact value for every coordinate of result tuple `S`.
#[must_use]
pub struct MultiVal<S: TupleSpec = Dyn> {
    handle: CowHandle<MultiValData>,
    invariant: PhantomData<fn(S) -> S>,
}

struct MultiValData {
    space: Space,
    values: Vec<Val>,
}

/// An identity-bearing identifier for every coordinate of result tuple `S`.
#[must_use]
pub struct MultiId<S: TupleSpec = Dyn> {
    handle: CowHandle<MultiIdData>,
    invariant: PhantomData<fn(S) -> S>,
}

struct MultiIdData {
    space: Space,
    ids: Vec<Id>,
}

impl CloneForWrite for MultiValData {
    fn clone_for_write(&self) -> Self {
        Self {
            space: self.space.clone(),
            values: self.values.clone(),
        }
    }
}

impl CloneForWrite for MultiIdData {
    fn clone_for_write(&self) -> Self {
        Self {
            space: self.space.clone(),
            ids: self.ids.clone(),
        }
    }
}

impl<S: TupleSpec> MultiVal<S> {
    fn new(space: Space, values: Vec<Val>) -> Self {
        validate_values::<S>(&space, &values);
        Self {
            handle: CowHandle::new(MultiValData { space, values }),
            invariant: PhantomData,
        }
    }

    pub(crate) fn from_map_values<D: TupleSpec>(space: MapSpace<D, S>, values: Vec<Val>) -> Self {
        Self::new(space.into_space(), values)
    }

    fn from_handle<T: TupleSpec>(handle: CowHandle<MultiValData>) -> MultiVal<T> {
        validate_values::<T>(&handle.get().space, &handle.get().values);
        MultiVal {
            handle,
            invariant: PhantomData,
        }
    }

    fn data(&self) -> &MultiValData {
        self.handle.get()
    }

    pub(crate) fn values(&self) -> &[Val] {
        &self.data().values
    }

    pub(crate) fn checked_set_space(&self) -> SetSpace<S> {
        let space = if self.data().space.is_set() {
            self.data().space.clone()
        } else {
            self.data().space.clone().range()
        };
        SetSpace::from_valid_space(space)
    }

    fn aligned<X: TupleSpec>(mut self, mut other: MultiVal<X>) -> (Self, MultiVal<X>) {
        assert!(
            self.ctx().same_context(other.ctx()),
            "value tuples belong to different Contexts"
        );
        if self.data().space.has_equal_params(&other.data().space) {
            return (self, other);
        }
        let left_space = self.data().space.clone().align_params(&other.data().space);
        let right_space = other.data().space.clone().align_params(&left_space);
        self.handle.make_mut().space = left_space;
        other.handle.make_mut().space = right_space;
        (self, other)
    }

    fn binary(self, other: MultiVal<S>, mut operation: impl FnMut(Val, Val) -> Val) -> MultiVal<S> {
        let (mut left, right) = self.aligned(other);
        assert!(
            left.data().space == right.data().space,
            "value tuples have incompatible spaces"
        );
        let rhs = right.data().values.clone();
        let context = left.ctx().clone();
        let checkpoint = context.operation();
        for (left, right) in left
            .handle
            .make_mut()
            .values
            .iter_mut()
            .zip(rhs.into_iter())
        {
            checkpoint.checkpoint();
            *left = operation(left.clone(), right);
        }
        left
    }

    fn scalar(
        mut self,
        value: impl IntoVal,
        mut operation: impl FnMut(Val, Val) -> Val,
    ) -> MultiVal<S> {
        let value = value.into_val(self.ctx());
        let context = self.ctx().clone();
        let checkpoint = context.operation();
        for element in &mut self.handle.make_mut().values {
            checkpoint.checkpoint();
            *element = operation(element.clone(), value.clone());
        }
        self
    }

    fn range_splice_aligned<X: TupleSpec>(
        mut self,
        pos: usize,
        other: MultiVal<X>,
    ) -> MultiVal<S::Weakened> {
        assert!(pos <= self.len(), "result splice position is out of bounds");
        assert_equal_domains(&self.data().space, &other.data().space);
        let other_ids: Vec<_> = (0..other.len())
            .map(|index| {
                other
                    .data()
                    .space
                    .dim_id(other.data().space.output_dim(), index)
            })
            .collect();
        let output_dim = self.data().space.output_dim();
        let mut space = self
            .data()
            .space
            .clone()
            .insert_dims(output_dim, pos, other.len());
        for (offset, id) in other_ids.into_iter().enumerate() {
            if let Some(id) = id {
                space = space.set_dim_id(output_dim, pos + offset, id);
            }
        }
        let inserted = other.data().values.clone();
        let data = self.handle.make_mut();
        data.space = space;
        data.values.splice(pos..pos, inserted);
        Self::from_handle(self.handle)
    }

    /// Constructs a result tuple from a checked set space and values in coordinate order.
    pub fn from_iter(space: SetSpace<S>, values: impl IntoIterator<Item = Val>) -> MultiVal<S> {
        let values: Vec<_> = values.into_iter().collect();
        Self::new(space.into_space(), values)
    }

    /// Constructs the all-zero tuple over `space`.
    pub fn zero(space: SetSpace<S>) -> MultiVal<S> {
        let len = space.as_space().tuple_dim(SpaceTuple::Set);
        let context = space.as_space().ctx().clone();
        let operation = context.operation();
        let mut values = Vec::with_capacity(len);
        for _ in 0..len {
            operation.checkpoint();
            values.push(Val::zero(&context));
        }
        Self::new(space.into_space(), values)
    }

    /// Reorders parameters to `model`, then appends parameters absent from it.
    pub fn align_params(mut self, model: Space) -> MultiVal<S> {
        let space = self.data().space.clone().align_params(&model);
        self.handle.make_mut().space = space;
        self
    }

    /// Returns the component at `pos`.
    pub fn at(&self, pos: usize) -> Val {
        self.data()
            .values
            .get(pos)
            .unwrap_or_else(|| panic!("value position {pos} is out of bounds"))
            .clone()
    }

    /// Returns the Context that owns the complete tuple.
    pub fn ctx(&self) -> &Context {
        self.data().space.ctx()
    }

    /// Writes the C `isl_multi_val_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns the parameter domain for a set-shaped tuple or the map domain otherwise.
    pub fn domain_space(&self) -> Space {
        if self.data().space.is_set() {
            self.data().space.clone().params()
        } else {
            self.data().space.clone().domain()
        }
    }

    /// Iterates over owned O(1)-clone values in result-coordinate order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Val> + '_ {
        self.data().values.iter().cloned()
    }

    /// Returns the complete dynamic space.
    pub fn space(&self) -> Space {
        self.data().space.clone()
    }

    /// Returns the identifier of the result tuple, when present.
    pub fn range_tuple_id(&self) -> Option<Id> {
        self.data().space.tuple_id(self.data().space.output_tuple())
    }

    /// Returns the identifier of `tuple`, when present.
    pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<Id> {
        self.data().space.tuple_id(tuple)
    }

    /// Returns the name of `tuple`, when present.
    pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.data().space.tuple_name(tuple)
    }

    /// Returns the selected dimension identifier, when present.
    pub fn dim_id(&self, dim: SpaceDim, pos: usize) -> Option<Id> {
        self.data().space.dim_id(dim, pos)
    }

    /// Finds the first selected dimension with identifier `id`.
    pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize> {
        self.data().space.find_dim_by_id(dim, id)
    }

    /// Finds the first selected dimension named `name`.
    pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize> {
        self.data().space.find_dim_by_name(dim, name)
    }

    /// Returns the selected dimension count.
    pub fn dim(&self, dim: SpaceDim) -> usize {
        self.data().space.dim(dim)
    }

    /// Returns the total parameter, domain, and result dimension count.
    pub fn total_dim(&self) -> usize {
        self.data().space.total_dim()
    }

    /// Returns the number of result components.
    pub fn len(&self) -> usize {
        self.data().values.len()
    }

    /// Returns whether there are no result components.
    pub fn is_empty(&self) -> bool {
        self.data().values.is_empty()
    }

    /// Returns whether the result tuple has an identifier.
    pub fn has_range_tuple_id(&self) -> bool {
        self.data()
            .space
            .has_tuple_id(self.data().space.output_tuple())
    }

    /// Returns whether `tuple` has an identifier.
    pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool {
        self.data().space.has_tuple_id(tuple)
    }

    /// Returns whether any component is NaN.
    pub fn involves_nan(&self) -> bool {
        self.data().values.iter().any(Val::is_nan)
    }

    /// Returns whether every component is exactly zero.
    pub fn is_zero(&self) -> bool {
        self.data().values.iter().all(Val::is_zero)
    }

    /// Returns whether the result tuple wraps a map.
    pub fn range_is_wrapping(&self) -> bool {
        self.data().space.range_is_wrapping()
    }

    /// Validates the selected range and reports that scalar components involve no dimensions.
    pub fn involves_dims(&self, dim: SpaceDim, range: impl RangeBounds<usize>) -> bool {
        let range = range_bounds(range, self.data().space.dim(dim));
        if range.is_empty() {
            return false;
        }
        assert!(
            range.end <= self.data().space.dim(dim),
            "dimension range is out of bounds"
        );
        false
    }

    /// Compares complete spaces and exact component values.
    pub fn plain_is_equal(&self, other: &MultiVal<S>) -> bool {
        self.data().space == other.data().space
            && self
                .data()
                .values
                .iter()
                .zip(&other.data().values)
                .all(|(left, right)| left == right)
    }

    /// Compares complete spaces and exact component values.
    pub fn is_equal(&self, other: &MultiVal<S>) -> bool {
        self.plain_is_equal(other)
    }

    /// Adds corresponding exact values after implicit parameter alignment.
    pub fn add(self, other: MultiVal<S>) -> MultiVal<S> {
        self.binary(other, |left, right| left + right)
    }

    /// Subtracts corresponding exact values after implicit parameter alignment.
    pub fn sub(self, other: MultiVal<S>) -> MultiVal<S> {
        self.binary(other, |left, right| left - right)
    }

    /// Selects the elementwise minimum after implicit parameter alignment.
    pub fn min(self, other: MultiVal<S>) -> MultiVal<S> {
        self.binary(other, Val::min)
    }

    /// Selects the elementwise maximum after implicit parameter alignment.
    pub fn max(self, other: MultiVal<S>) -> MultiVal<S> {
        self.binary(other, Val::max)
    }

    /// Computes elementwise floored integer remainders.
    pub fn mod_floor_multi(self, other: MultiVal<S>) -> MultiVal<S> {
        self.binary(other, Val::mod_floor)
    }

    /// Multiplies corresponding values after implicit parameter alignment.
    pub fn scale_multi(self, other: MultiVal<S>) -> MultiVal<S> {
        self.binary(other, |left, right| left * right)
    }

    /// Divides corresponding values after implicit parameter alignment.
    pub fn scale_down_multi(self, other: MultiVal<S>) -> MultiVal<S> {
        self.binary(other, |left, right| left / right)
    }

    /// Adds `value` to every component.
    pub fn add_constant(self, value: impl IntoVal) -> MultiVal<S> {
        self.scalar(value, |left, right| left + right)
    }

    /// Computes the floored integer remainder of every component by `value`.
    pub fn mod_floor(self, value: impl IntoVal) -> MultiVal<S> {
        self.scalar(value, Val::mod_floor)
    }

    /// Multiplies every component by a finite rational value.
    pub fn scale(self, value: impl IntoVal) -> MultiVal<S> {
        let value = value.into_val(self.ctx());
        assert!(value.is_rational(), "expecting rational factor");
        self.scalar(value, |left, right| left * right)
    }

    /// Divides every component by a nonzero finite rational value.
    pub fn scale_down(self, value: impl IntoVal) -> MultiVal<S> {
        let value = value.into_val(self.ctx());
        assert!(value.is_rational(), "expecting rational factor");
        assert!(!value.is_zero(), "cannot scale down by zero");
        self.scalar(value, |left, right| left / right)
    }

    /// Negates every component.
    pub fn neg(mut self) -> MultiVal<S> {
        let context = self.ctx().clone();
        let checkpoint = context.operation();
        for value in &mut self.handle.make_mut().values {
            checkpoint.checkpoint();
            *value = -value.clone();
        }
        self
    }

    /// Forms the Cartesian product of two complete spaces and result tuples.
    pub fn product<X: TupleSpec>(self, other: MultiVal<X>) -> MultiVal<Pair<S, X>> {
        let (left, right) = self.aligned(other);
        let space = product_space(left.data().space.clone(), right.data().space.clone(), false);
        let mut values = left.data().values.clone();
        values.extend(right.data().values.iter().cloned());
        MultiVal::new(space, values)
    }

    /// Products two result tuples that have equal domains.
    pub fn range_product<X: TupleSpec>(self, other: MultiVal<X>) -> MultiVal<Pair<S, X>> {
        let (left, right) = self.aligned(other);
        let space = product_space(left.data().space.clone(), right.data().space.clone(), true);
        let mut values = left.data().values.clone();
        values.extend(right.data().values.iter().cloned());
        MultiVal::new(space, values)
    }

    /// Products two result tuples and flattens the resulting pair.
    pub fn flat_range_product<X: TupleSpec>(self, other: MultiVal<X>) -> MultiVal<Dyn> {
        let product = self.range_product(other);
        let space = product.data().space.clone().flatten_output();
        MultiVal::new(space, product.data().values.clone())
    }

    /// Converts a set-shaped tuple into a map with a zero-dimensional anonymous domain.
    pub fn from_range(self) -> MultiVal<S> {
        assert!(
            self.data().space.is_set(),
            "from_range requires a set-shaped value tuple"
        );
        let params = self.data().space.clone().params().set_from_params();
        let range = self
            .data()
            .space
            .clone()
            .try_into_set()
            .unwrap_or_else(|_| unreachable!());
        let space = MapSpace::from_domain_and_range(params, range).into_space();
        MultiVal::new(space, self.data().values.clone())
    }

    /// Removes the internal domain, which scalar values never involve.
    pub fn project_domain_on_params(mut self) -> MultiVal<S> {
        let space = self.data().space.clone().project_domain_on_params();
        self.handle.make_mut().space = space;
        self
    }

    /// Flattens a wrapped result tuple and erases its compile-time descriptor.
    pub fn flatten_range(self) -> MultiVal<Dyn> {
        let space = self.data().space.clone().flatten_output();
        MultiVal::new(space, self.data().values.clone())
    }

    /// Inserts `other` into the result coordinates at `pos`.
    pub fn range_splice<X: TupleSpec>(
        self,
        pos: usize,
        other: MultiVal<X>,
    ) -> MultiVal<S::Weakened> {
        let (left, right) = self.aligned(other);
        left.range_splice_aligned(pos, right)
    }

    /// Inserts `other` into both the internal domain and result coordinates.
    pub fn splice<X: TupleSpec>(
        self,
        domain_pos: usize,
        range_pos: usize,
        other: MultiVal<X>,
    ) -> MultiVal<S::Weakened> {
        let (mut left, mut right) = self.aligned(other);
        let left_domain = left.data().space.domain_dim();
        let right_domain = right.data().space.domain_dim();
        assert!(
            domain_pos <= left_domain,
            "domain splice position is out of bounds"
        );
        let left_space = left
            .data()
            .space
            .clone()
            .insert_domain_dims(domain_pos, right_domain);
        let right_space = right
            .data()
            .space
            .clone()
            .insert_domain_dims(right_domain, left_domain - domain_pos)
            .insert_domain_dims(0, domain_pos);
        assert_equal_domains(&left_space, &right_space);
        left.handle.make_mut().space = left_space;
        right.handle.make_mut().space = right_space;
        left.range_splice_aligned(range_pos, right)
    }

    /// Appends anonymous parameters.
    pub fn add_params(self, n: usize) -> MultiVal<S> {
        let pos = self.data().space.dim(SpaceDim::Param);
        self.insert_params(pos, n)
    }

    /// Appends anonymous internal-domain dimensions.
    pub fn add_domain_dims(self, n: usize) -> MultiVal<S> {
        let pos = self.data().space.domain_dim();
        self.insert_domain_dims(pos, n)
    }

    /// Inserts anonymous parameters.
    pub fn insert_params(mut self, pos: usize, n: usize) -> MultiVal<S> {
        if n == 0 {
            return self;
        }
        let space = self
            .data()
            .space
            .clone()
            .insert_dims(SpaceDim::Param, pos, n);
        self.handle.make_mut().space = space;
        self
    }

    /// Inserts anonymous internal-domain dimensions.
    pub fn insert_domain_dims(mut self, pos: usize, n: usize) -> MultiVal<S> {
        if n == 0
            && (!self.data().space.is_map()
                || !self.data().space.dim_is_named_or_nested(SpaceDim::In))
        {
            return self;
        }
        let space = self.data().space.clone().insert_domain_dims(pos, n);
        self.handle.make_mut().space = space;
        self
    }

    /// Removes a parameter range.
    pub fn project_out_params(mut self, range: impl RangeBounds<usize>) -> MultiVal<S> {
        let range = normalize_range(range, self.data().space.dim(SpaceDim::Param));
        let original = self.data().space.clone();
        let space = original.clone().drop_dims(SpaceDim::Param, range);
        if original.same_allocation(&space) {
            return self;
        }
        self.handle.make_mut().space = space;
        self
    }

    /// Removes an internal-domain range.
    pub fn project_out_domain(mut self, range: impl RangeBounds<usize>) -> MultiVal<S> {
        let range = normalize_range(range, self.data().space.domain_dim());
        let original = self.data().space.clone();
        let space = original.clone().drop_domain_dims(range);
        if original.same_allocation(&space) {
            return self;
        }
        self.handle.make_mut().space = space;
        self
    }

    /// Removes a result-coordinate range and weakens the tuple descriptor.
    pub fn project_out_range(mut self, range: impl RangeBounds<usize>) -> MultiVal<S::Weakened> {
        let range = normalize_range(range, self.len());
        let output_dim = self.data().space.output_dim();
        let space = self
            .data()
            .space
            .clone()
            .drop_dims(output_dim, range.clone());
        let data = self.handle.make_mut();
        data.space = space;
        data.values.drain(range);
        Self::from_handle(self.handle)
    }

    /// Replaces one component while preserving tuple shape.
    pub fn set_at(mut self, pos: usize, value: impl IntoVal) -> MultiVal<S> {
        assert!(pos < self.len(), "value position {pos} is out of bounds");
        let value = value.into_val(self.ctx());
        self.handle.make_mut().values[pos] = value;
        self
    }

    /// Replaces an ordinary dimension identifier.
    pub fn set_dim_id<'a>(
        mut self,
        dim: SpaceDim,
        pos: usize,
        id: impl IntoIdArg<'a>,
    ) -> MultiVal<S> {
        let space = self.data().space.clone().set_dim_id(dim, pos, id);
        self.handle.make_mut().space = space;
        self
    }

    /// Replaces an ordinary dimension name.
    pub fn set_dim_name<'a>(
        mut self,
        dim: SpaceDim,
        pos: usize,
        name: impl IntoName<'a>,
    ) -> MultiVal<S> {
        let space = self.data().space.clone().set_dim_name(dim, pos, name);
        self.handle.make_mut().space = space;
        self
    }
}

impl MultiVal<Dyn> {
    /// Parses a complete dynamic value tuple.
    pub fn parse(ctx: &Context, text: &str) -> Result<MultiVal<Dyn>, ParseError> {
        <Self as Parse>::parse(ctx, text)
    }

    /// Parses the first dynamic value tuple and ignores trailing input, as C does.
    pub fn parse_prefix(ctx: &Context, text: &str) -> Result<MultiVal<Dyn>, ParseError> {
        private::syntax::parse_prefix(text, "multi value", |parser| {
            let (space, values) = parse_multi_space(ctx, parser, Val::parse_from_parser)?;
            Ok(Self::new(space, values))
        })
    }

    /// Replaces the result tuple identifier.
    pub fn set_range_tuple_id<'a>(mut self, id: impl IntoIdArg<'a>) -> MultiVal<Dyn> {
        let tuple = self.data().space.output_tuple();
        let space = self.data().space.clone().set_tuple_id(tuple, id);
        self.handle.make_mut().space = space;
        self
    }

    /// Replaces a runtime-selected tuple identifier.
    pub fn set_tuple_id<'a>(mut self, tuple: SpaceTuple, id: impl IntoIdArg<'a>) -> MultiVal<Dyn> {
        let space = self.data().space.clone().set_tuple_id(tuple, id);
        self.handle.make_mut().space = space;
        self
    }

    /// Replaces a runtime-selected tuple name.
    pub fn set_tuple_name<'a>(
        mut self,
        tuple: SpaceTuple,
        name: impl IntoName<'a>,
    ) -> MultiVal<Dyn> {
        let space = self.data().space.clone().set_tuple_name(tuple, name);
        self.handle.make_mut().space = space;
        self
    }

    /// Removes the result tuple identifier.
    pub fn reset_range_tuple_id(mut self) -> MultiVal<Dyn> {
        let tuple = self.data().space.output_tuple();
        let space = self.data().space.clone().reset_tuple_id(tuple);
        self.handle.make_mut().space = space;
        self
    }

    /// Removes a runtime-selected tuple identifier.
    pub fn reset_tuple_id(mut self, tuple: SpaceTuple) -> MultiVal<Dyn> {
        let space = self.data().space.clone().reset_tuple_id(tuple);
        self.handle.make_mut().space = space;
        self
    }

    /// Replaces payload-bearing space identifiers by plain identifiers with the same names.
    pub fn reset_user(mut self) -> MultiVal<Dyn> {
        let space = self.data().space.clone().reset_user();
        self.handle.make_mut().space = space;
        self
    }
}

impl<A: TupleSpec, B: TupleSpec> MultiVal<Pair<A, B>> {
    /// Extracts the second factor of a wrapped set-shaped result.
    pub fn factor_range(self) -> MultiVal<B> {
        assert!(
            self.data().space.is_set() && self.data().space.is_wrapping(),
            "factor_range requires a wrapped set-shaped result"
        );
        let space = self.data().space.clone().unwrap().range();
        let keep = space.tuple_dim(SpaceTuple::Set);
        let values = self.data().values[self.len() - keep..].to_vec();
        MultiVal::new(space, values)
    }

    /// Extracts the first factor of a wrapped result.
    pub fn range_factor_domain(self) -> MultiVal<A> {
        let space = range_factor_space(self.data().space.clone(), true);
        let keep = space.tuple_dim(space.output_tuple());
        let values = self.data().values[..keep].to_vec();
        MultiVal::new(space, values)
    }

    /// Extracts the second factor of a wrapped result.
    pub fn range_factor_range(self) -> MultiVal<B> {
        let space = range_factor_space(self.data().space.clone(), false);
        let keep = space.tuple_dim(space.output_tuple());
        let values = self.data().values[self.len() - keep..].to_vec();
        MultiVal::new(space, values)
    }
}

impl<S: TupleSpec> Clone for MultiVal<S> {
    /// Increments one non-atomic reference count without cloning components.
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
            invariant: PhantomData,
        }
    }
}

impl Parse for MultiVal<Dyn> {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        private::syntax::parse_complete(text, "multi value", |parser| {
            let (space, values) = parse_multi_space(ctx, parser, Val::parse_from_parser)?;
            Ok(Self::new(space, values))
        })
    }
}

impl<S: TupleSpec> DefaultFormat for MultiVal<S> {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        write_multi_space(&self.data().space, sink, |sink, index| {
            self.data().values[index].write_isl(sink)
        })
    }
}

impl<S: TupleSpec> fmt::Display for MultiVal<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl<S: TupleSpec> fmt::Debug for MultiVal<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("MultiVal(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

impl<S: TupleSpec> MultiId<S> {
    fn new(space: Space, ids: Vec<Id>) -> Self {
        validate_ids::<S>(&space, &ids);
        Self {
            handle: CowHandle::new(MultiIdData { space, ids }),
            invariant: PhantomData,
        }
    }

    fn from_handle<T: TupleSpec>(handle: CowHandle<MultiIdData>) -> MultiId<T> {
        validate_ids::<T>(&handle.get().space, &handle.get().ids);
        MultiId {
            handle,
            invariant: PhantomData,
        }
    }

    fn data(&self) -> &MultiIdData {
        self.handle.get()
    }

    fn aligned<X: TupleSpec>(mut self, mut other: MultiId<X>) -> (Self, MultiId<X>) {
        assert!(
            self.ctx().same_context(other.ctx()),
            "identifier tuples belong to different Contexts"
        );
        if self.data().space.has_equal_params(&other.data().space) {
            return (self, other);
        }
        let left_space = self.data().space.clone().align_params(&other.data().space);
        let right_space = other.data().space.clone().align_params(&left_space);
        self.handle.make_mut().space = left_space;
        other.handle.make_mut().space = right_space;
        (self, other)
    }

    fn range_splice_aligned<X: TupleSpec>(
        mut self,
        pos: usize,
        other: MultiId<X>,
    ) -> MultiId<S::Weakened> {
        assert!(pos <= self.len(), "result splice position is out of bounds");
        assert_equal_domains(&self.data().space, &other.data().space);
        let other_dim_ids: Vec<_> = (0..other.len())
            .map(|index| {
                other
                    .data()
                    .space
                    .dim_id(other.data().space.output_dim(), index)
            })
            .collect();
        let output_dim = self.data().space.output_dim();
        let mut space = self
            .data()
            .space
            .clone()
            .insert_dims(output_dim, pos, other.len());
        for (offset, id) in other_dim_ids.into_iter().enumerate() {
            if let Some(id) = id {
                space = space.set_dim_id(output_dim, pos + offset, id);
            }
        }
        let inserted = other.data().ids.clone();
        let data = self.handle.make_mut();
        data.space = space;
        data.ids.splice(pos..pos, inserted);
        Self::from_handle(self.handle)
    }

    /// Constructs a result tuple from a checked set space and identifiers in coordinate order.
    pub fn from_iter(space: SetSpace<S>, ids: impl IntoIterator<Item = Id>) -> MultiId<S> {
        Self::new(space.into_space(), ids.into_iter().collect())
    }

    /// Reorders parameters to `model`, then appends parameters absent from it.
    pub fn align_params(mut self, model: Space) -> MultiId<S> {
        let space = self.data().space.clone().align_params(&model);
        self.handle.make_mut().space = space;
        self
    }

    /// Returns the identifier at `pos`.
    pub fn at(&self, pos: usize) -> Id {
        self.data()
            .ids
            .get(pos)
            .unwrap_or_else(|| panic!("identifier position {pos} is out of bounds"))
            .clone()
    }

    /// Returns the Context that owns the complete tuple.
    pub fn ctx(&self) -> &Context {
        self.data().space.ctx()
    }

    /// Writes the C `isl_multi_id_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns the parameter domain for a set-shaped tuple or the map domain otherwise.
    pub fn domain_space(&self) -> Space {
        if self.data().space.is_set() {
            self.data().space.clone().params()
        } else {
            self.data().space.clone().domain()
        }
    }

    /// Iterates over owned O(1)-clone identifiers in result-coordinate order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Id> + '_ {
        self.data().ids.iter().cloned()
    }

    /// Returns the complete dynamic space.
    pub fn space(&self) -> Space {
        self.data().space.clone()
    }

    /// Returns the number of result components.
    pub fn len(&self) -> usize {
        self.data().ids.len()
    }

    /// Returns whether there are no result components.
    pub fn is_empty(&self) -> bool {
        self.data().ids.is_empty()
    }

    /// Compares complete spaces and component identifier identity.
    pub fn plain_is_equal(&self, other: &MultiId<S>) -> bool {
        self.data().space == other.data().space && self.data().ids == other.data().ids
    }

    /// Returns whether the result tuple wraps a map.
    pub fn range_is_wrapping(&self) -> bool {
        self.data().space.range_is_wrapping()
    }

    /// Forms a wrapped product of two result tuples that have equal domains.
    pub fn range_product<X: TupleSpec>(self, other: MultiId<X>) -> MultiId<Pair<S, X>> {
        let (left, right) = self.aligned(other);
        let space = product_space(left.data().space.clone(), right.data().space.clone(), true);
        let mut ids = left.data().ids.clone();
        ids.extend(right.data().ids.iter().cloned());
        MultiId::new(space, ids)
    }

    /// Products two result tuples and flattens the resulting pair.
    pub fn flat_range_product<X: TupleSpec>(self, other: MultiId<X>) -> MultiId<Dyn> {
        let product = self.range_product(other);
        let space = product.data().space.clone().flatten_output();
        MultiId::new(space, product.data().ids.clone())
    }

    /// Converts a set-shaped tuple into a map with a zero-dimensional anonymous domain.
    pub fn from_range(self) -> MultiId<S> {
        assert!(
            self.data().space.is_set(),
            "from_range requires a set-shaped identifier tuple"
        );
        let params = self.data().space.clone().params().set_from_params();
        let range = self
            .data()
            .space
            .clone()
            .try_into_set()
            .unwrap_or_else(|_| unreachable!());
        let space = MapSpace::from_domain_and_range(params, range).into_space();
        MultiId::new(space, self.data().ids.clone())
    }

    /// Flattens a wrapped result tuple and erases its compile-time descriptor.
    pub fn flatten_range(self) -> MultiId<Dyn> {
        let space = self.data().space.clone().flatten_output();
        MultiId::new(space, self.data().ids.clone())
    }

    /// Inserts `other` into the result coordinates at `pos`.
    pub fn range_splice<X: TupleSpec>(self, pos: usize, other: MultiId<X>) -> MultiId<S::Weakened> {
        let (left, right) = self.aligned(other);
        left.range_splice_aligned(pos, right)
    }

    /// Replaces one component while preserving tuple shape.
    pub fn set_at(mut self, pos: usize, id: Id) -> MultiId<S> {
        assert!(
            pos < self.len(),
            "identifier position {pos} is out of bounds"
        );
        assert!(
            self.ctx().same_context(id.ctx()),
            "identifier belongs to a different Context"
        );
        self.handle.make_mut().ids[pos] = id;
        self
    }
}

impl MultiId<Dyn> {
    /// Parses a complete dynamic identifier tuple.
    pub fn parse(ctx: &Context, text: &str) -> Result<MultiId<Dyn>, ParseError> {
        <Self as Parse>::parse(ctx, text)
    }

    /// Parses the first dynamic identifier tuple and ignores trailing input, as C does.
    pub fn parse_prefix(ctx: &Context, text: &str) -> Result<MultiId<Dyn>, ParseError> {
        private::syntax::parse_prefix(text, "multi identifier", |parser| {
            let (space, ids) = parse_multi_space(ctx, parser, Id::parse_from_parser)?;
            Ok(Self::new(space, ids))
        })
    }

    /// Replaces payload-bearing space identifiers by plain identifiers with the same names.
    pub fn reset_user(mut self) -> MultiId<Dyn> {
        let space = self.data().space.clone().reset_user();
        self.handle.make_mut().space = space;
        self
    }
}

impl<A: TupleSpec, B: TupleSpec> MultiId<Pair<A, B>> {
    /// Extracts the second factor of a wrapped set-shaped result.
    pub fn factor_range(self) -> MultiId<B> {
        assert!(
            self.data().space.is_set() && self.data().space.is_wrapping(),
            "factor_range requires a wrapped set-shaped result"
        );
        let space = self.data().space.clone().unwrap().range();
        let keep = space.tuple_dim(SpaceTuple::Set);
        let ids = self.data().ids[self.len() - keep..].to_vec();
        MultiId::new(space, ids)
    }

    /// Extracts the first factor of a wrapped result.
    pub fn range_factor_domain(self) -> MultiId<A> {
        let space = range_factor_space(self.data().space.clone(), true);
        let keep = space.tuple_dim(space.output_tuple());
        let ids = self.data().ids[..keep].to_vec();
        MultiId::new(space, ids)
    }

    /// Extracts the second factor of a wrapped result.
    pub fn range_factor_range(self) -> MultiId<B> {
        let space = range_factor_space(self.data().space.clone(), false);
        let keep = space.tuple_dim(space.output_tuple());
        let ids = self.data().ids[self.len() - keep..].to_vec();
        MultiId::new(space, ids)
    }
}

impl<S: TupleSpec> Clone for MultiId<S> {
    /// Increments one non-atomic reference count without cloning components.
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
            invariant: PhantomData,
        }
    }
}

impl Parse for MultiId<Dyn> {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        private::syntax::parse_complete(text, "multi identifier", |parser| {
            let (space, ids) = parse_multi_space(ctx, parser, Id::parse_from_parser)?;
            Ok(Self::new(space, ids))
        })
    }
}

impl<S: TupleSpec> DefaultFormat for MultiId<S> {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        write_multi_space(&self.data().space, sink, |sink, index| {
            self.data().ids[index].write_isl(sink)
        })
    }
}

impl<S: TupleSpec> fmt::Display for MultiId<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl<S: TupleSpec> fmt::Debug for MultiId<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("MultiId(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

fn validate_values<S: TupleSpec>(space: &Space, values: &[Val]) {
    validate_space::<S>(space, values.len());
    assert!(
        values
            .iter()
            .all(|value| space.ctx().same_context(value.ctx())),
        "value belongs to a different Context"
    );
}

fn validate_ids<S: TupleSpec>(space: &Space, ids: &[Id]) {
    validate_space::<S>(space, ids.len());
    assert!(
        ids.iter().all(|id| space.ctx().same_context(id.ctx())),
        "identifier belongs to a different Context"
    );
}

fn validate_space<S: TupleSpec>(space: &Space, len: usize) {
    assert!(
        space.is_set() || space.is_map(),
        "multi result requires a set or map space"
    );
    let tuple = space.output_tuple();
    assert_eq!(
        space.tuple_dim(tuple),
        len,
        "component count does not match result arity"
    );
    assert!(
        S::matches(space, tuple),
        "multi result does not satisfy its tuple descriptor"
    );
}

fn product_space(left: Space, right: Space, range_only: bool) -> Space {
    let space = match (left.is_set(), right.is_set()) {
        (true, true) => left
            .try_into_set()
            .unwrap_or_else(|_| unreachable!())
            .product(right.try_into_set().unwrap_or_else(|_| unreachable!()))
            .into_space(),
        (false, false) => {
            let left = left.try_into_map().unwrap_or_else(|_| {
                panic!("product requires two set-shaped or two map-shaped value tuples")
            });
            let right = right.try_into_map().unwrap_or_else(|_| unreachable!());
            if range_only {
                left.range_product(right).into_space()
            } else {
                left.product(right).into_space()
            }
        }
        _ => panic!("product requires two set-shaped or two map-shaped value tuples"),
    };
    space
}

fn range_factor_space(space: Space, domain_factor: bool) -> Space {
    assert!(
        space.is_map() && space.range_is_wrapping(),
        "range factor requires a wrapped result tuple"
    );
    let domain = space
        .clone()
        .domain()
        .try_into_set()
        .unwrap_or_else(|_| unreachable!());
    let nested = space.range().unwrap();
    let selected = if domain_factor {
        nested.domain()
    } else {
        nested.range()
    }
    .try_into_set()
    .unwrap_or_else(|_| unreachable!());
    MapSpace::from_domain_and_range(domain, selected).into_space()
}

fn assert_equal_domains(left: &Space, right: &Space) {
    let equal = match (left.is_set(), right.is_set()) {
        (true, true) => true,
        (false, false) => left.clone().domain() == right.clone().domain(),
        _ => false,
    };
    assert!(equal, "value tuples have incompatible domains");
}

fn normalize_range(range: impl RangeBounds<usize>, len: usize) -> std::ops::Range<usize> {
    let range = range_bounds(range, len);
    assert!(range.end <= len, "dimension range is out of bounds");
    range
}

fn range_bounds(range: impl RangeBounds<usize>, len: usize) -> std::ops::Range<usize> {
    let start = match range.start_bound() {
        Bound::Unbounded => 0,
        Bound::Included(&value) => value,
        Bound::Excluded(_) => panic!("excluded range starts are not supported"),
    };
    let end = match range.end_bound() {
        Bound::Unbounded => len,
        Bound::Excluded(&value) => value,
        Bound::Included(&value) => value
            .checked_add(1)
            .expect("inclusive range end overflows usize"),
    };
    assert!(start <= end, "range start exceeds range end");
    start..end
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use allocation_counter::measure;
    use static_assertions::{assert_impl_all, assert_not_impl_any};

    use super::*;
    use crate::{Anonymous, Fixed, Role};

    struct ResultRole;

    assert_not_impl_any!(MultiVal: Send, Sync, PartialEq);
    assert_not_impl_any!(MultiId: Send, Sync, PartialEq);
    assert_impl_all!(MultiVal<Fixed<ResultRole, 2>>: Clone);
    assert_impl_all!(MultiId<Role<ResultRole>>: Clone);

    fn values(context: &Context, entries: &[i64]) -> MultiVal {
        MultiVal::from_iter(
            SetSpace::anonymous(context, 0, entries.len()),
            entries
                .iter()
                .copied()
                .map(|entry| Val::from_i64(context, entry)),
        )
    }

    fn ids(context: &Context, entries: &[&str]) -> MultiId {
        MultiId::from_iter(
            SetSpace::anonymous(context, 0, entries.len()),
            entries.iter().map(|entry| Id::new(context, *entry)),
        )
    }

    #[test]
    fn multi_value_parse_and_display_preserve_recursive_result_spaces() {
        let context = Context::new();
        for text in [
            "{ A[B[2] -> C[5, 7]] }",
            "[n] -> { [2] }",
            "{ A[4, infty, NaN, -1/2, 2/3] }",
        ] {
            let parsed = MultiVal::parse(&context, text).unwrap();
            assert_eq!(parsed.to_string(), text);
            assert_eq!(
                MultiVal::parse(&context, &parsed.to_string())
                    .unwrap()
                    .to_string(),
                text
            );
        }
        assert!(MultiVal::parse(&context, "{ D[i] -> A[2, 3] }").is_err());
    }

    #[test]
    fn multi_identifier_parse_display_and_equality_use_id_identity() {
        let context = Context::new();
        let parsed = MultiId::parse(&context, "[n] -> { A[x, y] }").unwrap();
        assert_eq!(parsed.to_string(), "[n] -> { A[x, y] }");
        assert_eq!(parsed.iter().count(), 2);
        assert!(parsed.plain_is_equal(&parsed.clone()));

        let space = SetSpace::anonymous(&context, 0, 1);
        let first = MultiId::from_iter(
            space.clone(),
            [Id::with_fresh_user(&context, "x", String::from("first"))],
        );
        let second = MultiId::from_iter(
            space,
            [Id::with_fresh_user(&context, "x", String::from("second"))],
        );
        assert!(!first.plain_is_equal(&second));
    }

    #[test]
    fn plain_equality_compares_cross_context_values_instead_of_panicking() {
        let left_context = Context::new();
        let right_context = Context::new();

        assert!(values(&left_context, &[1, -2]).plain_is_equal(&values(&right_context, &[1, -2])));
        assert!(!values(&left_context, &[1]).plain_is_equal(&values(&right_context, &[2])));
        assert!(ids(&left_context, &[]).plain_is_equal(&ids(&right_context, &[])));
        assert!(!ids(&left_context, &["x"]).plain_is_equal(&ids(&right_context, &["x"])));
    }

    #[test]
    fn exact_arithmetic_and_scalar_contracts_match_value_semantics() {
        let context = Context::new();
        let left = values(&context, &[5, -7]);
        let right = values(&context, &[2, 3]);
        assert_eq!(left.clone().add(right.clone()).to_string(), "{ [7, -4] }");
        assert_eq!(left.clone().sub(right.clone()).to_string(), "{ [3, -10] }");
        assert_eq!(left.clone().min(right.clone()).to_string(), "{ [2, -7] }");
        assert_eq!(left.clone().max(right.clone()).to_string(), "{ [5, 3] }");
        assert_eq!(
            left.clone().mod_floor_multi(right.clone()).to_string(),
            "{ [1, 2] }"
        );
        assert_eq!(left.clone().scale(2).to_string(), "{ [10, -14] }");
        assert_eq!(left.clone().scale_down(2).to_string(), "{ [5/2, -7/2] }");
        assert_eq!(left.clone().add_constant(4).to_string(), "{ [9, -3] }");
        assert_eq!(left.neg().to_string(), "{ [-5, 7] }");

        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                values(&context, &[1]).scale(Val::infty(&context))
            }))
            .is_err()
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                values(&context, &[1]).scale_down(0)
            }))
            .is_err()
        );
    }

    #[test]
    fn products_factors_flattening_and_splicing_preserve_coordinate_order() {
        let context = Context::new();
        let left = values(&context, &[1, 2]);
        let right = values(&context, &[3]);
        let product = left.clone().range_product(right.clone());
        assert_eq!(product.to_string(), "{ [[1, 2] -> [3]] }");
        assert_eq!(product.clone().factor_range().to_string(), "{ [3] }");
        assert_eq!(product.flatten_range().to_string(), "{ [1, 2, 3] }");

        let map_product = left
            .clone()
            .from_range()
            .range_product(right.clone().from_range());
        assert_eq!(
            map_product.clone().range_factor_domain().to_string(),
            "{ [] -> [1, 2] }"
        );
        assert_eq!(
            map_product.range_factor_range().to_string(),
            "{ [] -> [3] }"
        );
        assert_eq!(
            left.clone().range_splice(1, right.clone()).to_string(),
            "{ [1, 3, 2] }"
        );
        assert_eq!(left.product(right).to_string(), "{ [[1, 2] -> [3]] }");
    }

    #[test]
    fn products_and_splices_disambiguate_duplicate_dimension_names() {
        let context = Context::new();
        let left_name = Id::with_fresh_user(&context, "d0", 1_u8);
        let right_name = Id::with_fresh_user(&context, "d0", 2_u8);
        let left = values(&context, &[1, 2])
            .from_range()
            .add_domain_dims(1)
            .set_dim_id(SpaceDim::In, 0, &left_name);
        let right = values(&context, &[3])
            .from_range()
            .add_domain_dims(2)
            .set_dim_id(SpaceDim::In, 0, &right_name)
            .set_dim_name(SpaceDim::In, 1, "d1");
        let product = left.product(right);
        assert_eq!(
            product
                .dim_id(SpaceDim::In, 0)
                .and_then(|id| id.user::<u8>().copied()),
            Some(1)
        );
        assert_eq!(
            product
                .dim_id(SpaceDim::In, 1)
                .and_then(|id| id.user::<u8>().copied()),
            Some(2)
        );
        assert_eq!(
            product
                .dim_id(SpaceDim::In, 0)
                .and_then(|id| id.name().map(str::to_owned))
                .as_deref(),
            Some("d0")
        );
        assert_eq!(
            product
                .dim_id(SpaceDim::In, 1)
                .and_then(|id| id.name().map(str::to_owned))
                .as_deref(),
            Some("d0")
        );
        assert_eq!(
            product
                .dim_id(SpaceDim::In, 2)
                .and_then(|id| id.name().map(str::to_owned))
                .as_deref(),
            Some("d1")
        );
        assert_eq!(
            product.to_string(),
            "{ [[d0] -> [d0', d1]] -> [[1, 2] -> [3]] }"
        );

        let left = values(&context, &[1, 2])
            .set_dim_name(SpaceDim::Set, 0, "x")
            .set_dim_name(SpaceDim::Set, 1, "y");
        let right = values(&context, &[3]).set_dim_name(SpaceDim::Set, 0, "x");
        let splice = left.range_splice(1, right);
        let names: Vec<_> = (0..splice.len())
            .map(|index| {
                splice
                    .dim_id(SpaceDim::Set, index)
                    .and_then(|id| id.name().map(str::to_owned))
                    .unwrap()
            })
            .collect();
        assert_eq!(names, ["x", "x", "y"]);
        assert_eq!(splice.space().to_string(), "{ [x, x', y] }");
    }

    #[test]
    fn from_range_and_domain_surgery_keep_only_result_type_facts() {
        let context = Context::new();
        let tuple = values(&context, &[4, 5]).from_range();
        assert_eq!(tuple.to_string(), "{ [] -> [4, 5] }");
        assert_eq!(tuple.domain_space().to_string(), "{ [] }");
        let tuple = tuple
            .insert_domain_dims(0, 2)
            .set_dim_name(SpaceDim::In, 0, "i")
            .set_dim_name(SpaceDim::In, 1, "j");
        assert_eq!(tuple.to_string(), "{ [i, j] -> [4, 5] }");
        assert!(!tuple.involves_dims(SpaceDim::In, ..));
        assert_eq!(tuple.project_domain_on_params().to_string(), "{ [4, 5] }");
    }

    #[test]
    fn result_projection_and_updates_are_transactional() {
        let context = Context::new();
        let original = values(&context, &[1, 2, 3]);
        assert_eq!(
            original.clone().project_out_range(1..2).to_string(),
            "{ [1, 3] }"
        );
        assert_eq!(original.to_string(), "{ [1, 2, 3] }");

        let other_context = Context::new();
        let branch = original.clone();
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                branch.set_at(0, Val::one(&other_context))
            }))
            .is_err()
        );
        assert_eq!(original.to_string(), "{ [1, 2, 3] }");

        let map = values(&context, &[9]).from_range().add_domain_dims(1);
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                original.clone().range_splice(0, map)
            }))
            .is_err()
        );
        assert_eq!(original.to_string(), "{ [1, 2, 3] }");
    }

    #[test]
    fn clones_are_allocation_free_and_shared_updates_detach_once() {
        let context = Context::new();
        let original = values(&context, &[1, 2, 3]);
        let clone_allocations = measure(|| {
            let clone = black_box(original.clone());
            black_box(clone.len());
        });
        assert_eq!(clone_allocations.count_total, 0);
        assert!(original.handle.ptr_eq(&original.clone().handle));

        let replacement = Val::from_i64(&context, 8);
        let mut unique = Some(values(&context, &[1, 2, 3]));
        let unique_allocations = measure(|| {
            unique = Some(unique.take().unwrap().set_at(1, &replacement));
        });
        assert_eq!(unique_allocations.count_total, 0);

        let mut branch = Some(original.clone());
        let shared_allocations = measure(|| {
            branch = Some(branch.take().unwrap().set_at(1, &replacement));
        });
        assert_eq!(shared_allocations.count_total, 2);
        let branch = branch.unwrap();
        assert!(!original.handle.ptr_eq(&branch.handle));
        assert_eq!(original.to_string(), "{ [1, 2, 3] }");
        assert_eq!(branch.to_string(), "{ [1, 8, 3] }");
    }

    #[test]
    fn bounded_operations_cancel_without_publishing_partial_updates() {
        let context = Context::new();
        let original = values(&context, &[1, 2, 3]);
        let result = context.with_checkpoint_budget(1, |_| original.clone().neg());
        assert!(result.is_err());
        assert_eq!(original.to_string(), "{ [1, 2, 3] }");

        let successful = context
            .with_checkpoint_budget(3, |_| original.clone().add_constant(1))
            .unwrap();
        assert_eq!(successful.to_string(), "{ [2, 3, 4] }");
        assert_eq!(original.to_string(), "{ [1, 2, 3] }");
    }

    #[test]
    fn identifier_mutation_checks_context_and_preserves_original_branch() {
        let context = Context::new();
        let original = ids(&context, &["x", "y"]);
        let branch = original.clone().set_at(0, Id::new(&context, "z"));
        assert_eq!(original.to_string(), "{ [x, y] }");
        assert_eq!(branch.to_string(), "{ [z, y] }");

        let other = Context::new();
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                original.clone().set_at(0, Id::new(&other, "x"))
            }))
            .is_err()
        );
        assert_eq!(original.to_string(), "{ [x, y] }");
    }

    #[test]
    fn empty_tuples_and_anonymous_domain_type_are_supported() {
        let context = Context::new();
        let empty: MultiVal<Anonymous> = MultiVal::zero(Space::unit(&context).set_from_params());
        assert!(empty.is_empty());
        assert_eq!(empty.to_string(), "{ [] }");
    }
}
