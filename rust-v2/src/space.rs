//! Dynamic and statically checked tuple spaces.

use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt;
use std::fmt::Write as _;
use std::marker::PhantomData;
use std::ops::{Bound, RangeBounds};

use crate::private;
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::private::syntax::lexer::{Symbol, TokenKind};
use crate::private::syntax::parser::Parser;
use crate::tuple::{
    Anonymous, Dyn, Exact, Fixed, Pair, Role, TupleMismatch, TupleSchema, TupleSpec,
};
use crate::{Context, Id, IntoIdArg, IntoName, Parse, ParseError};

mod local;
mod local_relation;
pub(crate) mod reorder;

pub use local::LocalSpace;
use reorder::ReorderingPlan;

/// Dimensions of a set object.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SetDim {
    /// Parameters shared with the ambient context.
    Param,
    /// Coordinates of the set tuple.
    Set,
}

/// Dimensions of a map object.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MapDim {
    /// Parameters shared with the ambient context.
    Param,
    /// Coordinates of the domain tuple.
    In,
    /// Coordinates of the range tuple.
    Out,
}

/// Dimensions of a dynamically set-, map-, or parameter-shaped [`Space`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SpaceDim {
    /// Parameters shared with the ambient context.
    Param,
    /// Coordinates of a set tuple.
    Set,
    /// Coordinates of a map domain tuple.
    In,
    /// Coordinates of a map range tuple.
    Out,
}

/// A tuple position in a dynamically shaped [`Space`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SpaceTuple {
    /// The sole tuple of a set space.
    Set,
    /// The domain tuple of a map space.
    In,
    /// The range tuple of a map space.
    Out,
}

/// Coefficient dimensions of an affine expression.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum AffCoeffDim {
    /// Parameter coefficients.
    Param,
    /// Input or set-coordinate coefficients.
    In,
    /// Local-division coefficients.
    Div,
}

/// Dimensions addressable on a low-level basic set.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BasicSetDim {
    /// Parameters.
    Param,
    /// Set coordinates.
    Set,
    /// Local divisions.
    Div,
}

/// Dimensions addressable on a low-level basic map.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BasicMapDim {
    /// Parameters.
    Param,
    /// Domain coordinates.
    In,
    /// Range coordinates.
    Out,
    /// Local divisions.
    Div,
}

/// Dimensions addressable by a low-level constraint.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ConstraintDim {
    /// Parameters.
    Param,
    /// Domain or set coordinates.
    In,
    /// Range coordinates.
    Out,
    /// Local divisions.
    Div,
}

/// Dimensions addressable in a local space.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LocalSpaceDim {
    /// Parameters.
    Param,
    /// Set coordinates.
    Set,
    /// Domain coordinates.
    In,
    /// Range coordinates.
    Out,
    /// Local divisions.
    Div,
}

/// A dynamic parameter, set, or map space.
#[must_use]
pub struct Space {
    handle: CowHandle<SpaceData>,
}

pub(crate) struct SpaceData {
    context: Context,
    params: Vec<Option<Id>>,
    kind: SpaceKind,
}

#[derive(Clone)]
enum SpaceKind {
    Params,
    Set(TupleData),
    Map { domain: TupleData, range: TupleData },
}

#[derive(Clone, Copy)]
enum ComparedTuple<'a> {
    Sentinel,
    Actual(&'a TupleData),
}

#[derive(Clone)]
struct TupleData {
    id: Option<Id>,
    dims: Vec<Option<Id>>,
    nested: Option<Box<NestedMap>>,
}

#[derive(Clone)]
struct NestedMap {
    domain: TupleData,
    range: TupleData,
}

/// A checked set-space witness carrying tuple descriptor `S`.
#[must_use]
pub struct SetSpace<S: TupleSpec = Dyn> {
    space: Space,
    invariant: PhantomData<fn(S) -> S>,
}

/// A checked map-space witness carrying domain `D` and range `R`.
#[must_use]
pub struct MapSpace<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    space: Space,
    invariant: PhantomData<fn(D, R) -> (D, R)>,
}

impl CloneForWrite for SpaceData {
    fn clone_for_write(&self) -> Self {
        Self {
            context: self.context.clone(),
            params: self.params.clone(),
            kind: self.kind.clone(),
        }
    }
}

impl TupleData {
    fn anonymous(arity: usize) -> Self {
        Self {
            id: None,
            dims: vec![None; arity],
            nested: None,
        }
    }

    fn arity(&self) -> usize {
        self.dims.len()
    }

    fn reset_shape(&mut self) {
        self.id = None;
        self.nested = None;
    }

    fn pair(left: Self, right: Self) -> Self {
        let mut dims = Vec::with_capacity(left.arity() + right.arity());
        dims.extend(left.dims.iter().cloned());
        dims.extend(right.dims.iter().cloned());
        Self {
            id: None,
            dims,
            nested: Some(Box::new(NestedMap {
                domain: left,
                range: right,
            })),
        }
    }

    fn split_pair(&self) -> Option<(Self, Self)> {
        let nested = self.nested.as_deref()?;
        let domain_len = nested.domain.arity();
        let range_len = nested.range.arity();
        if domain_len.checked_add(range_len) != Some(self.arity()) {
            return None;
        }
        let mut domain = nested.domain.clone();
        let mut range = nested.range.clone();
        domain.dims = self.dims[..domain_len].to_vec();
        range.dims = self.dims[domain_len..domain_len + range_len].to_vec();
        Some((domain, range))
    }

    fn structural_eq(&self, other: &Self) -> bool {
        self.arity() == other.arity()
            && self.id == other.id
            && match (&self.nested, &other.nested) {
                (None, None) => true,
                (Some(left), Some(right)) => {
                    left.domain.structural_eq(&right.domain)
                        && left.range.structural_eq(&right.range)
                }
                _ => false,
            }
    }

    fn reset_users(&mut self, context: &Context) {
        self.id = self
            .id
            .take()
            .and_then(|id| id.name().map(|name| Id::new(context, name.to_owned())));
        for id in &mut self.dims {
            *id = id
                .take()
                .and_then(|id| id.name().map(|name| Id::new(context, name.to_owned())));
        }
        if let Some(nested) = &mut self.nested {
            nested.domain.reset_users(context);
            nested.range.reset_users(context);
        }
    }
}

impl Space {
    /// Parses the first dynamic space and ignores trailing input, as C does.
    pub fn parse_prefix(ctx: &Context, text: &str) -> Result<Space, ParseError> {
        private::syntax::parse_prefix(text, "space", |parser| parse_space(ctx, parser))
    }

    fn new(context: &Context, params: Vec<Option<Id>>, kind: SpaceKind) -> Self {
        Self {
            handle: CowHandle::new(SpaceData {
                context: context.clone(),
                params,
                kind,
            }),
        }
    }

    /// Creates a parameter space with `n_params` anonymous parameters.
    pub fn parameter_space(ctx: &Context, n_params: usize) -> Self {
        Self::new(ctx, vec![None; n_params], SpaceKind::Params)
    }

    /// Creates the zero-dimensional parameter space.
    pub fn unit(ctx: &Context) -> Self {
        Self::parameter_space(ctx, 0)
    }

    /// Returns the Context that owns this space.
    pub fn ctx(&self) -> &Context {
        &self.handle.get().context
    }

    /// Writes the C `isl_space_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns whether this is a parameter space.
    pub fn is_params(&self) -> bool {
        matches!(self.handle.get().kind, SpaceKind::Params)
    }

    /// Returns whether this is a set space.
    pub fn is_set(&self) -> bool {
        matches!(self.handle.get().kind, SpaceKind::Set(_))
    }

    /// Returns whether this is a map space.
    pub fn is_map(&self) -> bool {
        matches!(self.handle.get().kind, SpaceKind::Map { .. })
    }

    /// Converts a set-shaped dynamic space into a checked dynamic witness.
    pub fn try_into_set(self) -> Result<SetSpace<Dyn>, Self> {
        if self.is_set() {
            Ok(SetSpace::from_valid_space(self))
        } else {
            Err(self)
        }
    }

    /// Converts a map-shaped dynamic space into a checked dynamic witness.
    pub fn try_into_map(self) -> Result<MapSpace<Dyn, Dyn>, Self> {
        if self.is_map() {
            Ok(MapSpace::from_valid_space(self))
        } else {
            Err(self)
        }
    }

    pub(crate) fn output_tuple(&self) -> SpaceTuple {
        if self.is_set() {
            SpaceTuple::Set
        } else {
            assert!(self.is_map(), "multi result requires a set or map space");
            SpaceTuple::Out
        }
    }

    pub(crate) fn output_dim(&self) -> SpaceDim {
        if self.is_set() {
            SpaceDim::Set
        } else {
            assert!(self.is_map(), "multi result requires a set or map space");
            SpaceDim::Out
        }
    }

    pub(crate) fn domain_dim(&self) -> usize {
        if self.is_set() {
            0
        } else {
            assert!(self.is_map(), "multi domain requires a set or map space");
            self.dim(SpaceDim::In)
        }
    }

    pub(crate) fn insert_domain_dims(mut self, pos: usize, n: usize) -> Self {
        let domain_len = self.domain_dim();
        assert!(
            pos <= domain_len,
            "domain dimension position {pos} is out of bounds"
        );
        if self.is_map() {
            return self.insert_dims(SpaceDim::In, pos, n);
        }
        if n == 0 {
            return self;
        }
        let data = self.handle.make_mut();
        let SpaceKind::Set(range) = &mut data.kind else {
            unreachable!()
        };
        let range = range.clone();
        data.kind = SpaceKind::Map {
            domain: TupleData::anonymous(n),
            range,
        };
        self
    }

    pub(crate) fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        let normalized = normalize_range(range, self.domain_dim());
        if self.is_set() {
            return self;
        }
        self.drop_dims(SpaceDim::In, normalized)
    }

    pub(crate) fn project_domain_on_params(self) -> Self {
        if self.is_set() {
            return self;
        }
        let data = self.handle.get();
        let SpaceKind::Map { range, .. } = &data.kind else {
            unreachable!()
        };
        Self::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Set(range.clone()),
        )
    }

    pub(crate) fn flatten_output(mut self) -> Self {
        let tuple = self.output_tuple();
        let output = self.tuple_mut(tuple);
        if output.nested.is_some() {
            output.reset_shape();
        }
        self
    }

    /// Returns a selected dimension count.
    pub fn dim(&self, dim: SpaceDim) -> usize {
        self.dim_slice(dim).len()
    }

    /// Returns the number of parameters and tuple dimensions.
    pub fn total_dim(&self) -> usize {
        let data = self.handle.get();
        data.params.len()
            + match &data.kind {
                SpaceKind::Params => 0,
                SpaceKind::Set(tuple) => tuple.arity(),
                SpaceKind::Map { domain, range } => domain.arity() + range.arity(),
            }
    }

    /// Returns the arity of one set, domain, or range tuple.
    pub fn tuple_dim(&self, tuple: SpaceTuple) -> usize {
        self.tuple(tuple).arity()
    }

    /// Returns a cloned dimension identifier, when present.
    pub fn dim_id(&self, dim: SpaceDim, pos: usize) -> Option<Id> {
        self.dim_slice(dim)
            .get(pos)
            .unwrap_or_else(|| panic!("dimension position {pos} is out of bounds"))
            .clone()
    }

    /// Returns the dimension name, when present.
    pub fn dim_name(&self, dim: SpaceDim, pos: usize) -> Option<&str> {
        self.dim_slice(dim)
            .get(pos)
            .unwrap_or_else(|| panic!("dimension position {pos} is out of bounds"))
            .as_ref()
            .and_then(Id::name)
    }

    /// Returns whether the selected dimension has an identifier.
    pub fn has_dim_id(&self, dim: SpaceDim, pos: usize) -> bool {
        self.dim_id(dim, pos).is_some()
    }

    /// Returns whether the selected dimension has a name.
    pub fn has_dim_name(&self, dim: SpaceDim, pos: usize) -> bool {
        self.dim_name(dim, pos).is_some()
    }

    /// Finds the position carrying `id`.
    pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize> {
        assert!(
            self.ctx().same_context(id.ctx()),
            "identifier belongs to a different Context"
        );
        self.dim_slice(dim)
            .iter()
            .position(|candidate| candidate.as_ref() == Some(id))
    }

    /// Finds the first position with the given name.
    pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize> {
        self.dim_slice(dim)
            .iter()
            .position(|candidate| candidate.as_ref().and_then(Id::name) == Some(name))
    }

    /// Returns a cloned tuple identifier, when present.
    pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<Id> {
        self.tuple(tuple).id.clone()
    }

    /// Returns the tuple name, when present.
    pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.tuple(tuple).id.as_ref().and_then(Id::name)
    }

    /// Returns whether a tuple identifier is present.
    pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool {
        self.tuple(tuple).id.is_some()
    }

    /// Returns whether a tuple name is present.
    pub fn has_tuple_name(&self, tuple: SpaceTuple) -> bool {
        self.tuple_name(tuple).is_some()
    }

    /// Returns the domain tuple identifier of a map.
    pub fn domain_tuple_id(&self) -> Option<Id> {
        assert!(self.is_map(), "domain tuple requires a map space");
        self.tuple_id(SpaceTuple::In)
    }

    /// Returns the range tuple identifier of a map.
    pub fn range_tuple_id(&self) -> Option<Id> {
        assert!(self.is_map(), "range tuple requires a map space");
        self.tuple_id(SpaceTuple::Out)
    }

    /// Returns whether a map domain tuple identifier is present.
    pub fn has_domain_tuple_id(&self) -> bool {
        assert!(self.is_map(), "domain tuple requires a map space");
        self.has_tuple_id(SpaceTuple::In)
    }

    /// Returns whether a map range tuple identifier is present.
    pub fn has_range_tuple_id(&self) -> bool {
        assert!(self.is_map(), "range tuple requires a map space");
        self.has_tuple_id(SpaceTuple::Out)
    }

    /// Replaces a dimension identifier.
    pub fn set_dim_id<'a>(mut self, dim: SpaceDim, pos: usize, id: impl IntoIdArg<'a>) -> Self {
        let id = id.into_id_arg().resolve(self.ctx());
        let slots = self.dim_slice_mut(dim);
        assert!(
            pos < slots.len(),
            "dimension position {pos} is out of bounds"
        );
        slots[pos] = Some(id);
        self
    }

    /// Replaces a dimension name with an identifier interned in this Context.
    pub fn set_dim_name<'a>(self, dim: SpaceDim, pos: usize, name: impl IntoName<'a>) -> Self {
        let id = Id::new(self.ctx(), name);
        self.set_dim_id(dim, pos, id)
    }

    pub(crate) fn reset_dim_id(mut self, dim: SpaceDim, pos: usize) -> Self {
        let slots = self.dim_slice_mut(dim);
        assert!(
            pos < slots.len(),
            "dimension position {pos} is out of bounds"
        );
        slots[pos] = None;
        self
    }

    /// Replaces a tuple identifier.
    pub fn set_tuple_id<'a>(mut self, tuple: SpaceTuple, id: impl IntoIdArg<'a>) -> Self {
        let id = id.into_id_arg().resolve(self.ctx());
        self.tuple_mut(tuple).id = Some(id);
        self
    }

    /// Replaces a tuple name with an identifier interned in this Context.
    pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Self {
        let id = Id::new(self.ctx(), name);
        self.set_tuple_id(tuple, id)
    }

    /// Removes a tuple identifier without changing its shape.
    pub fn reset_tuple_id(mut self, tuple: SpaceTuple) -> Self {
        self.tuple_mut(tuple).id = None;
        self
    }

    /// Replaces the domain tuple identifier of a map.
    pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Self {
        assert!(self.is_map(), "domain tuple requires a map space");
        self.set_tuple_id(SpaceTuple::In, id)
    }

    /// Replaces the range tuple identifier of a map.
    pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Self {
        assert!(self.is_map(), "range tuple requires a map space");
        self.set_tuple_id(SpaceTuple::Out, id)
    }

    /// Replaces payload-bearing identifiers by plain identifiers with the same names.
    pub fn reset_user(mut self) -> Self {
        let context = self.ctx().clone();
        let data = self.handle.make_mut();
        for id in &mut data.params {
            *id = id
                .take()
                .and_then(|id| id.name().map(|name| Id::new(&context, name.to_owned())));
        }
        match &mut data.kind {
            SpaceKind::Params => {}
            SpaceKind::Set(tuple) => tuple.reset_users(&context),
            SpaceKind::Map { domain, range } => {
                domain.reset_users(&context);
                range.reset_users(&context);
            }
        }
        self
    }

    /// Appends dimensions of the selected kind.
    pub fn add_dims(mut self, dim: SpaceDim, n: usize) -> Self {
        self.prepare_dim_mutation(dim);
        if n == 0 {
            return self;
        }
        self.dim_slice_mut(dim).extend(std::iter::repeat_n(None, n));
        self
    }

    /// Inserts zero or more dimensions at `pos`.
    pub fn insert_dims(mut self, dim: SpaceDim, pos: usize, n: usize) -> Self {
        if n == 0 {
            self.prepare_dim_mutation(dim);
            return self;
        }
        let len = self.dim(dim);
        assert!(pos <= len, "dimension position {pos} is out of bounds");
        self.prepare_dim_mutation(dim);
        let slots = self.dim_slice_mut(dim);
        slots.splice(pos..pos, std::iter::repeat_n(None, n));
        self
    }

    /// Removes a contiguous range of dimensions.
    pub fn drop_dims(mut self, dim: SpaceDim, range: impl RangeBounds<usize>) -> Self {
        let len = self.dim(dim);
        let normalized = range_bounds(range, len);
        if normalized.start == normalized.end {
            self.prepare_dim_mutation(dim);
            return self;
        }
        assert!(normalized.end <= len, "dimension range is out of bounds");
        self.prepare_dim_mutation(dim);
        self.dim_slice_mut(dim).drain(normalized);
        self
    }

    /// Moves dimensions between distinct kinds.
    pub fn move_dims(mut self, dst: (SpaceDim, usize), src: (SpaceDim, usize), n: usize) -> Self {
        self.prepare_dim_mutation(src.0);
        self.prepare_dim_mutation(dst.0);
        if n == 0 {
            return self;
        }
        let src_len = self.dim(src.0);
        assert!(
            src.1.checked_add(n).is_some_and(|end| end <= src_len),
            "source dimension range is out of bounds"
        );
        if dst.0 == src.0 && dst.1 == src.1 {
            return self;
        }
        assert!(
            dst.0 != src.0,
            "moving within one dimension kind is not supported; use a family reorder operation"
        );
        let dst_len = self.dim(dst.0);
        assert!(dst.1 <= dst_len, "destination position is out of bounds");
        let moved: Vec<_> = self.dim_slice_mut(src.0).drain(src.1..src.1 + n).collect();
        self.dim_slice_mut(dst.0).splice(dst.1..dst.1, moved);
        self
    }

    /// Removes every parameter.
    pub fn project_out_all_params(self) -> Self {
        self.drop_dims(SpaceDim::Param, ..)
    }

    /// Adds a parameter unless the same identifier is already present.
    pub fn add_param<'a>(mut self, id: impl IntoIdArg<'a>) -> Self {
        let id = id.into_id_arg().resolve(self.ctx());
        if self
            .handle
            .get()
            .params
            .iter()
            .any(|candidate| candidate.as_ref() == Some(&id))
        {
            return self;
        }
        self.handle.make_mut().params.push(Some(id));
        self
    }

    /// Adds an anonymous tuple to a parameter or set space.
    pub fn add_unnamed_tuple(self, arity: usize) -> Self {
        let data = self.handle.get();
        match &data.kind {
            SpaceKind::Params => Self::new(
                &data.context,
                data.params.clone(),
                SpaceKind::Set(TupleData::anonymous(arity)),
            ),
            SpaceKind::Set(tuple) => Self::new(
                &data.context,
                data.params.clone(),
                SpaceKind::Map {
                    domain: tuple.clone(),
                    range: TupleData::anonymous(arity),
                },
            ),
            SpaceKind::Map { .. } => panic!("cannot add a tuple to a map space"),
        }
    }

    /// Adds a named tuple to a parameter or set space.
    pub fn add_named_tuple<'a>(self, id: impl IntoIdArg<'a>, arity: usize) -> Self {
        let tuple = if self.is_params() {
            SpaceTuple::Set
        } else {
            SpaceTuple::Out
        };
        self.add_unnamed_tuple(arity).set_tuple_id(tuple, id)
    }

    /// Returns a parameter-only copy of this space.
    pub fn params(self) -> Self {
        let data = self.handle.get();
        Self::new(&data.context, data.params.clone(), SpaceKind::Params)
    }

    /// Converts a parameter space into a zero-dimensional anonymous set space.
    pub fn set_from_params(self) -> SetSpace<Anonymous> {
        assert!(
            self.is_params(),
            "set_from_params requires a parameter space"
        );
        let data = self.handle.get();
        SetSpace::from_valid_space(Self::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Set(TupleData::anonymous(0)),
        ))
    }

    /// Reorders parameters to `model`, then appends parameters absent from it.
    pub fn align_params(self, model: &Self) -> Self {
        ReorderingPlan::for_parameter_alignment(self, model).into_target()
    }

    /// Returns whether parameter identifiers are positionally identical.
    pub fn has_equal_params(&self, other: &Self) -> bool {
        self.handle.get().params == other.handle.get().params
    }

    /// Returns whether both input and output tuple structures match.
    pub fn has_equal_tuples(&self, other: &Self) -> bool {
        comparison_tuple_eq(
            self.input_tuple_for_comparison(),
            other.input_tuple_for_comparison(),
        ) && comparison_tuple_eq(
            self.output_tuple_for_comparison(),
            other.output_tuple_for_comparison(),
        )
    }

    /// Compares two selected tuples by identifier, arity, and nested shape.
    pub fn tuple_is_equal(&self, tuple: SpaceTuple, other: &Self, other_tuple: SpaceTuple) -> bool {
        self.tuple(tuple).structural_eq(other.tuple(other_tuple))
    }

    /// Returns whether this set space is the exact domain of `other`.
    pub fn is_domain_of(&self, other: &Self) -> bool {
        self.is_set()
            && other.is_map()
            && self.has_equal_params(other)
            && self.tuple_is_equal(SpaceTuple::Set, other, SpaceTuple::In)
    }

    /// Returns whether this set space is the exact range of `other`.
    pub fn is_range_of(&self, other: &Self) -> bool {
        self.is_set()
            && other.is_map()
            && self.has_equal_params(other)
            && self.tuple_is_equal(SpaceTuple::Set, other, SpaceTuple::Out)
    }

    /// Returns whether this is a set wrapping a map.
    pub fn is_wrapping(&self) -> bool {
        matches!(&self.handle.get().kind, SpaceKind::Set(tuple) if tuple.nested.is_some())
    }

    /// Returns whether this map has a wrapped domain.
    pub fn domain_is_wrapping(&self) -> bool {
        matches!(
            &self.handle.get().kind,
            SpaceKind::Map { domain, .. } if domain.nested.is_some()
        )
    }

    /// Returns whether this map has a wrapped range.
    pub fn range_is_wrapping(&self) -> bool {
        matches!(
            &self.handle.get().kind,
            SpaceKind::Map { range, .. } if range.nested.is_some()
        )
    }

    /// Returns whether this is a wrapped set or a map of two wrapped tuples.
    pub fn is_product(&self) -> bool {
        self.is_wrapping() || (self.domain_is_wrapping() && self.range_is_wrapping())
    }

    /// Returns whether [`MapSpace::curry`] is applicable.
    pub fn can_curry(&self) -> bool {
        self.domain_is_wrapping()
    }

    /// Returns whether [`MapSpace::uncurry`] is applicable.
    pub fn can_uncurry(&self) -> bool {
        self.range_is_wrapping()
    }

    /// Returns whether [`MapSpace::range_curry`] is applicable.
    pub fn can_range_curry(&self) -> bool {
        let SpaceKind::Map { range, .. } = &self.handle.get().kind else {
            return false;
        };
        let Some(nested) = range.nested.as_deref() else {
            return false;
        };
        nested.domain.nested.is_some()
    }

    /// Returns whether [`MapSpace::zip`] is applicable.
    pub fn can_zip(&self) -> bool {
        self.domain_is_wrapping() && self.range_is_wrapping()
    }

    /// Extracts the domain of a dynamic map space.
    pub fn domain(self) -> Self {
        assert!(self.is_map(), "domain requires a map space");
        let data = self.handle.get();
        let SpaceKind::Map { domain, .. } = &data.kind else {
            unreachable!()
        };
        Self::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Set(domain.clone()),
        )
    }

    /// Extracts the range of a dynamic map space.
    pub fn range(self) -> Self {
        assert!(self.is_map(), "range requires a map space");
        let data = self.handle.get();
        let SpaceKind::Map { range, .. } = &data.kind else {
            unreachable!()
        };
        Self::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Set(range.clone()),
        )
    }

    /// Reverses the endpoints of a dynamic map space.
    pub fn reverse(self) -> Self {
        assert!(self.is_map(), "reverse requires a map space");
        let data = self.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        Self::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: range.clone(),
                range: domain.clone(),
            },
        )
    }

    /// Wraps a dynamic map space as the tuple of a set space.
    pub fn wrap(self) -> Self {
        assert!(self.is_map(), "wrap requires a map space");
        let data = self.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        Self::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Set(TupleData::pair(domain.clone(), range.clone())),
        )
    }

    /// Unwraps a dynamic set space whose tuple contains a map space.
    pub fn unwrap(self) -> Self {
        assert!(self.is_wrapping(), "unwrap requires a wrapping set space");
        let data = self.handle.get();
        let SpaceKind::Set(tuple) = &data.kind else {
            unreachable!()
        };
        let (domain, range) = tuple
            .split_pair()
            .expect("wrapping predicate must imply a nested tuple");
        Self::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map { domain, range },
        )
    }

    /// Swaps the two factors of a dynamic wrapped set tuple.
    pub fn wrapped_reverse(self) -> Self {
        self.unwrap().reverse().wrap()
    }

    /// Swaps the two factors of a dynamic wrapped map domain.
    pub fn domain_reverse(mut self) -> Self {
        assert!(
            self.domain_is_wrapping(),
            "domain_reverse requires a wrapped domain"
        );
        let domain = self.tuple_mut(SpaceTuple::In);
        let (left, right) = domain
            .split_pair()
            .expect("wrapping predicate must imply a nested tuple");
        *domain = TupleData::pair(right, left);
        self
    }

    /// Swaps the two factors of a dynamic wrapped map range.
    pub fn range_reverse(mut self) -> Self {
        assert!(
            self.range_is_wrapping(),
            "range_reverse requires a wrapped range"
        );
        let range = self.tuple_mut(SpaceTuple::Out);
        let (left, right) = range
            .split_pair()
            .expect("wrapping predicate must imply a nested tuple");
        *range = TupleData::pair(right, left);
        self
    }

    pub(crate) fn tuple_is_nested(&self, tuple: SpaceTuple) -> bool {
        self.tuple(tuple).nested.is_some()
    }

    pub(crate) fn dim_is_named_or_nested(&self, dim: SpaceDim) -> bool {
        match dim {
            SpaceDim::Param => false,
            SpaceDim::Set if self.is_set() => {
                let tuple = self.tuple(SpaceTuple::Set);
                tuple.id.is_some() || tuple.nested.is_some()
            }
            SpaceDim::In if self.is_map() => {
                let tuple = self.tuple(SpaceTuple::In);
                tuple.id.is_some() || tuple.nested.is_some()
            }
            SpaceDim::Out if self.is_map() => {
                let tuple = self.tuple(SpaceTuple::Out);
                tuple.id.is_some() || tuple.nested.is_some()
            }
            _ => {
                let _ = self.dim(dim);
                unreachable!()
            }
        }
    }

    pub(crate) fn tuple_pair_matches<A: TupleSpec, B: TupleSpec>(&self, tuple: SpaceTuple) -> bool {
        let Some((domain, range)) = self.tuple(tuple).split_pair() else {
            return false;
        };
        let domain_space = self.space_for_tuple(domain);
        let range_space = self.space_for_tuple(range);
        A::matches(&domain_space, SpaceTuple::Set) && B::matches(&range_space, SpaceTuple::Set)
    }

    pub(crate) fn tuple_description(&self, tuple: SpaceTuple) -> String {
        let data = self.tuple(tuple);
        let identity = data
            .id
            .as_ref()
            .and_then(Id::name)
            .map_or_else(|| String::from("anonymous"), |name| format!("named {name}"));
        let shape = if data.nested.is_some() {
            "wrapped"
        } else {
            "flat"
        };
        format!("{identity} {shape} tuple of arity {}", data.arity())
    }

    pub(crate) fn parameter_ids(&self) -> &[Option<Id>] {
        &self.handle.get().params
    }

    pub(crate) fn replace_parameters(mut self, params: Vec<Option<Id>>) -> Self {
        self.handle.make_mut().params = params;
        self
    }

    pub(crate) fn same_allocation(&self, other: &Self) -> bool {
        self.handle.ptr_eq(&other.handle)
    }

    pub(crate) fn structural_cmp(&self, other: &Self) -> Ordering {
        if self.same_allocation(other) {
            return Ordering::Equal;
        }
        self.handle
            .get()
            .params
            .len()
            .cmp(&other.handle.get().params.len())
            .then_with(|| compare_optional_tuple(self.input_tuple(), other.input_tuple()))
            .then_with(|| {
                compare_optional_tuple(self.output_tuple_data(), other.output_tuple_data())
            })
            .then_with(|| compare_ids(&self.handle.get().params, &other.handle.get().params))
    }

    fn input_tuple(&self) -> Option<&TupleData> {
        match &self.handle.get().kind {
            SpaceKind::Map { domain, .. } => Some(domain),
            SpaceKind::Params | SpaceKind::Set(_) => None,
        }
    }

    fn output_tuple_data(&self) -> Option<&TupleData> {
        match &self.handle.get().kind {
            SpaceKind::Set(tuple) => Some(tuple),
            SpaceKind::Map { range, .. } => Some(range),
            SpaceKind::Params => None,
        }
    }

    fn tuple(&self, tuple: SpaceTuple) -> &TupleData {
        match (&self.handle.get().kind, tuple) {
            (SpaceKind::Set(data), SpaceTuple::Set) => data,
            (SpaceKind::Map { domain, .. }, SpaceTuple::In) => domain,
            (SpaceKind::Map { range, .. }, SpaceTuple::Out) => range,
            (SpaceKind::Params, _) => panic!("parameter spaces have no tuple"),
            (SpaceKind::Set(_), _) => panic!("tuple selector is not valid for a set space"),
            (SpaceKind::Map { .. }, _) => panic!("tuple selector is not valid for a map space"),
        }
    }

    fn tuple_mut(&mut self, tuple: SpaceTuple) -> &mut TupleData {
        match (&mut self.handle.make_mut().kind, tuple) {
            (SpaceKind::Set(data), SpaceTuple::Set) => data,
            (SpaceKind::Map { domain, .. }, SpaceTuple::In) => domain,
            (SpaceKind::Map { range, .. }, SpaceTuple::Out) => range,
            (SpaceKind::Params, _) => panic!("parameter spaces have no tuple"),
            (SpaceKind::Set(_), _) => panic!("tuple selector is not valid for a set space"),
            (SpaceKind::Map { .. }, _) => panic!("tuple selector is not valid for a map space"),
        }
    }

    fn dim_slice(&self, dim: SpaceDim) -> &[Option<Id>] {
        let data = self.handle.get();
        match (&data.kind, dim) {
            (_, SpaceDim::Param) => &data.params,
            (SpaceKind::Set(tuple), SpaceDim::Set) => &tuple.dims,
            (SpaceKind::Map { domain, .. }, SpaceDim::In) => &domain.dims,
            (SpaceKind::Map { range, .. }, SpaceDim::Out) => &range.dims,
            (SpaceKind::Params, _) => panic!("tuple dimensions require a set or map space"),
            (SpaceKind::Set(_), _) => panic!("dimension selector is not valid for a set space"),
            (SpaceKind::Map { .. }, _) => panic!("dimension selector is not valid for a map space"),
        }
    }

    fn dim_slice_mut(&mut self, dim: SpaceDim) -> &mut Vec<Option<Id>> {
        if matches!(self.handle.get().kind, SpaceKind::Params) {
            match dim {
                SpaceDim::Param => {}
                SpaceDim::Set => {
                    self.handle.make_mut().kind = SpaceKind::Set(TupleData::anonymous(0));
                }
                SpaceDim::In | SpaceDim::Out => {
                    self.handle.make_mut().kind = SpaceKind::Map {
                        domain: TupleData::anonymous(0),
                        range: TupleData::anonymous(0),
                    };
                }
            }
        }
        let data = self.handle.make_mut();
        match (&mut data.kind, dim) {
            (_, SpaceDim::Param) => &mut data.params,
            (SpaceKind::Set(tuple), SpaceDim::Set) => &mut tuple.dims,
            (SpaceKind::Map { domain, .. }, SpaceDim::In) => &mut domain.dims,
            (SpaceKind::Map { range, .. }, SpaceDim::Out) => &mut range.dims,
            (SpaceKind::Params, _) => unreachable!(),
            (SpaceKind::Set(_), _) => panic!("dimension selector is not valid for a set space"),
            (SpaceKind::Map { .. }, SpaceDim::Set) => {
                panic!("set dimensions are not valid for a map space")
            }
        }
    }

    fn prepare_dim_mutation(&mut self, dim: SpaceDim) {
        match dim {
            SpaceDim::Param => {}
            SpaceDim::Set if self.is_set() => {
                if self.tuple(SpaceTuple::Set).id.is_some()
                    || self.tuple(SpaceTuple::Set).nested.is_some()
                {
                    self.tuple_mut(SpaceTuple::Set).reset_shape();
                }
            }
            SpaceDim::In if self.is_map() => {
                if self.tuple(SpaceTuple::In).id.is_some()
                    || self.tuple(SpaceTuple::In).nested.is_some()
                {
                    self.tuple_mut(SpaceTuple::In).reset_shape();
                }
            }
            SpaceDim::Out if self.is_map() => {
                if self.tuple(SpaceTuple::Out).id.is_some()
                    || self.tuple(SpaceTuple::Out).nested.is_some()
                {
                    self.tuple_mut(SpaceTuple::Out).reset_shape();
                }
            }
            SpaceDim::Set | SpaceDim::In | SpaceDim::Out if self.is_params() => {}
            _ => {
                let _ = self.dim(dim);
            }
        }
    }

    fn input_tuple_for_comparison(&self) -> ComparedTuple<'_> {
        match &self.handle.get().kind {
            SpaceKind::Params | SpaceKind::Set(_) => ComparedTuple::Sentinel,
            SpaceKind::Map { domain, .. } => ComparedTuple::Actual(domain),
        }
    }

    fn output_tuple_for_comparison(&self) -> ComparedTuple<'_> {
        match &self.handle.get().kind {
            SpaceKind::Params => ComparedTuple::Sentinel,
            SpaceKind::Set(tuple) => ComparedTuple::Actual(tuple),
            SpaceKind::Map { range, .. } => ComparedTuple::Actual(range),
        }
    }

    fn space_for_tuple(&self, tuple: TupleData) -> Self {
        Self::new(
            self.ctx(),
            self.handle.get().params.clone(),
            SpaceKind::Set(tuple),
        )
    }

    fn aligned_binary(left: Self, right: Self) -> (Self, Self) {
        assert!(
            left.ctx().same_context(right.ctx()),
            "spaces belong to different Contexts"
        );
        if left.has_equal_params(&right) {
            return (left, right);
        }
        let left = left.align_params(&right);
        let right = right.align_params(&left);
        (left, right)
    }
}

fn compare_optional_id(left: Option<&Id>, right: Option<&Id>) -> Ordering {
    match (left, right) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(left), Some(right)) => left.structural_cmp(right),
    }
}

fn compare_ids(left: &[Option<Id>], right: &[Option<Id>]) -> Ordering {
    left.iter()
        .zip(right)
        .map(|(left, right)| compare_optional_id(left.as_ref(), right.as_ref()))
        .find(|ordering| *ordering != Ordering::Equal)
        .unwrap_or_else(|| left.len().cmp(&right.len()))
}

fn compare_optional_tuple(left: Option<&TupleData>, right: Option<&TupleData>) -> Ordering {
    let left_arity = left.map_or(0, TupleData::arity);
    let right_arity = right.map_or(0, TupleData::arity);
    left_arity
        .cmp(&right_arity)
        .then_with(|| {
            compare_optional_id(
                left.and_then(|tuple| tuple.id.as_ref()),
                right.and_then(|tuple| tuple.id.as_ref()),
            )
        })
        .then_with(|| {
            match (
                left.and_then(|tuple| tuple.nested.as_deref()),
                right.and_then(|tuple| tuple.nested.as_deref()),
            ) {
                (None, None) => Ordering::Equal,
                (None, Some(_)) => Ordering::Greater,
                (Some(_), None) => Ordering::Less,
                (Some(left), Some(right)) => compare_nested_map(left, right),
            }
        })
}

fn compare_nested_map(left: &NestedMap, right: &NestedMap) -> Ordering {
    compare_optional_tuple(Some(&left.domain), Some(&right.domain))
        .then_with(|| compare_optional_tuple(Some(&left.range), Some(&right.range)))
}

impl Clone for Space {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl PartialEq for Space {
    fn eq(&self, other: &Self) -> bool {
        self.has_equal_params(other) && self.has_equal_tuples(other)
    }
}

impl Eq for Space {}

impl DefaultFormat for Space {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        write_space(self, sink)
    }
}

impl fmt::Display for Space {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl fmt::Debug for Space {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Space(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

impl Parse for Space {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        private::syntax::parse_complete(text, "space", |parser| parse_space(ctx, parser))
    }
}

impl<S: TupleSpec> SetSpace<S> {
    pub(crate) fn from_valid_space(space: Space) -> Self {
        assert!(space.is_set(), "checked SetSpace must contain a set space");
        assert!(
            S::matches(&space, SpaceTuple::Set),
            "checked SetSpace does not satisfy its tuple descriptor"
        );
        Self {
            space,
            invariant: PhantomData,
        }
    }

    /// Erases the compile-time tuple descriptor without cloning the space.
    pub fn erase(self) -> SetSpace<Dyn> {
        SetSpace::from_valid_space(self.space)
    }

    pub(crate) fn as_space(&self) -> &Space {
        &self.space
    }

    pub(crate) fn into_space(self) -> Space {
        self.space
    }
}

impl<S: TupleSchema> SetSpace<Exact<S>> {
    /// Widens an exact tuple schema to its semantic role.
    pub fn widen_roles(self) -> SetSpace<Role<S::Role>> {
        SetSpace::from_valid_space(self.space)
    }
}

impl<R: 'static> SetSpace<Role<R>> {
    /// Checks and records a statically known tuple arity.
    pub fn try_fix_arity<const N: usize>(self) -> Result<SetSpace<Fixed<R, N>>, TupleMismatch> {
        if self.space.tuple_dim(SpaceTuple::Set) == N {
            Ok(SetSpace::from_valid_space(self.space))
        } else {
            Err(TupleMismatch::new(
                format!("role {} with arity {N}", std::any::type_name::<R>()),
                self.space.tuple_description(SpaceTuple::Set),
            ))
        }
    }
}

impl SetSpace<Dyn> {
    /// Creates an anonymous set-space witness.
    pub fn anonymous(ctx: &Context, n_params: usize, n_set: usize) -> SetSpace<Dyn> {
        SetSpace::from_valid_space(Space::new(
            ctx,
            vec![None; n_params],
            SpaceKind::Set(TupleData::anonymous(n_set)),
        ))
    }

    /// Checks and records an exact nominal tuple schema.
    pub fn try_exact<S: TupleSchema>(self) -> Result<SetSpace<Exact<S>>, TupleMismatch> {
        if S::matches(&self.space, SpaceTuple::Set) {
            Ok(SetSpace::from_valid_space(self.space))
        } else {
            Err(TupleMismatch::new(
                format!("exact schema {}", std::any::type_name::<S>()),
                self.space.tuple_description(SpaceTuple::Set),
            ))
        }
    }

    /// Records an application-defined tuple role.
    pub fn assume_role<R: 'static>(self) -> SetSpace<Role<R>> {
        SetSpace::from_valid_space(self.space)
    }
}

impl<A: TupleSpec> SetSpace<A> {
    pub(crate) fn flatten_tuple(mut self) -> SetSpace<Anonymous> {
        self.space.tuple_mut(SpaceTuple::Set).reset_shape();
        SetSpace::from_valid_space(self.space)
    }

    /// Forms the Cartesian product of two set spaces.
    pub fn product<C: TupleSpec>(self, other: SetSpace<C>) -> SetSpace<Pair<A, C>> {
        let (left, right) = Space::aligned_binary(self.space, other.space);
        let left_data = left.handle.get();
        let right_data = right.handle.get();
        let (SpaceKind::Set(left_tuple), SpaceKind::Set(right_tuple)) =
            (&left_data.kind, &right_data.kind)
        else {
            unreachable!()
        };
        SetSpace::from_valid_space(Space::new(
            &left_data.context,
            left_data.params.clone(),
            SpaceKind::Set(TupleData::pair(left_tuple.clone(), right_tuple.clone())),
        ))
    }
}

impl<A: TupleSpec, B: TupleSpec> SetSpace<Pair<A, B>> {
    /// Selects the first factor of a wrapped set tuple.
    pub fn factor_domain(self) -> SetSpace<A> {
        let (domain, _) = self
            .space
            .tuple(SpaceTuple::Set)
            .split_pair()
            .expect("Pair descriptor requires a wrapped set tuple");
        SetSpace::from_valid_space(self.space.space_for_tuple(domain))
    }

    /// Selects the second factor of a wrapped set tuple.
    pub fn factor_range(self) -> SetSpace<B> {
        let (_, range) = self
            .space
            .tuple(SpaceTuple::Set)
            .split_pair()
            .expect("Pair descriptor requires a wrapped set tuple");
        SetSpace::from_valid_space(self.space.space_for_tuple(range))
    }

    /// Converts a wrapped set tuple into a map space.
    pub fn unwrap(self) -> MapSpace<A, B> {
        let data = self.space.handle.get();
        let SpaceKind::Set(tuple) = &data.kind else {
            unreachable!()
        };
        let (domain, range) = tuple
            .split_pair()
            .expect("Pair descriptor requires a wrapped set tuple");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map { domain, range },
        ))
    }

    /// Reverses the two factors of a wrapped set tuple.
    pub fn wrapped_reverse(self) -> SetSpace<Pair<B, A>> {
        self.unwrap().reverse().wrap()
    }
}

impl<S: TupleSpec> Clone for SetSpace<S> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            invariant: PhantomData,
        }
    }
}

impl<S: TupleSpec> PartialEq for SetSpace<S> {
    fn eq(&self, other: &Self) -> bool {
        self.space == other.space
    }
}

impl<S: TupleSpec> Eq for SetSpace<S> {}

impl<S: TupleSpec> fmt::Display for SetSpace<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.space, formatter)
    }
}

impl<S: TupleSpec> fmt::Debug for SetSpace<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("SetSpace(")?;
        fmt::Display::fmt(&self.space, formatter)?;
        formatter.write_str(")")
    }
}

impl<D: TupleSpec, R: TupleSpec> MapSpace<D, R> {
    pub(crate) fn from_valid_space(space: Space) -> Self {
        assert!(space.is_map(), "checked MapSpace must contain a map space");
        assert!(
            D::matches(&space, SpaceTuple::In) && R::matches(&space, SpaceTuple::Out),
            "checked MapSpace does not satisfy its tuple descriptors"
        );
        Self {
            space,
            invariant: PhantomData,
        }
    }

    /// Erases both compile-time endpoint descriptors without cloning the space.
    pub fn erase(self) -> MapSpace<Dyn, Dyn> {
        MapSpace::from_valid_space(self.space)
    }

    /// Extracts the domain as a checked set space.
    pub fn domain(self) -> SetSpace<D> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, .. } = &data.kind else {
            unreachable!()
        };
        SetSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Set(domain.clone()),
        ))
    }

    /// Extracts the range as a checked set space.
    pub fn range(self) -> SetSpace<R> {
        let data = self.space.handle.get();
        let SpaceKind::Map { range, .. } = &data.kind else {
            unreachable!()
        };
        SetSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Set(range.clone()),
        ))
    }

    /// Reverses the map endpoints.
    pub fn reverse(self) -> MapSpace<R, D> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: range.clone(),
                range: domain.clone(),
            },
        ))
    }

    /// Wraps this map as the sole tuple of a set space.
    pub fn wrap(self) -> SetSpace<Pair<D, R>> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        SetSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Set(TupleData::pair(domain.clone(), range.clone())),
        ))
    }

    /// Flattens a wrapped domain and erases its descriptor.
    pub fn flatten_domain(mut self) -> MapSpace<Dyn, R> {
        let domain = self.space.tuple_mut(SpaceTuple::In);
        if domain.nested.is_some() {
            domain.reset_shape();
        }
        MapSpace::from_valid_space(self.space)
    }

    /// Flattens a wrapped range and erases its descriptor.
    pub fn flatten_range(mut self) -> MapSpace<D, Dyn> {
        let range = self.space.tuple_mut(SpaceTuple::Out);
        if range.nested.is_some() {
            range.reset_shape();
        }
        MapSpace::from_valid_space(self.space)
    }

    /// Joins `A -> B` and `B -> C` into `A -> C`.
    pub fn join<C: TupleSpec>(self, right: MapSpace<R, C>) -> MapSpace<D, C> {
        let (left, right) = Space::aligned_binary(self.space, right.space);
        assert!(
            left.tuple_is_equal(SpaceTuple::Out, &right, SpaceTuple::In),
            "joined map spaces have incompatible middle tuples"
        );
        let left_data = left.handle.get();
        let right_data = right.handle.get();
        let (SpaceKind::Map { domain, .. }, SpaceKind::Map { range, .. }) =
            (&left_data.kind, &right_data.kind)
        else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &left_data.context,
            left_data.params.clone(),
            SpaceKind::Map {
                domain: domain.clone(),
                range: range.clone(),
            },
        ))
    }

    /// Forms the Cartesian product of two map spaces.
    pub fn product<C: TupleSpec, E: TupleSpec>(
        self,
        other: MapSpace<C, E>,
    ) -> MapSpace<Pair<D, C>, Pair<R, E>> {
        let (left, right) = Space::aligned_binary(self.space, other.space);
        let left_data = left.handle.get();
        let right_data = right.handle.get();
        let (
            SpaceKind::Map {
                domain: left_domain,
                range: left_range,
            },
            SpaceKind::Map {
                domain: right_domain,
                range: right_range,
            },
        ) = (&left_data.kind, &right_data.kind)
        else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &left_data.context,
            left_data.params.clone(),
            SpaceKind::Map {
                domain: TupleData::pair(left_domain.clone(), right_domain.clone()),
                range: TupleData::pair(left_range.clone(), right_range.clone()),
            },
        ))
    }

    /// Builds a map space from checked domain and range witnesses.
    pub fn from_domain_and_range(domain: SetSpace<D>, range: SetSpace<R>) -> MapSpace<D, R> {
        let (domain, range) = Space::aligned_binary(domain.space, range.space);
        let domain_data = domain.handle.get();
        let range_data = range.handle.get();
        let (SpaceKind::Set(domain_tuple), SpaceKind::Set(range_tuple)) =
            (&domain_data.kind, &range_data.kind)
        else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &domain_data.context,
            domain_data.params.clone(),
            SpaceKind::Map {
                domain: domain_tuple.clone(),
                range: range_tuple.clone(),
            },
        ))
    }

    pub(crate) fn as_space(&self) -> &Space {
        &self.space
    }

    pub(crate) fn into_space(self) -> Space {
        self.space
    }
}

impl<S: TupleSpec> MapSpace<S, S> {
    /// Creates an endomorphism space from one set space.
    pub fn from_set(space: SetSpace<S>) -> Self {
        let data = space.space.handle.get();
        let SpaceKind::Set(tuple) = &data.kind else {
            unreachable!()
        };
        Self::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: tuple.clone(),
                range: tuple.clone(),
            },
        ))
    }
}

impl<D: TupleSchema, R: TupleSchema> MapSpace<Exact<D>, Exact<R>> {
    /// Widens both exact endpoint schemas to their semantic roles.
    pub fn widen_roles(self) -> MapSpace<Role<D::Role>, Role<R::Role>> {
        MapSpace::from_valid_space(self.space)
    }
}

impl<D: 'static, R: 'static> MapSpace<Role<D>, Role<R>> {
    /// Checks and records statically known domain and range arities.
    pub fn try_fix_arities<const ND: usize, const NR: usize>(
        self,
    ) -> Result<MapSpace<Fixed<D, ND>, Fixed<R, NR>>, TupleMismatch> {
        if self.space.tuple_dim(SpaceTuple::In) != ND {
            return Err(TupleMismatch::new(
                format!("domain role {} with arity {ND}", std::any::type_name::<D>()),
                self.space.tuple_description(SpaceTuple::In),
            ));
        }
        if self.space.tuple_dim(SpaceTuple::Out) != NR {
            return Err(TupleMismatch::new(
                format!("range role {} with arity {NR}", std::any::type_name::<R>()),
                self.space.tuple_description(SpaceTuple::Out),
            ));
        }
        Ok(MapSpace::from_valid_space(self.space))
    }
}

impl MapSpace<Dyn, Dyn> {
    /// Creates an anonymous map-space witness.
    pub fn anonymous(
        ctx: &Context,
        n_params: usize,
        n_domain: usize,
        n_range: usize,
    ) -> MapSpace<Dyn, Dyn> {
        MapSpace::from_valid_space(Space::new(
            ctx,
            vec![None; n_params],
            SpaceKind::Map {
                domain: TupleData::anonymous(n_domain),
                range: TupleData::anonymous(n_range),
            },
        ))
    }

    /// Checks and records exact nominal endpoint schemas.
    pub fn try_exact<D: TupleSchema, R: TupleSchema>(
        self,
    ) -> Result<MapSpace<Exact<D>, Exact<R>>, TupleMismatch> {
        if !D::matches(&self.space, SpaceTuple::In) {
            return Err(TupleMismatch::new(
                format!("domain exact schema {}", std::any::type_name::<D>()),
                self.space.tuple_description(SpaceTuple::In),
            ));
        }
        if !R::matches(&self.space, SpaceTuple::Out) {
            return Err(TupleMismatch::new(
                format!("range exact schema {}", std::any::type_name::<R>()),
                self.space.tuple_description(SpaceTuple::Out),
            ));
        }
        Ok(MapSpace::from_valid_space(self.space))
    }

    /// Records application-defined semantic roles for both endpoints.
    pub fn assume_roles<D: 'static, R: 'static>(self) -> MapSpace<Role<D>, Role<R>> {
        MapSpace::from_valid_space(self.space)
    }
}

impl<D: TupleSpec> MapSpace<D, Anonymous> {
    /// Creates `D -> Anonymous` from a set-space domain.
    pub fn from_domain(space: SetSpace<D>) -> Self {
        let data = space.space.handle.get();
        let SpaceKind::Set(domain) = &data.kind else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: domain.clone(),
                range: TupleData::anonymous(0),
            },
        ))
    }
}

impl<R: TupleSpec> MapSpace<Anonymous, R> {
    /// Creates `Anonymous -> R` from a set-space range.
    pub fn from_range(space: SetSpace<R>) -> Self {
        let data = space.space.handle.get();
        let SpaceKind::Set(range) = &data.kind else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: TupleData::anonymous(0),
                range: range.clone(),
            },
        ))
    }
}

impl<A: TupleSpec, R: TupleSpec> MapSpace<A, R> {
    /// Products two domains that share the same range.
    pub fn domain_product<B: TupleSpec>(self, other: MapSpace<B, R>) -> MapSpace<Pair<A, B>, R> {
        let (left, right) = Space::aligned_binary(self.space, other.space);
        assert!(
            left.tuple_is_equal(SpaceTuple::Out, &right, SpaceTuple::Out),
            "domain product requires equal ranges"
        );
        let left_data = left.handle.get();
        let right_data = right.handle.get();
        let (
            SpaceKind::Map {
                domain: left_domain,
                range,
            },
            SpaceKind::Map {
                domain: right_domain,
                ..
            },
        ) = (&left_data.kind, &right_data.kind)
        else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &left_data.context,
            left_data.params.clone(),
            SpaceKind::Map {
                domain: TupleData::pair(left_domain.clone(), right_domain.clone()),
                range: range.clone(),
            },
        ))
    }
}

impl<D: TupleSpec, A: TupleSpec> MapSpace<D, A> {
    /// Products two ranges that share the same domain.
    pub fn range_product<B: TupleSpec>(self, other: MapSpace<D, B>) -> MapSpace<D, Pair<A, B>> {
        let (left, right) = Space::aligned_binary(self.space, other.space);
        assert!(
            left.tuple_is_equal(SpaceTuple::In, &right, SpaceTuple::In),
            "range product requires equal domains"
        );
        let left_data = left.handle.get();
        let right_data = right.handle.get();
        let (
            SpaceKind::Map {
                domain,
                range: left_range,
            },
            SpaceKind::Map {
                range: right_range, ..
            },
        ) = (&left_data.kind, &right_data.kind)
        else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &left_data.context,
            left_data.params.clone(),
            SpaceKind::Map {
                domain: domain.clone(),
                range: TupleData::pair(left_range.clone(), right_range.clone()),
            },
        ))
    }
}

impl<A: TupleSpec, B: TupleSpec, R: TupleSpec> MapSpace<Pair<A, B>, R> {
    /// Selects the first factor of a wrapped domain.
    pub fn domain_factor_domain(self) -> MapSpace<A, R> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (selected, _) = domain
            .split_pair()
            .expect("Pair descriptor requires a wrapped domain");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: selected,
                range: range.clone(),
            },
        ))
    }

    /// Selects the second factor of a wrapped domain.
    pub fn domain_factor_range(self) -> MapSpace<B, R> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (_, selected) = domain
            .split_pair()
            .expect("Pair descriptor requires a wrapped domain");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: selected,
                range: range.clone(),
            },
        ))
    }

    /// Swaps the two factors of a wrapped domain.
    pub fn domain_reverse(self) -> MapSpace<Pair<B, A>, R> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (left, right) = domain
            .split_pair()
            .expect("Pair descriptor requires a wrapped domain");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: TupleData::pair(right, left),
                range: range.clone(),
            },
        ))
    }

    /// Extracts the first factor of a wrapped domain as a set space.
    pub fn domain_wrapped_domain(self) -> SetSpace<A> {
        self.domain_factor_domain().domain()
    }

    /// Extracts the second factor of a wrapped domain as a set space.
    pub fn domain_wrapped_range(self) -> SetSpace<B> {
        self.domain_factor_range().domain()
    }

    /// Curries `(A -> B) -> R` into `A -> (B -> R)`.
    pub fn curry(self) -> MapSpace<A, Pair<B, R>> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (left, right) = domain
            .split_pair()
            .expect("Pair descriptor requires a wrapped domain");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: left,
                range: TupleData::pair(right, range.clone()),
            },
        ))
    }
}

impl<D: TupleSpec, A: TupleSpec, B: TupleSpec> MapSpace<D, Pair<A, B>> {
    /// Selects the first factor of a wrapped range.
    pub fn range_factor_domain(self) -> MapSpace<D, A> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (selected, _) = range
            .split_pair()
            .expect("Pair descriptor requires a wrapped range");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: domain.clone(),
                range: selected,
            },
        ))
    }

    /// Selects the second factor of a wrapped range.
    pub fn range_factor_range(self) -> MapSpace<D, B> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (_, selected) = range
            .split_pair()
            .expect("Pair descriptor requires a wrapped range");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: domain.clone(),
                range: selected,
            },
        ))
    }

    /// Swaps the two factors of a wrapped range.
    pub fn range_reverse(self) -> MapSpace<D, Pair<B, A>> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (left, right) = range
            .split_pair()
            .expect("Pair descriptor requires a wrapped range");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: domain.clone(),
                range: TupleData::pair(right, left),
            },
        ))
    }

    /// Extracts the first factor of a wrapped range as a set space.
    pub fn range_wrapped_domain(self) -> SetSpace<A> {
        self.range_factor_domain().range()
    }

    /// Extracts the second factor of a wrapped range as a set space.
    pub fn range_wrapped_range(self) -> SetSpace<B> {
        self.range_factor_range().range()
    }

    /// Uncurries `D -> (A -> B)` into `(D -> A) -> B`.
    pub fn uncurry(self) -> MapSpace<Pair<D, A>, B> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (left, right) = range
            .split_pair()
            .expect("Pair descriptor requires a wrapped range");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: TupleData::pair(domain.clone(), left),
                range: right,
            },
        ))
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec, D: TupleSpec> MapSpace<Pair<A, B>, Pair<C, D>> {
    /// Selects the first factor on both endpoints.
    pub fn factor_domain(self) -> MapSpace<A, C> {
        self.domain_factor_domain().range_factor_domain()
    }

    /// Selects the second factor on both endpoints.
    pub fn factor_range(self) -> MapSpace<B, D> {
        self.domain_factor_range().range_factor_range()
    }

    /// Zips `(A -> B) -> (C -> D)` into `(A -> C) -> (B -> D)`.
    pub fn zip(self) -> MapSpace<Pair<A, C>, Pair<B, D>> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (a, b) = domain
            .split_pair()
            .expect("Pair descriptor requires a wrapped domain");
        let (c, d) = range
            .split_pair()
            .expect("Pair descriptor requires a wrapped range");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: TupleData::pair(a, c),
                range: TupleData::pair(b, d),
            },
        ))
    }
}

impl<A: TupleSpec, B: TupleSpec, C: TupleSpec, D: TupleSpec> MapSpace<A, Pair<Pair<B, C>, D>> {
    /// Curries a wrapped map inside the range.
    pub fn range_curry(self) -> MapSpace<A, Pair<B, Pair<C, D>>> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        let (inner, d) = range
            .split_pair()
            .expect("Pair descriptor requires a wrapped range");
        let (b, c) = inner
            .split_pair()
            .expect("nested Pair descriptor requires a wrapped domain");
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: domain.clone(),
                range: TupleData::pair(b, TupleData::pair(c, d)),
            },
        ))
    }
}

impl<D: TupleSpec, R: TupleSpec> MapSpace<D, R> {
    /// Constructs the map from a set-space domain.
    pub fn domain_map(self) -> MapSpace<Pair<D, R>, D> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: TupleData::pair(domain.clone(), range.clone()),
                range: domain.clone(),
            },
        ))
    }

    /// Constructs the map to a set-space range.
    pub fn range_map(self) -> MapSpace<Pair<D, R>, R> {
        let data = self.space.handle.get();
        let SpaceKind::Map { domain, range } = &data.kind else {
            unreachable!()
        };
        MapSpace::from_valid_space(Space::new(
            &data.context,
            data.params.clone(),
            SpaceKind::Map {
                domain: TupleData::pair(domain.clone(), range.clone()),
                range: range.clone(),
            },
        ))
    }
}

impl<D: TupleSpec, R: TupleSpec> Clone for MapSpace<D, R> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            invariant: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> PartialEq for MapSpace<D, R> {
    fn eq(&self, other: &Self) -> bool {
        self.space == other.space
    }
}

impl<D: TupleSpec, R: TupleSpec> Eq for MapSpace<D, R> {}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for MapSpace<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.space, formatter)
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for MapSpace<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("MapSpace(")?;
        fmt::Display::fmt(&self.space, formatter)?;
        formatter.write_str(")")
    }
}

fn normalize_range(range: impl RangeBounds<usize>, len: usize) -> std::ops::Range<usize> {
    let normalized = range_bounds(range, len);
    assert!(normalized.end <= len, "dimension range is out of bounds");
    normalized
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

fn comparison_tuple_eq(left: ComparedTuple<'_>, right: ComparedTuple<'_>) -> bool {
    match (left, right) {
        (ComparedTuple::Actual(left), ComparedTuple::Actual(right)) => left.structural_eq(right),
        (ComparedTuple::Sentinel, ComparedTuple::Sentinel) => true,
        _ => false,
    }
}

fn parse_space(ctx: &Context, parser: &mut Parser<'_>) -> Result<Space, ParseError> {
    let mut names = HashSet::new();
    let params = if parser.peek()?.kind == TokenKind::Symbol(Symbol::LeftBrace) {
        Vec::new()
    } else {
        let tuple = parse_tuple(ctx, parser, &mut names)?;
        parser.expect_symbol(Symbol::Arrow)?;
        if tuple.id.is_some() || tuple.nested.is_some() {
            let token = parser.peek()?;
            return Err(parser.error(
                crate::ParseErrorKind::UnexpectedToken {
                    expected: String::from("a flat unnamed parameter tuple"),
                    found: String::from("a named or wrapped tuple"),
                },
                token.span,
            ));
        }
        tuple.dims
    };
    parser.expect_symbol(Symbol::LeftBrace)?;
    if parser.eat(Symbol::Colon)? {
        parser.expect_symbol(Symbol::RightBrace)?;
        return Ok(Space::new(ctx, params, SpaceKind::Params));
    }
    let first = parse_tuple(ctx, parser, &mut names)?;
    let kind = if parser.eat(Symbol::Arrow)? {
        let second = parse_tuple(ctx, parser, &mut names)?;
        SpaceKind::Map {
            domain: first,
            range: second,
        }
    } else {
        SpaceKind::Set(first)
    };
    parser.expect_symbol(Symbol::RightBrace)?;
    Ok(Space::new(ctx, params, kind))
}

pub(crate) struct RelationParseHeader {
    params: Vec<Option<Id>>,
}

pub(crate) fn parse_relation_open(
    ctx: &Context,
    parser: &mut Parser<'_>,
) -> Result<RelationParseHeader, ParseError> {
    let mut names = HashSet::new();
    let params = if parser.peek()?.kind == TokenKind::Symbol(Symbol::LeftBrace) {
        Vec::new()
    } else {
        let tuple = parse_tuple(ctx, parser, &mut names)?;
        parser.expect_symbol(Symbol::Arrow)?;
        if tuple.id.is_some() || tuple.nested.is_some() {
            let token = parser.peek()?;
            return Err(parser.error(
                crate::ParseErrorKind::UnexpectedToken {
                    expected: String::from("a flat unnamed parameter tuple"),
                    found: String::from("a named or wrapped tuple"),
                },
                token.span,
            ));
        }
        tuple.dims
    };
    parser.expect_symbol(Symbol::LeftBrace)?;
    Ok(RelationParseHeader { params })
}

pub(crate) fn parse_relation_piece_space(
    ctx: &Context,
    parser: &mut Parser<'_>,
    header: &RelationParseHeader,
) -> Result<Space, ParseError> {
    let mut names = header
        .params
        .iter()
        .filter_map(|id| id.as_ref().and_then(Id::name).map(str::to_owned))
        .collect::<HashSet<_>>();
    let first = parse_tuple(ctx, parser, &mut names)?;
    let kind = if parser.eat(Symbol::Arrow)? {
        let second = parse_tuple(ctx, parser, &mut names)?;
        SpaceKind::Map {
            domain: first,
            range: second,
        }
    } else {
        SpaceKind::Set(first)
    };
    Ok(Space::new(ctx, header.params.clone(), kind))
}

pub(crate) fn parse_aff_domain_space(
    ctx: &Context,
    parser: &mut Parser<'_>,
) -> Result<Space, ParseError> {
    let header = parse_relation_open(ctx, parser)?;
    let mut names = header
        .params
        .iter()
        .filter_map(|id| id.as_ref().and_then(Id::name).map(str::to_owned))
        .collect::<HashSet<_>>();
    let domain = parse_tuple(ctx, parser, &mut names)?;
    parser.expect_symbol(Symbol::Arrow)?;
    Ok(Space::new(ctx, header.params, SpaceKind::Set(domain)))
}

pub(crate) fn parse_multi_space<T>(
    ctx: &Context,
    parser: &mut Parser<'_>,
    mut parse_output: impl FnMut(&Context, &mut Parser<'_>) -> Result<T, ParseError>,
) -> Result<(Space, Vec<T>), ParseError> {
    let mut names = HashSet::new();
    let params = if parser.peek()?.kind == TokenKind::Symbol(Symbol::LeftBrace) {
        Vec::new()
    } else {
        let tuple = parse_tuple(ctx, parser, &mut names)?;
        parser.expect_symbol(Symbol::Arrow)?;
        if tuple.id.is_some() || tuple.nested.is_some() {
            let token = parser.peek()?;
            return Err(parser.error(
                crate::ParseErrorKind::UnexpectedToken {
                    expected: String::from("a flat unnamed parameter tuple"),
                    found: String::from("a named or wrapped tuple"),
                },
                token.span,
            ));
        }
        tuple.dims
    };
    parser.expect_symbol(Symbol::LeftBrace)?;
    let mut values = Vec::new();
    let tuple = parse_output_tuple(ctx, parser, &mut values, &mut parse_output)?;
    parser.expect_symbol(Symbol::RightBrace)?;
    Ok((Space::new(ctx, params, SpaceKind::Set(tuple)), values))
}

fn parse_output_tuple<T>(
    ctx: &Context,
    parser: &mut Parser<'_>,
    values: &mut Vec<T>,
    parse_output: &mut impl FnMut(&Context, &mut Parser<'_>) -> Result<T, ParseError>,
) -> Result<TupleData, ParseError> {
    let checkpoint = parser.checkpoint();
    let tuple_name = match parser.peek()?.kind {
        TokenKind::Identifier(_) | TokenKind::String(_) => {
            let (name, _) = parser.expect_name()?;
            if parser.peek()?.kind == TokenKind::Symbol(Symbol::LeftBracket) {
                Some(name)
            } else {
                parser.restore(checkpoint);
                None
            }
        }
        _ => None,
    };
    parser.expect_symbol(Symbol::LeftBracket)?;
    let nested_checkpoint = parser.checkpoint();
    let nested_value_len = values.len();
    let nested = if tuple_starts_here(parser)? {
        let domain = parse_output_tuple(ctx, parser, values, parse_output)?;
        if parser.eat(Symbol::Arrow)? {
            let range = parse_output_tuple(ctx, parser, values, parse_output)?;
            Some((domain, range))
        } else {
            parser.restore(nested_checkpoint);
            values.truncate(nested_value_len);
            None
        }
    } else {
        None
    };
    let mut tuple = if let Some((domain, range)) = nested {
        TupleData::pair(domain, range)
    } else {
        let mut dims = Vec::new();
        if !parser.eat(Symbol::RightBracket)? {
            loop {
                values.push(parse_output(ctx, parser)?);
                dims.push(None);
                if parser.eat(Symbol::RightBracket)? {
                    break;
                }
                parser.expect_symbol(Symbol::Comma)?;
            }
        }
        TupleData {
            id: None,
            dims,
            nested: None,
        }
    };
    if tuple.nested.is_some() {
        parser.expect_symbol(Symbol::RightBracket)?;
    }
    tuple.id = tuple_name.map(|name| Id::new(ctx, name));
    Ok(tuple)
}

fn parse_tuple(
    ctx: &Context,
    parser: &mut Parser<'_>,
    names: &mut HashSet<String>,
) -> Result<TupleData, ParseError> {
    let checkpoint = parser.checkpoint();
    let tuple_name = match parser.peek()?.kind {
        TokenKind::Identifier(_) | TokenKind::String(_) => {
            let (name, _) = parser.expect_name()?;
            if parser.peek()?.kind == TokenKind::Symbol(Symbol::LeftBracket) {
                Some(name)
            } else {
                parser.restore(checkpoint);
                None
            }
        }
        _ => None,
    };
    parser.expect_symbol(Symbol::LeftBracket)?;
    let nested_checkpoint = parser.checkpoint();
    let nested = if tuple_starts_here(parser)? {
        let domain = parse_tuple(ctx, parser, names)?;
        if parser.eat(Symbol::Arrow)? {
            let range = parse_tuple(ctx, parser, names)?;
            Some((domain, range))
        } else {
            parser.restore(nested_checkpoint);
            None
        }
    } else {
        None
    };
    let mut tuple = if let Some((domain, range)) = nested {
        TupleData::pair(domain, range)
    } else {
        let mut dims = Vec::new();
        if !parser.eat(Symbol::RightBracket)? {
            loop {
                if parser.eat(Symbol::Star)? {
                    dims.push(None);
                } else {
                    let (name, span) = parser.expect_name()?;
                    if !names.insert(name.to_owned()) {
                        return Err(parser.error(
                            crate::ParseErrorKind::UnexpectedToken {
                                expected: String::from("a fresh dimension name"),
                                found: name.to_owned(),
                            },
                            span,
                        ));
                    }
                    dims.push(Some(Id::new(ctx, name)));
                }
                if parser.eat(Symbol::RightBracket)? {
                    break;
                }
                parser.expect_symbol(Symbol::Comma)?;
            }
        }
        TupleData {
            id: None,
            dims,
            nested: None,
        }
    };
    if tuple.nested.is_some() {
        parser.expect_symbol(Symbol::RightBracket)?;
    }
    tuple.id = tuple_name.map(|name| Id::new(ctx, name));
    Ok(tuple)
}

fn tuple_starts_here(parser: &mut Parser<'_>) -> Result<bool, ParseError> {
    match parser.peek()?.kind {
        TokenKind::Symbol(Symbol::LeftBracket) => Ok(true),
        TokenKind::Identifier(_) | TokenKind::String(_) => {
            let checkpoint = parser.checkpoint();
            parser.expect_name()?;
            let result = parser.peek()?.kind == TokenKind::Symbol(Symbol::LeftBracket);
            parser.restore(checkpoint);
            Ok(result)
        }
        _ => Ok(false),
    }
}

fn write_space<W: fmt::Write + ?Sized>(space: &Space, sink: &mut FormatSink<'_, W>) -> fmt::Result {
    let data = space.handle.get();
    let names = PrintedDimNames::new(data, 0);
    if !data.params.is_empty() {
        write_flat_dims(sink, &names.params)?;
        sink.write_str(" -> ")?;
    }
    sink.write_str("{ ")?;
    match &data.kind {
        SpaceKind::Params => sink.write_str(" : ")?,
        SpaceKind::Set(tuple) => write_tuple(sink, tuple, &names.input, 0)?,
        SpaceKind::Map { domain, range } => {
            write_tuple(sink, domain, &names.input, 0)?;
            sink.write_str(" -> ")?;
            write_tuple(sink, range, &names.output, 0)?;
        }
    }
    sink.write_str(" }")
}

pub(crate) fn write_multi_space<W: fmt::Write + ?Sized>(
    space: &Space,
    sink: &mut FormatSink<'_, W>,
    mut write_output: impl FnMut(&mut FormatSink<'_, W>, usize) -> fmt::Result,
) -> fmt::Result {
    let data = space.handle.get();
    let names = PrintedDimNames::new(data, 0);
    if !data.params.is_empty() {
        write_flat_dims(sink, &names.params)?;
        sink.write_str(" -> ")?;
    }
    sink.write_str("{ ")?;
    match &data.kind {
        SpaceKind::Params => panic!("multi result requires a set or map space"),
        SpaceKind::Set(tuple) => {
            write_output_tuple(sink, tuple, 0, &mut write_output)?;
        }
        SpaceKind::Map { domain, range } => {
            write_tuple(sink, domain, &names.input, 0)?;
            sink.write_str(" -> ")?;
            write_output_tuple(sink, range, 0, &mut write_output)?;
        }
    }
    sink.write_str(" }")
}

pub(crate) fn write_local_space<W: fmt::Write + ?Sized>(
    space: &Space,
    n_div: usize,
    sink: &mut FormatSink<'_, W>,
    write_divisions: impl FnOnce(&mut FormatSink<'_, W>, &PrintedDimNames) -> fmt::Result,
) -> fmt::Result {
    let data = space.handle.get();
    let names = PrintedDimNames::new(data, n_div);
    if !data.params.is_empty() {
        write_flat_dims(sink, &names.params)?;
        sink.write_str(" -> ")?;
    }
    sink.write_str("{ ")?;
    match &data.kind {
        SpaceKind::Params => {}
        SpaceKind::Set(tuple) => write_tuple(sink, tuple, &names.input, 0)?,
        SpaceKind::Map { domain, range } => {
            write_tuple(sink, domain, &names.input, 0)?;
            sink.write_str(" -> ")?;
            write_tuple(sink, range, &names.output, 0)?;
        }
    }
    if n_div != 0 {
        sink.write_str(" : exists (")?;
        write_divisions(sink, &names)?;
        sink.write_str(")")?;
    } else if matches!(data.kind, SpaceKind::Params) {
        sink.write_str(" : ")?;
    }
    sink.write_str(" }")
}

pub(crate) fn write_constraint_space<W: fmt::Write + ?Sized>(
    space: &Space,
    n_div: usize,
    unknown_divisions: &[usize],
    sink: &mut FormatSink<'_, W>,
    write_constraint: impl FnOnce(&mut FormatSink<'_, W>) -> fmt::Result,
) -> fmt::Result {
    let data = space.handle.get();
    let names = PrintedDimNames::new(data, n_div);
    if !data.params.is_empty() {
        write_flat_dims(sink, &names.params)?;
        sink.write_str(" -> ")?;
    }
    sink.write_str("{ ")?;
    match &data.kind {
        SpaceKind::Params => {}
        SpaceKind::Set(tuple) => write_tuple(sink, tuple, &names.input, 0)?,
        SpaceKind::Map { domain, range } => {
            write_tuple(sink, domain, &names.input, 0)?;
            sink.write_str(" -> ")?;
            write_tuple(sink, range, &names.output, 0)?;
        }
    }
    sink.write_str(" : ")?;
    if !unknown_divisions.is_empty() {
        sink.write_str("exists (")?;
        for (index, &div) in unknown_divisions.iter().enumerate() {
            if index != 0 {
                sink.write_str(", ")?;
            }
            sink.write_str(&names.divisions[div])?;
        }
        sink.write_str(": ")?;
        write_constraint(sink)?;
        sink.write_str(")")?;
    } else {
        write_constraint(sink)?;
    }
    sink.write_str(" }")
}

pub(crate) fn write_aff_space<W: fmt::Write + ?Sized>(
    domain: &Space,
    n_div: usize,
    sink: &mut FormatSink<'_, W>,
    write_expression: impl FnOnce(&mut FormatSink<'_, W>, &PrintedDimNames) -> fmt::Result,
) -> fmt::Result {
    let data = domain.handle.get();
    let SpaceKind::Set(tuple) = &data.kind else {
        panic!("affine expression domain must be set-shaped")
    };
    let names = PrintedDimNames::new(data, n_div);
    if !data.params.is_empty() {
        write_flat_dims(sink, &names.params)?;
        sink.write_str(" -> ")?;
    }
    sink.write_str("{ ")?;
    write_tuple(sink, tuple, &names.input, 0)?;
    sink.write_str(" -> [")?;
    write_expression(sink, &names)?;
    sink.write_str("] }")
}

pub(crate) fn write_point_space<W: fmt::Write + ?Sized>(
    space: &Space,
    sink: &mut FormatSink<'_, W>,
    mut write_parameter: impl FnMut(&mut FormatSink<'_, W>, usize) -> fmt::Result,
    mut write_coordinate: impl FnMut(&mut FormatSink<'_, W>, usize) -> fmt::Result,
) -> fmt::Result {
    let data = space.handle.get();
    let SpaceKind::Set(tuple) = &data.kind else {
        panic!("point requires a set-shaped space")
    };
    let names = PrintedDimNames::new(data, 0);
    if !data.params.is_empty() {
        sink.write_str("[")?;
        for index in 0..data.params.len() {
            if index != 0 {
                sink.write_str(", ")?;
            }
            sink.write_str(&names.params[index])?;
            sink.write_str(" = ")?;
            write_parameter(sink, index)?;
        }
        sink.write_str("] -> ")?;
    }
    sink.write_str("{ ")?;
    write_output_tuple(sink, tuple, 0, &mut write_coordinate)?;
    sink.write_str(" }")
}

pub(crate) fn write_relation_space<W: fmt::Write + ?Sized>(
    space: &Space,
    n_pieces: usize,
    n_divs: impl Fn(usize) -> usize,
    is_rational: impl Fn(usize) -> bool,
    sink: &mut FormatSink<'_, W>,
    mut write_piece: impl FnMut(&mut FormatSink<'_, W>, usize, &PrintedDimNames) -> fmt::Result,
) -> fmt::Result {
    let data = space.handle.get();
    assert!(
        !matches!(data.kind, SpaceKind::Params),
        "relations require a set- or map-shaped space"
    );
    let prefix_names = PrintedDimNames::new(data, 0);
    if !data.params.is_empty() {
        write_flat_dims(sink, &prefix_names.params)?;
        sink.write_str(" -> ")?;
    }
    sink.write_str("{ ")?;
    let count = n_pieces.max(1);
    for piece in 0..count {
        if piece != 0 {
            sink.write_str("; ")?;
        }
        let names = PrintedDimNames::new(data, n_divs(piece.min(n_pieces.saturating_sub(1))));
        if is_rational(piece.min(n_pieces.saturating_sub(1))) {
            sink.write_str("rat: ")?;
        }
        match &data.kind {
            SpaceKind::Params => unreachable!(),
            SpaceKind::Set(tuple) => write_tuple(sink, tuple, &names.input, 0)?,
            SpaceKind::Map { domain, range } => {
                write_tuple(sink, domain, &names.input, 0)?;
                sink.write_str(" -> ")?;
                write_tuple(sink, range, &names.output, 0)?;
            }
        }
        sink.write_str(" : ")?;
        write_piece(sink, piece, &names)?;
    }
    sink.write_str(" }")
}

pub(crate) fn write_relation_disjunction_space<W: fmt::Write + ?Sized>(
    space: &Space,
    rational: bool,
    constrained: bool,
    sink: &mut FormatSink<'_, W>,
    write_disjunction: impl FnOnce(&mut FormatSink<'_, W>) -> fmt::Result,
) -> fmt::Result {
    let data = space.handle.get();
    assert!(
        !matches!(data.kind, SpaceKind::Params),
        "relations require a set- or map-shaped space"
    );
    let names = PrintedDimNames::new(data, 0);
    if !data.params.is_empty() {
        write_flat_dims(sink, &names.params)?;
        sink.write_str(" -> ")?;
    }
    sink.write_str("{ ")?;
    if rational {
        sink.write_str("rat: ")?;
    }
    match &data.kind {
        SpaceKind::Params => unreachable!(),
        SpaceKind::Set(tuple) => write_tuple(sink, tuple, &names.input, 0)?,
        SpaceKind::Map { domain, range } => {
            write_tuple(sink, domain, &names.input, 0)?;
            sink.write_str(" -> ")?;
            write_tuple(sink, range, &names.output, 0)?;
        }
    }
    if constrained {
        sink.write_str(" : ")?;
        write_disjunction(sink)?;
    }
    sink.write_str(" }")
}

pub(crate) fn with_printed_dim_names<T>(
    space: &Space,
    n_div: usize,
    use_names: impl FnOnce(&PrintedDimNames) -> T,
) -> T {
    use_names(&PrintedDimNames::new(space.handle.get(), n_div))
}

fn write_output_tuple<W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    tuple: &TupleData,
    offset: usize,
    write_output: &mut impl FnMut(&mut FormatSink<'_, W>, usize) -> fmt::Result,
) -> fmt::Result {
    if let Some(name) = tuple.id.as_ref().and_then(Id::name) {
        sink.write_str(name)?;
    }
    sink.write_str("[")?;
    if let Some(nested) = tuple.nested.as_deref() {
        let domain_len = nested.domain.arity();
        let mut domain = nested.domain.clone();
        let mut range = nested.range.clone();
        domain.dims = tuple.dims[..domain_len].to_vec();
        range.dims = tuple.dims[domain_len..].to_vec();
        write_output_tuple(sink, &domain, offset, write_output)?;
        sink.write_str(" -> ")?;
        write_output_tuple(sink, &range, offset + domain_len, write_output)?;
    } else {
        for index in 0..tuple.dims.len() {
            if index != 0 {
                sink.write_str(", ")?;
            }
            write_output(sink, offset + index)?;
        }
    }
    sink.write_str("]")
}

fn write_tuple<W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    tuple: &TupleData,
    names: &[String],
    offset: usize,
) -> fmt::Result {
    if let Some(name) = tuple.id.as_ref().and_then(Id::name) {
        sink.write_str(name)?;
    }
    sink.write_str("[")?;
    if let Some(nested) = tuple.nested.as_deref() {
        let domain_len = nested.domain.arity();
        let mut domain = nested.domain.clone();
        let mut range = nested.range.clone();
        domain.dims = tuple.dims[..domain_len].to_vec();
        range.dims = tuple.dims[domain_len..].to_vec();
        write_tuple(sink, &domain, names, offset)?;
        sink.write_str(" -> ")?;
        write_tuple(sink, &range, names, offset + domain_len)?;
    } else {
        write_flat_dims_with_offset(sink, names, offset, tuple.dims.len())?;
    }
    sink.write_str("]")
}

fn write_flat_dims<W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    names: &[String],
) -> fmt::Result {
    sink.write_str("[")?;
    write_flat_dims_with_offset(sink, names, 0, names.len())?;
    sink.write_str("]")
}

fn write_flat_dims_with_offset<W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    names: &[String],
    offset: usize,
    len: usize,
) -> fmt::Result {
    for index in 0..len {
        if index != 0 {
            sink.write_str(", ")?;
        }
        sink.write_str(&names[offset + index])?;
    }
    Ok(())
}

pub(crate) struct PrintedDimNames {
    pub(crate) params: Vec<String>,
    pub(crate) input: Vec<String>,
    pub(crate) output: Vec<String>,
    pub(crate) divisions: Vec<String>,
}

impl PrintedDimNames {
    fn new(data: &SpaceData, n_div: usize) -> Self {
        let mut all_explicit = Vec::new();
        all_explicit.extend(
            data.params
                .iter()
                .filter_map(|id| id.as_ref().and_then(Id::name)),
        );
        match &data.kind {
            SpaceKind::Params => {}
            SpaceKind::Set(tuple) => {
                all_explicit.extend(
                    tuple
                        .dims
                        .iter()
                        .filter_map(|id| id.as_ref().and_then(Id::name)),
                );
            }
            SpaceKind::Map { domain, range } => {
                all_explicit.extend(
                    domain
                        .dims
                        .iter()
                        .filter_map(|id| id.as_ref().and_then(Id::name)),
                );
                all_explicit.extend(
                    range
                        .dims
                        .iter()
                        .filter_map(|id| id.as_ref().and_then(Id::name)),
                );
            }
        }

        let mut prior_explicit = Vec::new();
        let params = printed_names(&data.params, "p", &all_explicit, &mut prior_explicit);
        let (input, output) = match &data.kind {
            SpaceKind::Params => (Vec::new(), Vec::new()),
            SpaceKind::Set(tuple) => (
                printed_names(&tuple.dims, "i", &all_explicit, &mut prior_explicit),
                Vec::new(),
            ),
            SpaceKind::Map { domain, range } => (
                printed_names(&domain.dims, "i", &all_explicit, &mut prior_explicit),
                printed_names(&range.dims, "o", &all_explicit, &mut prior_explicit),
            ),
        };
        let divisions = (0..n_div)
            .map(|position| {
                let name = format!("e{position}");
                let primes = all_explicit
                    .iter()
                    .filter(|explicit| **explicit == name)
                    .count();
                format!("{name}{}", "'".repeat(primes))
            })
            .collect();
        Self {
            params,
            input,
            output,
            divisions,
        }
    }
}

fn printed_names(
    dims: &[Option<Id>],
    prefix: &str,
    all_explicit: &[&str],
    prior_explicit: &mut Vec<String>,
) -> Vec<String> {
    dims.iter()
        .enumerate()
        .map(|(position, id)| {
            if let Some(name) = id.as_ref().and_then(Id::name) {
                let primes = prior_explicit
                    .iter()
                    .filter(|prior| prior.as_str() == name)
                    .count();
                prior_explicit.push(name.to_owned());
                format!("{name}{}", "'".repeat(primes))
            } else {
                let name = format!("{prefix}{position}");
                let primes = all_explicit
                    .iter()
                    .filter(|explicit| **explicit == name)
                    .count();
                format!("{name}{}", "'".repeat(primes))
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use allocation_counter::measure;
    use static_assertions::{assert_impl_all, assert_not_impl_any};

    use super::*;

    struct Statement;
    struct Array;
    struct StatementSchema;
    struct ArraySchema;

    impl TupleSchema for StatementSchema {
        type Role = Statement;

        fn matches(space: &Space, tuple: SpaceTuple) -> bool {
            space.tuple_name(tuple) == Some("S") && space.tuple_dim(tuple) == 2
        }
    }

    impl TupleSchema for ArraySchema {
        type Role = Array;

        fn matches(space: &Space, tuple: SpaceTuple) -> bool {
            space.tuple_name(tuple) == Some("A") && space.tuple_dim(tuple) == 1
        }
    }

    assert_not_impl_any!(Space: Send, Sync);
    assert_not_impl_any!(SetSpace<Dyn>: Send, Sync);
    assert_not_impl_any!(MapSpace<Dyn, Dyn>: Send, Sync);
    assert_impl_all!(SpaceDim: Send, Sync, Copy);

    #[test]
    fn constructors_and_dynamic_metadata_cover_parameter_set_and_map_shapes() {
        let context = Context::new();
        let parameter = Id::new(&context, "N");
        let domain = Id::new(&context, "S");
        let range = Id::new(&context, "A");
        let space = MapSpace::anonymous(&context, 1, 2, 1)
            .into_space()
            .set_dim_id(SpaceDim::Param, 0, &parameter)
            .set_dim_name(SpaceDim::In, 0, "i")
            .set_dim_name(SpaceDim::In, 1, "j")
            .set_dim_name(SpaceDim::Out, 0, "a")
            .set_domain_tuple_id(&domain)
            .set_range_tuple_id(&range);

        assert!(space.is_map());
        assert!(!space.is_set());
        assert_eq!(space.dim(SpaceDim::Param), 1);
        assert_eq!(space.dim(SpaceDim::In), 2);
        assert_eq!(space.dim(SpaceDim::Out), 1);
        assert_eq!(space.total_dim(), 4);
        assert_eq!(space.find_dim_by_name(SpaceDim::In, "j"), Some(1));
        assert_eq!(
            space.find_dim_by_id(SpaceDim::Out, &Id::new(&context, "a")),
            Some(0)
        );
        assert_eq!(space.domain_tuple_id(), Some(domain));
        assert_eq!(space.range_tuple_id(), Some(range));
        assert_eq!(space.to_string(), "[N] -> { S[i, j] -> A[a] }");
    }

    #[test]
    fn space_equality_matches_tuple_ids_but_ignores_ordinary_dimension_ids() {
        let first_context = Context::new();
        let second_context = Context::new();
        let first = MapSpace::anonymous(&first_context, 0, 1, 1).into_space();
        let second = MapSpace::anonymous(&second_context, 0, 1, 1).into_space();
        assert_eq!(first, second);

        let first =
            first
                .set_dim_name(SpaceDim::In, 0, "left")
                .set_dim_name(SpaceDim::Out, 0, "right");
        let second = second
            .set_dim_name(SpaceDim::In, 0, "x")
            .set_dim_name(SpaceDim::Out, 0, "y");
        assert_eq!(first, second);

        let first = first.set_tuple_name(SpaceTuple::In, "S");
        let second = second.set_tuple_name(SpaceTuple::In, "S");
        assert_ne!(first, second);
        assert!(first.has_equal_params(&second));
        assert!(!first.has_equal_tuples(&second));
    }

    #[test]
    fn tuple_comparison_distinguishes_parameter_sentinels_from_empty_tuples() {
        let context = Context::new();
        let params = Space::unit(&context);
        let set = SetSpace::anonymous(&context, 0, 0).into_space();
        let map = MapSpace::anonymous(&context, 0, 0, 0).into_space();
        assert!(!params.has_equal_tuples(&set));
        assert!(!params.has_equal_tuples(&map));
        assert_ne!(params, set);
        assert_ne!(params, map);
    }

    #[test]
    fn parsing_and_display_round_trip_named_flat_and_nested_spaces() {
        let context = Context::new();
        for text in [
            "{  :  }",
            "[N] -> { S[i, j] }",
            "[N, M] -> { S[i, j] -> A[a] }",
            "[N] -> { [[i] -> [j]] -> A[a] }",
            "{ S[[i] -> [j]] }",
        ] {
            let parsed = Space::parse(&context, text).unwrap();
            assert_eq!(parsed.to_string(), text);
            let reparsed = Space::parse(&context, &parsed.to_string()).unwrap();
            assert_eq!(parsed, reparsed);
        }
    }

    #[test]
    fn parsing_stars_generates_canonical_names_without_changing_tuple_equality() {
        let context = Context::new();
        let parsed = Space::parse(&context, "{ [*, *] -> [*] }").unwrap();
        assert_eq!(parsed.to_string(), "{ [i0, i1] -> [o0] }");
        let reparsed = Space::parse(&context, &parsed.to_string()).unwrap();
        assert_eq!(parsed, reparsed);
    }

    #[test]
    fn parsing_rejects_duplicate_names_and_invalid_parameter_tuples() {
        let context = Context::new();
        assert!(Space::parse(&context, "{ [i, i] }").is_err());
        assert!(Space::parse(&context, "P[p] -> { [i] }").is_err());
        assert!(Space::parse(&context, "[[p] -> [q]] -> { [i] }").is_err());
    }

    #[test]
    fn explicit_alignment_uses_model_order_then_source_extras() {
        let context = Context::new();
        let a = Id::new(&context, "A");
        let b = Id::new(&context, "B");
        let c = Id::new(&context, "C");
        let source = MapSpace::anonymous(&context, 2, 1, 1)
            .into_space()
            .set_dim_id(SpaceDim::Param, 0, &a)
            .set_dim_id(SpaceDim::Param, 1, &c)
            .set_tuple_name(SpaceTuple::In, "S");
        let model = Space::parameter_space(&context, 2)
            .set_dim_id(SpaceDim::Param, 0, &b)
            .set_dim_id(SpaceDim::Param, 1, &a);
        let aligned = source.align_params(&model);
        assert_eq!(
            (0..3)
                .map(|position| aligned.dim_name(SpaceDim::Param, position))
                .collect::<Vec<_>>(),
            [Some("B"), Some("A"), Some("C")]
        );
        assert_eq!(aligned.tuple_name(SpaceTuple::In), Some("S"));
    }

    #[test]
    fn cancelled_alignment_leaves_the_source_and_model_unchanged() {
        let context = Context::new();
        let a = Id::new(&context, "A");
        let b = Id::new(&context, "B");
        let source = SetSpace::anonymous(&context, 1, 2)
            .into_space()
            .set_dim_id(SpaceDim::Param, 0, &a)
            .set_tuple_name(SpaceTuple::Set, "S");
        let model = Space::parameter_space(&context, 1).set_dim_id(SpaceDim::Param, 0, &b);
        let source_before = source.clone();
        let model_before = model.clone();

        let result = context.with_checkpoint_budget(0, |_| source.clone().align_params(&model));

        assert!(result.is_err());
        assert_eq!(source, source_before);
        assert_eq!(model, model_before);
    }

    #[test]
    fn implicit_alignment_is_applied_before_space_algebra() {
        let context = Context::new();
        let a = Id::new(&context, "A");
        let b = Id::new(&context, "B");
        let domain = SetSpace::anonymous(&context, 1, 1)
            .into_space()
            .set_dim_id(SpaceDim::Param, 0, &a)
            .try_into_set()
            .unwrap();
        let range = SetSpace::anonymous(&context, 1, 1)
            .into_space()
            .set_dim_id(SpaceDim::Param, 0, &b)
            .try_into_set()
            .unwrap();
        let map = MapSpace::from_domain_and_range(domain, range);
        assert_eq!(
            (0..2)
                .map(|position| map.as_space().dim_name(SpaceDim::Param, position))
                .collect::<Vec<_>>(),
            [Some("B"), Some("A")]
        );
    }

    #[test]
    fn typed_refinement_widening_and_pair_algebra_preserve_equations() {
        let context = Context::new();
        let statements = Space::parse(&context, "{ S[i, j] }")
            .unwrap()
            .try_into_set()
            .unwrap()
            .try_exact::<StatementSchema>()
            .unwrap();
        let arrays = Space::parse(&context, "{ A[a] }")
            .unwrap()
            .try_into_set()
            .unwrap()
            .try_exact::<ArraySchema>()
            .unwrap();
        let _: SetSpace<Role<Statement>> = statements.clone().widen_roles();
        let _: SetSpace<Role<Array>> = arrays.clone().widen_roles();
        let product: SetSpace<Pair<Exact<StatementSchema>, Exact<ArraySchema>>> =
            statements.product(arrays);
        let map: MapSpace<Exact<StatementSchema>, Exact<ArraySchema>> = product.unwrap();
        let _: MapSpace<Exact<ArraySchema>, Exact<StatementSchema>> = map.clone().reverse();
        let _: SetSpace<Exact<StatementSchema>> = map.clone().domain();
        let _: SetSpace<Exact<ArraySchema>> = map.clone().range();
        let _: SetSpace<Pair<Exact<StatementSchema>, Exact<ArraySchema>>> = map.wrap();
    }

    #[test]
    fn checked_arity_and_exact_schema_report_focused_mismatches() {
        let context = Context::new();
        let dynamic = Space::parse(&context, "{ S[i, j] }")
            .unwrap()
            .try_into_set()
            .unwrap();
        assert!(dynamic.clone().try_exact::<StatementSchema>().is_ok());
        let role = dynamic.assume_role::<Statement>();
        assert!(role.clone().try_fix_arity::<2>().is_ok());
        let error = role.try_fix_arity::<3>().unwrap_err();
        assert!(error.to_string().contains("arity 3"));
    }

    #[test]
    fn wrap_factor_curry_uncurry_zip_and_range_curry_are_inverse_shapes() {
        let context = Context::new();
        let a = SetSpace::anonymous(&context, 0, 1).assume_role::<Statement>();
        let b = SetSpace::anonymous(&context, 0, 2).assume_role::<Array>();
        let c = SetSpace::anonymous(&context, 0, 3).assume_role::<Statement>();
        let d = SetSpace::anonymous(&context, 0, 4).assume_role::<Array>();

        let ab = MapSpace::from_domain_and_range(a.clone(), b.clone());
        let cd = MapSpace::from_domain_and_range(c.clone(), d.clone());
        let product = ab.product(cd);
        assert!(product.as_space().can_zip());
        let zipped = product.zip();
        assert_eq!(zipped.as_space().tuple_dim(SpaceTuple::In), 3);
        assert_eq!(zipped.as_space().tuple_dim(SpaceTuple::Out), 7);

        let curried = MapSpace::from_domain_and_range(a.product(b.clone()), c);
        assert!(curried.as_space().can_curry());
        let curried = curried.curry();
        assert!(curried.as_space().can_uncurry());
        let _: MapSpace<Pair<Role<Statement>, Role<Array>>, Role<Statement>> = curried.uncurry();

        let inner = MapSpace::from_domain_and_range(b, d.clone()).wrap();
        let nested_range = MapSpace::from_domain_and_range(inner, d).wrap();
        let outer =
            MapSpace::from_domain_and_range(SetSpace::anonymous(&context, 0, 1), nested_range);
        assert!(outer.as_space().can_range_curry());
        let _ = outer.range_curry();
    }

    #[test]
    fn remaining_builders_and_algebraic_projections_preserve_expected_shapes() {
        let context = Context::new();
        let parameter = Id::new(&context, "N");
        let payload = Id::with_fresh_user(&context, "P", 7_u8);
        let params = Space::unit(&context)
            .add_param(&parameter)
            .add_param(&parameter)
            .add_param(&payload);
        assert_eq!(params.dim(SpaceDim::Param), 2);
        assert_eq!(
            params
                .clone()
                .reset_user()
                .dim_id(SpaceDim::Param, 1)
                .unwrap()
                .user::<u8>(),
            None
        );

        let named_set = params.clone().add_named_tuple("A", 1);
        let dynamic_map = named_set.clone().add_unnamed_tuple(2);
        assert_eq!(dynamic_map.clone().params(), params);
        assert!(params.clone().set_from_params().as_space().is_set());
        assert!(dynamic_map.project_out_all_params().params().is_params());
        assert_eq!(
            named_set
                .clone()
                .reset_tuple_id(SpaceTuple::Set)
                .tuple_name(SpaceTuple::Set),
            None
        );

        let a = SetSpace::anonymous(&context, 0, 1);
        let b = SetSpace::anonymous(&context, 0, 2);
        let c = SetSpace::anonymous(&context, 0, 3);
        let d = SetSpace::anonymous(&context, 0, 4);
        let ab = MapSpace::from_domain_and_range(a.clone(), b.clone());
        let bc = MapSpace::from_domain_and_range(b.clone(), c.clone());
        let cb = MapSpace::from_domain_and_range(c.clone(), b.clone());
        let ac = MapSpace::from_domain_and_range(a.clone(), c.clone());
        let cd = MapSpace::from_domain_and_range(c.clone(), d.clone());

        let dynamic_ab = ab.clone().into_space();
        assert_eq!(dynamic_ab.clone().domain().dim(SpaceDim::Set), 1);
        assert_eq!(dynamic_ab.clone().range().dim(SpaceDim::Set), 2);
        assert_eq!(dynamic_ab.clone().reverse().dim(SpaceDim::In), 2);
        let dynamic_wrapped = dynamic_ab.wrap();
        assert_eq!(
            dynamic_wrapped
                .clone()
                .wrapped_reverse()
                .unwrap()
                .dim(SpaceDim::In),
            2
        );

        assert_eq!(ab.clone().join(bc).as_space().dim(SpaceDim::Out), 3);
        assert_eq!(MapSpace::from_set(a.clone()).as_space().total_dim(), 2);
        assert_eq!(
            MapSpace::from_domain(a.clone())
                .as_space()
                .dim(SpaceDim::Out),
            0
        );
        assert_eq!(
            MapSpace::from_range(b.clone()).as_space().dim(SpaceDim::In),
            0
        );

        let domain_product = ab.clone().domain_product(cb);
        assert_eq!(domain_product.clone().domain_factor_domain(), ab);
        assert_eq!(
            domain_product
                .clone()
                .domain_factor_range()
                .as_space()
                .dim(SpaceDim::In),
            3
        );
        assert_eq!(
            domain_product
                .clone()
                .domain_reverse()
                .as_space()
                .dim(SpaceDim::In),
            4
        );
        assert_eq!(domain_product.clone().domain_wrapped_domain(), a);
        assert_eq!(
            domain_product
                .clone()
                .domain_wrapped_range()
                .as_space()
                .dim(SpaceDim::Set),
            3
        );
        assert!(
            !domain_product
                .flatten_domain()
                .as_space()
                .domain_is_wrapping()
        );

        let range_product = ab.clone().range_product(ac);
        assert_eq!(range_product.clone().range_factor_domain(), ab);
        assert_eq!(
            range_product
                .clone()
                .range_factor_range()
                .as_space()
                .dim(SpaceDim::Out),
            3
        );
        assert_eq!(
            range_product
                .clone()
                .range_reverse()
                .as_space()
                .dim(SpaceDim::Out),
            5
        );
        assert_eq!(range_product.clone().range_wrapped_domain(), b);
        assert_eq!(
            range_product
                .clone()
                .range_wrapped_range()
                .as_space()
                .dim(SpaceDim::Set),
            3
        );
        assert!(!range_product.flatten_range().as_space().range_is_wrapping());

        let product = ab.clone().product(cd);
        assert_eq!(product.clone().factor_domain(), ab);
        assert_eq!(
            product.clone().factor_range().as_space().dim(SpaceDim::In),
            3
        );
        assert_eq!(product.clone().zip().as_space().dim(SpaceDim::In), 3);
        let dynamic_product = product.clone().into_space();
        assert_eq!(
            dynamic_product.clone().domain_reverse().dim(SpaceDim::In),
            4
        );
        assert_eq!(dynamic_product.range_reverse().dim(SpaceDim::Out), 6);
        assert_eq!(ab.clone().domain_map().as_space().dim(SpaceDim::Out), 1);
        assert_eq!(ab.range_map().as_space().dim(SpaceDim::Out), 2);

        let wrapped = a.product(b);
        assert_eq!(
            wrapped
                .clone()
                .factor_domain()
                .as_space()
                .dim(SpaceDim::Set),
            1
        );
        assert_eq!(
            wrapped.clone().factor_range().as_space().dim(SpaceDim::Set),
            2
        );
        assert_eq!(
            wrapped
                .clone()
                .wrapped_reverse()
                .as_space()
                .dim(SpaceDim::Set),
            3
        );
        assert_eq!(wrapped.unwrap().as_space().total_dim(), 3);
    }

    #[test]
    fn dimension_surgery_validates_ranges_and_clears_invalid_tuple_facts() {
        let context = Context::new();
        let wrapped = MapSpace::anonymous(&context, 0, 1, 1)
            .wrap()
            .into_space()
            .set_tuple_name(SpaceTuple::Set, "W");
        assert!(wrapped.is_wrapping());
        let changed = wrapped.add_dims(SpaceDim::Set, 1);
        assert!(!changed.is_wrapping());
        assert!(!changed.has_tuple_id(SpaceTuple::Set));
        assert_eq!(changed.dim(SpaceDim::Set), 3);
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                changed.clone().drop_dims(SpaceDim::Set, 4..5)
            }))
            .is_err()
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                changed
                    .clone()
                    .move_dims((SpaceDim::Set, 0), (SpaceDim::Set, 1), 1)
            }))
            .is_err()
        );
    }

    #[test]
    fn clone_is_allocation_free_and_mutation_reuses_unique_storage() {
        let context = Context::new();
        let tuple = Id::new(&context, "S");
        let space = SetSpace::anonymous(&context, 0, 2).into_space();
        let clone_allocations = measure(|| {
            let clone = black_box(space.clone());
            let _ = black_box(clone);
        });
        assert_eq!(clone_allocations.count_total, 0);

        let unique = SetSpace::anonymous(&context, 0, 2).into_space();
        let unique_allocations = measure(|| {
            let result = black_box(unique).set_tuple_id(SpaceTuple::Set, &tuple);
            let _ = black_box(result);
        });
        assert_eq!(unique_allocations.count_total, 0);

        let original = space.clone();
        let branch = space.set_tuple_id(SpaceTuple::Set, &tuple);
        assert!(!original.same_allocation(&branch));
        assert!(!original.has_tuple_id(SpaceTuple::Set));
        assert!(branch.has_tuple_id(SpaceTuple::Set));
    }

    #[test]
    fn zero_length_dimension_surgery_matches_c_tuple_reset_rules() {
        let context = Context::new();
        let anonymous = SetSpace::anonymous(&context, 0, 2).into_space();
        let unchanged = anonymous.clone().drop_dims(SpaceDim::Set, 99..99);
        assert!(anonymous.same_allocation(&unchanged));

        let named = anonymous.clone().set_tuple_name(SpaceTuple::Set, "S");
        let dropped = named.clone().drop_dims(SpaceDim::Set, 99..99);
        assert!(!dropped.has_tuple_id(SpaceTuple::Set));
        assert!(!named.same_allocation(&dropped));

        let inserted = named.clone().insert_dims(SpaceDim::Set, usize::MAX, 0);
        assert!(!inserted.has_tuple_id(SpaceTuple::Set));

        let added = named.clone().add_dims(SpaceDim::Set, 0);
        assert!(!added.has_tuple_id(SpaceTuple::Set));

        let map = MapSpace::anonymous(&context, 0, 1, 1)
            .into_space()
            .set_tuple_name(SpaceTuple::In, "D")
            .set_tuple_name(SpaceTuple::Out, "R");
        let moved = map.move_dims((SpaceDim::Out, usize::MAX), (SpaceDim::In, usize::MAX), 0);
        assert!(!moved.has_domain_tuple_id());
        assert!(!moved.has_range_tuple_id());

        let same = named.move_dims((SpaceDim::Set, 0), (SpaceDim::Set, 0), 1);
        assert!(!same.has_tuple_id(SpaceTuple::Set));
        assert_eq!(same.dim(SpaceDim::Set), 2);
    }

    #[test]
    fn dimension_surgery_contract_errors_panic() {
        let context = Context::new();
        let original = SetSpace::anonymous(&context, 0, 2).into_space();
        assert!(
            catch_unwind(AssertUnwindSafe(|| { original.clone().dim(SpaceDim::Out) })).is_err()
        );
        let other = Context::new();
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                MapSpace::from_domain_and_range(
                    SetSpace::anonymous(&context, 0, 1),
                    SetSpace::anonymous(&other, 0, 1),
                )
            }))
            .is_err()
        );
    }

    #[test]
    fn domain_and_range_relations_include_parameters() {
        let context = Context::new();
        let map = Space::parse(&context, "[N] -> { S[i] -> A[a] }").unwrap();
        let domain = Space::parse(&context, "[N] -> { S[i] }").unwrap();
        let range = Space::parse(&context, "[N] -> { A[a] }").unwrap();
        assert!(domain.is_domain_of(&map));
        assert!(range.is_range_of(&map));
        let other = Space::parse(&context, "[M] -> { S[i] }").unwrap();
        assert!(!other.is_domain_of(&map));
    }
}
