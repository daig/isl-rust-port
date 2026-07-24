use crate::{
    Context, Dyn, Exact, Fixed, Id, IntoIdArg, IntoName, Role, TupleMismatch, TupleSchema,
    TupleSpec,
};
use core::fmt;
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::ops::{Bound, RangeBounds};
use std::rc::Rc;

/// A tuple position in a runtime space.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SpaceTuple {
    Set,
    In,
    Out,
}

/// Dimension categories accepted by a runtime space.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SpaceDim {
    Param,
    Set,
    In,
    Out,
}

/// Dimension categories accepted by a set.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SetDim {
    Param,
    Set,
}

/// Dimension categories accepted by a map.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MapDim {
    Param,
    In,
    Out,
}
pub(crate) fn normalize_range(size: usize, range: impl RangeBounds<usize>) -> (usize, usize) {
    let start = match range.start_bound() {
        Bound::Included(&position) => position,
        Bound::Excluded(&position) => position.checked_add(1).expect("range start overflow"),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(&position) => position.checked_add(1).expect("range end overflow"),
        Bound::Excluded(&position) => position,
        Bound::Unbounded => size,
    };
    assert!(start <= end, "range start exceeds range end");
    assert!(end <= size, "dimension range out of bounds");
    (start, end - start)
}

/// Coefficient categories accepted by an affine expression.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum AffCoeffDim {
    Constant,
    Param,
    In,
    Div,
}

#[derive(Clone)]
struct TupleRepr<'id> {
    id: Option<Id<'id>>,
    dims: Vec<Option<Id<'id>>>,
    nested: Option<Space<'id>>,
}

impl TupleRepr<'_> {
    fn anonymous(dimensions: usize) -> Self {
        Self {
            id: None,
            dims: vec![None; dimensions],
            nested: None,
        }
    }
}

#[derive(Clone)]
enum SpaceKind<'id> {
    Params,
    Set(TupleRepr<'id>),
    Map {
        domain: TupleRepr<'id>,
        range: TupleRepr<'id>,
    },
}

#[derive(Clone)]
struct SpaceInner<'id> {
    ctx: Context<'id>,
    params: Vec<Option<Id<'id>>>,
    kind: SpaceKind<'id>,
}

/// Runtime parameter and tuple metadata for an isl value.
#[derive(Clone)]
pub struct Space<'id>(Rc<SpaceInner<'id>>);

impl<'id> Context<'id> {
    #[must_use]
    pub fn params_space(&self, parameters: usize) -> Space<'id> {
        self.checkpoint();
        Space(crate::cow::new(SpaceInner {
            ctx: self.clone(),
            params: vec![None; parameters],
            kind: SpaceKind::Params,
        }))
    }

    #[must_use]
    pub fn set_space(&self, parameters: usize, dimensions: usize) -> Space<'id> {
        self.checkpoint();
        Space(crate::cow::new(SpaceInner {
            ctx: self.clone(),
            params: vec![None; parameters],
            kind: SpaceKind::Set(TupleRepr::anonymous(dimensions)),
        }))
    }

    #[must_use]
    pub fn map_space(
        &self,
        parameters: usize,
        input_dimensions: usize,
        output_dimensions: usize,
    ) -> Space<'id> {
        self.checkpoint();
        Space(crate::cow::new(SpaceInner {
            ctx: self.clone(),
            params: vec![None; parameters],
            kind: SpaceKind::Map {
                domain: TupleRepr::anonymous(input_dimensions),
                range: TupleRepr::anonymous(output_dimensions),
            },
        }))
    }
}

impl<'id> Space<'id> {
    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        &self.0.ctx
    }

    #[must_use]
    pub fn is_params(&self) -> bool {
        matches!(self.0.kind, SpaceKind::Params)
    }

    #[must_use]
    pub fn is_set(&self) -> bool {
        matches!(self.0.kind, SpaceKind::Set(_))
    }

    #[must_use]
    pub fn is_map(&self) -> bool {
        matches!(self.0.kind, SpaceKind::Map { .. })
    }
    /// # Errors
    ///
    /// Returns `self` when it is not set-shaped.
    pub fn try_into_set(self) -> Result<SetSpace<'id, Dyn>, Self> {
        SetSpace::try_from_space(self)
    }

    /// # Errors
    ///
    /// Returns `self` when it is not map-shaped.
    pub fn try_into_map(self) -> Result<MapSpace<'id, Dyn, Dyn>, Self> {
        MapSpace::try_from_space(self)
    }

    #[must_use]
    pub fn n_param(&self) -> usize {
        self.0.params.len()
    }
    #[must_use]
    pub fn parameter_space(&self) -> Self {
        Self(crate::cow::new(SpaceInner {
            ctx: self.ctx().clone(),
            params: self.0.params.clone(),
            kind: SpaceKind::Params,
        }))
    }

    #[must_use]
    pub fn dim(&self, dimension: SpaceDim) -> Option<usize> {
        match dimension {
            SpaceDim::Param => Some(self.0.params.len()),
            SpaceDim::Set => match &self.0.kind {
                SpaceKind::Set(tuple) => Some(tuple.dims.len()),
                _ => None,
            },
            SpaceDim::In => match &self.0.kind {
                SpaceKind::Map { domain, .. } => Some(domain.dims.len()),
                _ => None,
            },
            SpaceDim::Out => match &self.0.kind {
                SpaceKind::Map { range, .. } => Some(range.dims.len()),
                _ => None,
            },
        }
    }

    #[must_use]
    pub fn total_dim(&self) -> usize {
        let tuple = match &self.0.kind {
            SpaceKind::Params => 0,
            SpaceKind::Set(set) => set.dims.len(),
            SpaceKind::Map { domain, range } => domain.dims.len() + range.dims.len(),
        };
        self.0.params.len() + tuple
    }

    #[must_use]
    pub fn tuple_dim(&self, tuple: SpaceTuple) -> Option<usize> {
        self.tuple(tuple).map(|value| value.dims.len())
    }

    #[must_use]
    pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id<'id>> {
        self.tuple(tuple)?.id.as_ref()
    }
    #[must_use]
    pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.tuple_id(tuple).and_then(Id::name)
    }

    #[must_use]
    pub fn has_tuple_name(&self, tuple: SpaceTuple) -> bool {
        self.tuple_name(tuple).is_some()
    }

    #[must_use]
    pub fn dim_id(&self, dimension: SpaceDim, position: usize) -> Option<&Id<'id>> {
        match dimension {
            SpaceDim::Param => self.0.params.get(position)?.as_ref(),
            SpaceDim::Set => self.tuple(SpaceTuple::Set)?.dims.get(position)?.as_ref(),
            SpaceDim::In => self.tuple(SpaceTuple::In)?.dims.get(position)?.as_ref(),
            SpaceDim::Out => self.tuple(SpaceTuple::Out)?.dims.get(position)?.as_ref(),
        }
    }

    #[must_use]
    pub fn nested(&self, tuple: SpaceTuple) -> Option<&Space<'id>> {
        self.tuple(tuple)?.nested.as_ref()
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_id<'name>(self, tuple: SpaceTuple, id: impl IntoIdArg<'id, 'name>) -> Self {
        let id = id.into_id_arg().resolve(self.ctx());
        self.set_tuple_id_option(tuple, Some(id))
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Self {
        let id = self.ctx().id(name);
        self.set_tuple_id(tuple, id)
    }

    #[must_use]
    #[track_caller]
    pub fn reset_tuple_id(self, tuple: SpaceTuple) -> Self {
        self.set_tuple_id_option(tuple, None)
    }

    #[track_caller]
    fn set_tuple_id_option(mut self, tuple: SpaceTuple, id: Option<Id<'id>>) -> Self {
        assert!(
            self.tuple(tuple).is_some(),
            "tuple is not present in this space"
        );
        crate::cow::make_mut(&mut self.0)
            .tuple_mut(tuple)
            .expect("validated tuple")
            .id = id;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'name>(
        self,
        dimension: SpaceDim,
        position: usize,
        id: impl IntoIdArg<'id, 'name>,
    ) -> Self {
        let id = id.into_id_arg().resolve(self.ctx());
        self.set_dim_id_option(dimension, position, Some(id))
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_name<'a>(
        self,
        dimension: SpaceDim,
        position: usize,
        name: impl IntoName<'a>,
    ) -> Self {
        let id = self.ctx().id(name);
        self.set_dim_id(dimension, position, id)
    }

    #[track_caller]
    fn set_dim_id_option(
        mut self,
        dimension: SpaceDim,
        position: usize,
        id: Option<Id<'id>>,
    ) -> Self {
        let size = self
            .dim(dimension)
            .expect("dimension category is invalid for this space");
        assert!(position < size, "dimension position out of bounds");
        let inner = crate::cow::make_mut(&mut self.0);
        if dimension == SpaceDim::Param {
            for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
                if let Some(nested) = inner
                    .tuple_mut(tuple)
                    .and_then(|tuple| tuple.nested.as_mut())
                {
                    *nested =
                        nested
                            .clone()
                            .set_dim_id_option(SpaceDim::Param, position, id.clone());
                }
            }
        }
        *inner
            .dims_mut(dimension)
            .expect("validated dimension category")
            .get_mut(position)
            .expect("validated dimension position") = id;
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `nested` is not map-shaped, or `tuple` is absent or incompatible.
    pub fn set_nested(mut self, tuple: SpaceTuple, nested: Space<'id>) -> Self {
        assert!(nested.is_map(), "a nested tuple must contain a map space");
        assert!(
            parameters_equal(&self, &nested),
            "nested space has different parameters"
        );
        assert!(
            self.tuple(tuple).is_some(),
            "tuple is not present in this space"
        );
        let flattened = match &nested.0.kind {
            SpaceKind::Map { domain, range } => {
                domain.dims.iter().chain(&range.dims).cloned().collect()
            }
            _ => unreachable!("validated nested map space"),
        };
        let target = crate::cow::make_mut(&mut self.0)
            .tuple_mut(tuple)
            .expect("validated tuple");
        target.dims = flattened;
        target.nested = Some(nested);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `tuple` is absent.
    pub fn clear_nested(mut self, tuple: SpaceTuple) -> Self {
        assert!(
            self.tuple(tuple).is_some(),
            "tuple is not present in this space"
        );
        crate::cow::make_mut(&mut self.0)
            .tuple_mut(tuple)
            .expect("validated tuple")
            .nested = None;
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the dimension category or insertion position is invalid, or the resulting size overflows.
    pub fn insert_dims(mut self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        let size = self
            .dim(dimension)
            .expect("dimension category is invalid for this space");
        let affected_tuple = (dimension != SpaceDim::Param)
            .then(|| Self::tuple_for_dim(dimension).expect("validated dimension"));
        if count == 0 {
            if let Some(tuple) = affected_tuple {
                let tuple = crate::cow::make_mut(&mut self.0)
                    .tuple_mut(tuple)
                    .expect("validated tuple");
                tuple.id = None;
                tuple.nested = None;
            }
            return self;
        }
        assert!(position <= size, "dimension position out of bounds");
        self.ctx().checkpoint();
        let values = std::iter::repeat_n(None, count);
        let inner = crate::cow::make_mut(&mut self.0);
        if let Some(tuple) = affected_tuple {
            let tuple = inner.tuple_mut(tuple).expect("validated tuple");
            tuple.id = None;
            tuple.nested = None;
        }
        inner
            .dims_mut(dimension)
            .expect("validated dimension category")
            .splice(position..position, values)
            .for_each(drop);
        if dimension == SpaceDim::Param {
            for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
                if let Some(nested) = inner
                    .tuple_mut(tuple)
                    .and_then(|tuple| tuple.nested.as_mut())
                {
                    *nested = nested.clone().insert_dims(SpaceDim::Param, position, count);
                }
            }
        }
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the dimension category or removal range is invalid.
    pub fn drop_dims(mut self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        let size = self
            .dim(dimension)
            .expect("dimension category is invalid for this space");
        let affected_tuple = (dimension != SpaceDim::Param)
            .then(|| Self::tuple_for_dim(dimension).expect("validated dimension"));
        if count == 0 {
            if let Some(tuple) = affected_tuple {
                let tuple = crate::cow::make_mut(&mut self.0)
                    .tuple_mut(tuple)
                    .expect("validated tuple");
                tuple.id = None;
                tuple.nested = None;
            }
            return self;
        }
        let end = position
            .checked_add(count)
            .expect("dimension range overflow");
        assert!(end <= size, "dimension range out of bounds");
        let inner = crate::cow::make_mut(&mut self.0);
        if let Some(tuple) = affected_tuple {
            let tuple = inner.tuple_mut(tuple).expect("validated tuple");
            tuple.id = None;
            tuple.nested = None;
        }
        inner
            .dims_mut(dimension)
            .expect("validated dimension category")
            .drain(position..end)
            .for_each(drop);
        if dimension == SpaceDim::Param {
            for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
                if let Some(nested) = inner
                    .tuple_mut(tuple)
                    .and_then(|tuple| tuple.nested.as_mut())
                {
                    *nested = nested.clone().drop_dims(SpaceDim::Param, position, count);
                }
            }
        }
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if either dimension category or range is invalid, or the destination lies inside the moved range.
    pub fn move_dims(
        mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) -> Self {
        let source_size = self
            .dim(source)
            .expect("source category is invalid for this space");
        let destination_size = self
            .dim(destination)
            .expect("destination category is invalid for this space");
        let source_tuple = (source != SpaceDim::Param)
            .then(|| Self::tuple_for_dim(source).expect("validated source dimension"));
        let destination_tuple = (destination != SpaceDim::Param)
            .then(|| Self::tuple_for_dim(destination).expect("validated destination dimension"));
        if count == 0 {
            let inner = crate::cow::make_mut(&mut self.0);
            for tuple in [source_tuple, destination_tuple].into_iter().flatten() {
                let tuple = inner.tuple_mut(tuple).expect("validated tuple");
                tuple.id = None;
                tuple.nested = None;
            }
            return self;
        }
        let source_end = source_position
            .checked_add(count)
            .expect("source range overflow");
        assert!(source_end <= source_size, "source range out of bounds");
        assert!(
            destination_position <= destination_size,
            "destination position out of bounds"
        );
        let same = source == destination;
        assert!(
            !same || destination_position <= source_position || destination_position >= source_end,
            "destination cannot lie inside the moved range"
        );

        let inner = crate::cow::make_mut(&mut self.0);
        for tuple in [source_tuple, destination_tuple].into_iter().flatten() {
            let tuple = inner.tuple_mut(tuple).expect("validated tuple");
            tuple.id = None;
            tuple.nested = None;
        }
        let moved = inner
            .dims_mut(source)
            .expect("validated source")
            .drain(source_position..source_end)
            .collect::<Vec<_>>();
        let adjusted_destination = if same && destination_position >= source_end {
            destination_position - count
        } else {
            destination_position
        };
        inner
            .dims_mut(destination)
            .expect("validated destination")
            .splice(adjusted_destination..adjusted_destination, moved)
            .for_each(drop);
        if source == SpaceDim::Param || destination == SpaceDim::Param {
            let parameters = inner.params.clone();
            for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
                if let Some(nested) = inner
                    .tuple_mut(tuple)
                    .and_then(|tuple| tuple.nested.as_mut())
                {
                    *nested = replace_parameters(nested, &parameters);
                }
            }
        }
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this space is not map-shaped.
    pub fn reverse(self) -> Self {
        assert!(self.is_map(), "only a map space can be reversed");
        let mut result = self;
        let inner = crate::cow::make_mut(&mut result.0);
        if let SpaceKind::Map { domain, range } = &mut inner.kind {
            core::mem::swap(domain, range);
        }
        result
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this space is not map-shaped.
    pub fn wrap(self) -> Self {
        assert!(self.is_map(), "only a map space can be wrapped");
        let ctx = self.ctx().clone();
        let params = self.0.params.clone();
        let dims = match &self.0.kind {
            SpaceKind::Map { domain, range } => {
                domain.dims.iter().chain(&range.dims).cloned().collect()
            }
            _ => unreachable!("validated map space"),
        };
        Self(crate::cow::new(SpaceInner {
            ctx,
            params,
            kind: SpaceKind::Set(TupleRepr {
                id: None,
                dims,
                nested: Some(self),
            }),
        }))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this space is not a wrapped set space.
    pub fn unwrap(self) -> Self {
        assert!(self.is_set(), "only a set space can be unwrapped");
        let nested = self
            .nested(SpaceTuple::Set)
            .cloned()
            .expect("set tuple is not wrapped");
        assert!(nested.is_map(), "wrapped tuple does not contain a map");
        nested
    }

    #[must_use]
    pub(crate) fn parameters(&self) -> &[Option<Id<'id>>] {
        &self.0.params
    }

    #[must_use]
    pub(crate) fn align_params_to(&self, model: &Self) -> (Self, Reordering<'id>) {
        if self.0.params == model.0.params {
            let positions = (0..self.n_param()).collect::<Vec<_>>();
            let reordering = Reordering {
                source_len: self.n_param(),
                destination_len: self.n_param(),
                positions,
                target_space: self.clone(),
            };
            return (self.clone(), reordering);
        }
        let source_ids = named_parameters(self);
        let model_ids = named_parameters(model);
        let mut target = model_ids.clone();
        for id in &source_ids {
            if !target.contains(id) {
                target.push(id.clone());
            }
        }
        let positions = source_ids
            .iter()
            .map(|id| {
                target
                    .iter()
                    .position(|candidate| candidate == id)
                    .expect("inserted id")
            })
            .collect::<Vec<_>>();
        let target_parameters = target.iter().cloned().map(Some).collect::<Vec<_>>();
        let aligned = replace_parameters(self, &target_parameters);
        let reordering = Reordering {
            source_len: source_ids.len(),
            destination_len: target.len(),
            positions,
            target_space: aligned.clone(),
        };
        (aligned, reordering)
    }

    fn tuple(&self, tuple: SpaceTuple) -> Option<&TupleRepr<'id>> {
        match (&self.0.kind, tuple) {
            (SpaceKind::Set(set), SpaceTuple::Set) => Some(set),
            (SpaceKind::Map { domain, .. }, SpaceTuple::In) => Some(domain),
            (SpaceKind::Map { range, .. }, SpaceTuple::Out) => Some(range),
            _ => None,
        }
    }

    fn tuple_for_dim(dimension: SpaceDim) -> Option<SpaceTuple> {
        match dimension {
            SpaceDim::Param => None,
            SpaceDim::Set => Some(SpaceTuple::Set),
            SpaceDim::In => Some(SpaceTuple::In),
            SpaceDim::Out => Some(SpaceTuple::Out),
        }
    }
}

impl<'id> SpaceInner<'id> {
    fn tuple_mut(&mut self, tuple: SpaceTuple) -> Option<&mut TupleRepr<'id>> {
        match (&mut self.kind, tuple) {
            (SpaceKind::Set(set), SpaceTuple::Set) => Some(set),
            (SpaceKind::Map { domain, .. }, SpaceTuple::In) => Some(domain),
            (SpaceKind::Map { range, .. }, SpaceTuple::Out) => Some(range),
            _ => None,
        }
    }

    fn dims_mut(&mut self, dimension: SpaceDim) -> Option<&mut Vec<Option<Id<'id>>>> {
        match dimension {
            SpaceDim::Param => Some(&mut self.params),
            SpaceDim::Set => self.tuple_mut(SpaceTuple::Set).map(|tuple| &mut tuple.dims),
            SpaceDim::In => self.tuple_mut(SpaceTuple::In).map(|tuple| &mut tuple.dims),
            SpaceDim::Out => self.tuple_mut(SpaceTuple::Out).map(|tuple| &mut tuple.dims),
        }
    }
}

fn parameters_equal<'id>(left: &Space<'id>, right: &Space<'id>) -> bool {
    left.0.params == right.0.params
}
fn replace_parameters<'id>(space: &Space<'id>, parameters: &[Option<Id<'id>>]) -> Space<'id> {
    let mut replaced = space.clone();
    let inner = crate::cow::make_mut(&mut replaced.0);
    inner.params = parameters.to_vec();
    for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
        if let Some(nested) = inner
            .tuple_mut(tuple)
            .and_then(|tuple| tuple.nested.as_mut())
        {
            *nested = replace_parameters(nested, parameters);
        }
    }
    replaced
}

fn named_parameters<'id>(space: &Space<'id>) -> Vec<Id<'id>> {
    space
        .parameters()
        .iter()
        .map(|id| {
            id.clone()
                .expect("parameter alignment requires named parameters")
        })
        .collect()
}

fn optional_ids_equal<'left, 'right>(
    left: &[Option<Id<'left>>],
    right: &[Option<Id<'right>>],
) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(left, right)| match (left, right) {
                (Some(left), Some(right)) => left == right,
                (None, None) => true,
                _ => false,
            })
}

impl<'left, 'right> PartialEq<Space<'right>> for Space<'left> {
    fn eq(&self, other: &Space<'right>) -> bool {
        optional_ids_equal(&self.0.params, &other.0.params)
            && space_kind_eq(&self.0.kind, &other.0.kind)
    }
}

impl Eq for Space<'_> {}

impl Hash for Space<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.params.hash(state);
        match &self.0.kind {
            SpaceKind::Params => 0_u8.hash(state),
            SpaceKind::Set(tuple) => {
                1_u8.hash(state);
                hash_tuple(tuple, state);
            }
            SpaceKind::Map { domain, range } => {
                2_u8.hash(state);
                hash_tuple(domain, state);
                hash_tuple(range, state);
            }
        }
    }
}

fn hash_tuple<H: Hasher>(tuple: &TupleRepr<'_>, state: &mut H) {
    tuple.id.hash(state);
    tuple.dims.len().hash(state);
    tuple.nested.hash(state);
}

fn space_kind_eq<'left, 'right>(left: &SpaceKind<'left>, right: &SpaceKind<'right>) -> bool {
    match (left, right) {
        (SpaceKind::Params, SpaceKind::Params) => true,
        (SpaceKind::Set(left), SpaceKind::Set(right)) => tuple_eq(left, right),
        (
            SpaceKind::Map {
                domain: left_domain,
                range: left_range,
            },
            SpaceKind::Map {
                domain: right_domain,
                range: right_range,
            },
        ) => tuple_eq(left_domain, right_domain) && tuple_eq(left_range, right_range),
        _ => false,
    }
}

fn tuple_eq<'left, 'right>(left: &TupleRepr<'left>, right: &TupleRepr<'right>) -> bool {
    let ids_equal = match (&left.id, &right.id) {
        (Some(left), Some(right)) => left == right,
        (None, None) => true,
        _ => false,
    };
    let nested_equal = match (&left.nested, &right.nested) {
        (Some(left), Some(right)) => left == right,
        (None, None) => true,
        _ => false,
    };
    ids_equal && left.dims.len() == right.dims.len() && nested_equal
}
impl fmt::Debug for Space<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Space")
            .field("parameters", &self.0.params)
            .field("kind", &SpaceKindDebug(&self.0.kind))
            .finish()
    }
}

struct SpaceKindDebug<'id, 'view>(&'view SpaceKind<'id>);

impl fmt::Debug for SpaceKindDebug<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            SpaceKind::Params => f.write_str("Params"),
            SpaceKind::Set(tuple) => f.debug_tuple("Set").field(&tuple.dims.len()).finish(),
            SpaceKind::Map { domain, range } => f
                .debug_struct("Map")
                .field("input", &domain.dims.len())
                .field("output", &range.dims.len())
                .finish(),
        }
    }
}

/// A checked set-shaped space carrying a static tuple specification.
pub struct SetSpace<'id, S = Dyn> {
    space: Space<'id>,
    marker: PhantomData<fn() -> S>,
}

impl<'id, S> Clone for SetSpace<'id, S> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            marker: PhantomData,
        }
    }
}
impl<'left, 'right, S> PartialEq<SetSpace<'right, S>> for SetSpace<'left, S> {
    fn eq(&self, other: &SetSpace<'right, S>) -> bool {
        self.space == other.space
    }
}

impl<S> Eq for SetSpace<'_, S> {}

impl<S> Hash for SetSpace<'_, S> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.space.hash(state);
    }
}

impl<'id, S: TupleSpec> SetSpace<'id, S> {
    /// # Errors
    ///
    /// Returns `space` when it is not set-shaped or its set tuple does not match `S`.
    pub fn try_from_space(space: Space<'id>) -> Result<Self, Space<'id>> {
        if space.is_set() && S::matches(&space, SpaceTuple::Set) {
            Ok(Self {
                space,
                marker: PhantomData,
            })
        } else {
            Err(space)
        }
    }

    #[must_use]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.insert_dims(SpaceDim::Param, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn insert_set_dims(self, position: usize, count: usize) -> SetSpace<'id, S::Weakened> {
        SetSpace {
            space: self.space.insert_dims(SpaceDim::Set, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn drop_params(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.drop_dims(SpaceDim::Param, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn drop_set_dims(self, position: usize, count: usize) -> SetSpace<'id, S::Weakened> {
        SetSpace {
            space: self.space.drop_dims(SpaceDim::Set, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn as_space(&self) -> &Space<'id> {
        &self.space
    }

    #[must_use]
    pub fn into_space(self) -> Space<'id> {
        self.space
    }

    #[must_use]
    pub fn erase(self) -> SetSpace<'id, Dyn> {
        SetSpace {
            space: self.space,
            marker: PhantomData,
        }
    }
}

impl<'id, S: TupleSchema> SetSpace<'id, Exact<S>> {
    #[must_use]
    pub fn widen_roles(self) -> SetSpace<'id, Role<S::Role>> {
        SetSpace {
            space: self.space,
            marker: PhantomData,
        }
    }
}

impl<'id, R: 'static> SetSpace<'id, Role<R>> {
    /// # Errors
    ///
    /// Returns [`TupleMismatch`] when the runtime set arity is not `N`.
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<SetSpace<'id, Fixed<R, N>>, TupleMismatch> {
        if Fixed::<R, N>::matches(&self.space, SpaceTuple::Set) {
            Ok(SetSpace {
                space: self.space,
                marker: PhantomData,
            })
        } else {
            Err(TupleMismatch::for_spec::<Fixed<R, N>>(
                &self.space,
                SpaceTuple::Set,
            ))
        }
    }
}

impl<'id> SetSpace<'id, Dyn> {
    /// # Errors
    ///
    /// Returns [`TupleMismatch`] when the runtime set metadata does not exactly match `S`.
    pub fn try_exact<S: TupleSchema>(self) -> Result<SetSpace<'id, Exact<S>>, TupleMismatch> {
        if Exact::<S>::matches(&self.space, SpaceTuple::Set) {
            Ok(SetSpace {
                space: self.space,
                marker: PhantomData,
            })
        } else {
            Err(TupleMismatch::for_spec::<Exact<S>>(
                &self.space,
                SpaceTuple::Set,
            ))
        }
    }

    #[must_use]
    pub fn assume_role<R>(self) -> SetSpace<'id, Role<R>> {
        SetSpace {
            space: self.space,
            marker: PhantomData,
        }
    }
}

impl<S> fmt::Debug for SetSpace<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SetSpace").field(&self.space).finish()
    }
}

/// A checked map-shaped space carrying static domain and range specifications.
pub struct MapSpace<'id, D = Dyn, R = Dyn> {
    space: Space<'id>,
    marker: PhantomData<fn() -> (D, R)>,
}

impl<'id, D, R> Clone for MapSpace<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            marker: PhantomData,
        }
    }
}
impl<'left, 'right, D, R> PartialEq<MapSpace<'right, D, R>> for MapSpace<'left, D, R> {
    fn eq(&self, other: &MapSpace<'right, D, R>) -> bool {
        self.space == other.space
    }
}

impl<D, R> Eq for MapSpace<'_, D, R> {}

impl<D, R> Hash for MapSpace<'_, D, R> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.space.hash(state);
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> MapSpace<'id, D, R> {
    /// # Errors
    ///
    /// Returns `space` when it is not map-shaped or its tuples do not match `D` and `R`.
    pub fn try_from_space(space: Space<'id>) -> Result<Self, Space<'id>> {
        if space.is_map()
            && D::matches(&space, SpaceTuple::In)
            && R::matches(&space, SpaceTuple::Out)
        {
            Ok(Self {
                space,
                marker: PhantomData,
            })
        } else {
            Err(space)
        }
    }

    #[must_use]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.insert_dims(SpaceDim::Param, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn insert_input_dims(self, position: usize, count: usize) -> MapSpace<'id, D::Weakened, R> {
        MapSpace {
            space: self.space.insert_dims(SpaceDim::In, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn insert_output_dims(
        self,
        position: usize,
        count: usize,
    ) -> MapSpace<'id, D, R::Weakened> {
        MapSpace {
            space: self.space.insert_dims(SpaceDim::Out, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn drop_params(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.drop_dims(SpaceDim::Param, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn drop_input_dims(self, position: usize, count: usize) -> MapSpace<'id, D::Weakened, R> {
        MapSpace {
            space: self.space.drop_dims(SpaceDim::In, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn drop_output_dims(self, position: usize, count: usize) -> MapSpace<'id, D, R::Weakened> {
        MapSpace {
            space: self.space.drop_dims(SpaceDim::Out, position, count),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn as_space(&self) -> &Space<'id> {
        &self.space
    }

    #[must_use]
    pub fn into_space(self) -> Space<'id> {
        self.space
    }

    #[must_use]
    pub fn erase(self) -> MapSpace<'id, Dyn, Dyn> {
        MapSpace {
            space: self.space,
            marker: PhantomData,
        }
    }
}

impl<'id, DS: TupleSchema, RS: TupleSchema> MapSpace<'id, Exact<DS>, Exact<RS>> {
    #[must_use]
    pub fn widen_roles(self) -> MapSpace<'id, Role<DS::Role>, Role<RS::Role>> {
        MapSpace {
            space: self.space,
            marker: PhantomData,
        }
    }
}

impl<'id, DR: 'static, RR: 'static> MapSpace<'id, Role<DR>, Role<RR>> {
    /// # Errors
    ///
    /// Returns [`TupleMismatch`] when the runtime domain or range arity is not `ND` and `NR`.
    pub fn try_fix_arities<const ND: usize, const NR: usize>(
        self,
    ) -> Result<MapSpace<'id, Fixed<DR, ND>, Fixed<RR, NR>>, TupleMismatch> {
        if !Fixed::<DR, ND>::matches(&self.space, SpaceTuple::In) {
            return Err(TupleMismatch::for_spec::<Fixed<DR, ND>>(
                &self.space,
                SpaceTuple::In,
            ));
        }
        if !Fixed::<RR, NR>::matches(&self.space, SpaceTuple::Out) {
            return Err(TupleMismatch::for_spec::<Fixed<RR, NR>>(
                &self.space,
                SpaceTuple::Out,
            ));
        }
        Ok(MapSpace {
            space: self.space,
            marker: PhantomData,
        })
    }
}

impl<'id> MapSpace<'id, Dyn, Dyn> {
    /// # Errors
    ///
    /// Returns [`TupleMismatch`] when the runtime domain or range metadata does not exactly match `DS` and `RS`.
    pub fn try_exact<DS: TupleSchema, RS: TupleSchema>(
        self,
    ) -> Result<MapSpace<'id, Exact<DS>, Exact<RS>>, TupleMismatch> {
        if !Exact::<DS>::matches(&self.space, SpaceTuple::In) {
            return Err(TupleMismatch::for_spec::<Exact<DS>>(
                &self.space,
                SpaceTuple::In,
            ));
        }
        if !Exact::<RS>::matches(&self.space, SpaceTuple::Out) {
            return Err(TupleMismatch::for_spec::<Exact<RS>>(
                &self.space,
                SpaceTuple::Out,
            ));
        }
        Ok(MapSpace {
            space: self.space,
            marker: PhantomData,
        })
    }

    #[must_use]
    pub fn assume_roles<D, R>(self) -> MapSpace<'id, Role<D>, Role<R>> {
        MapSpace {
            space: self.space,
            marker: PhantomData,
        }
    }
}

impl<D, R> fmt::Debug for MapSpace<'_, D, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("MapSpace").field(&self.space).finish()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Reordering<'id> {
    pub(crate) source_len: usize,
    pub(crate) destination_len: usize,
    pub(crate) positions: Vec<usize>,
    target_space: Space<'id>,
}

impl Reordering<'_> {
    #[must_use]
    pub(crate) fn apply<T: Clone>(&self, source: &[T], zero: T) -> Vec<T> {
        assert_eq!(
            source.len(),
            self.source_len,
            "reordering source width mismatch"
        );
        assert_eq!(
            self.target_space.n_param(),
            self.destination_len,
            "reordering target width mismatch"
        );
        let mut destination = vec![zero; self.destination_len];
        for (source_position, destination_position) in self.positions.iter().copied().enumerate() {
            destination[destination_position] = source[source_position].clone();
        }
        destination
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn dimension_name(space: &Space, dimension: SpaceDim, position: usize) -> Option<String> {
        space
            .dim_id(dimension, position)
            .and_then(|id| id.name().map(ToOwned::to_owned))
    }

    #[test]
    fn range_parameter_and_kind_comparisons_use_every_component() {
        assert_eq!(normalize_range(5, 1..4), (1, 3));
        assert_eq!(normalize_range(5, ..=2), (0, 3));
        assert_eq!(normalize_range(5, 2..), (2, 3));

        Context::with(|ctx| {
            let parameters = ctx
                .set_space(2, 0)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            assert!(parameters_equal(&parameters, &parameters));
            assert!(!parameters_equal(
                &parameters,
                &ctx.set_space(1, 0).set_dim_name(SpaceDim::Param, 0, "a")
            ));
            assert!(!parameters_equal(
                &parameters,
                &ctx.set_space(2, 0)
                    .set_dim_name(SpaceDim::Param, 0, "a")
                    .set_dim_name(SpaceDim::Param, 1, "other")
            ));

            let map = ctx
                .map_space(0, 1, 1)
                .set_tuple_name(SpaceTuple::In, "D")
                .set_tuple_name(SpaceTuple::Out, "R");
            assert!(space_kind_eq(&map.0.kind, &map.0.kind));
            assert!(!space_kind_eq(
                &map.0.kind,
                &map.clone()
                    .set_tuple_name(SpaceTuple::In, "other-domain")
                    .0
                    .kind
            ));
            assert!(!space_kind_eq(
                &map.0.kind,
                &map.clone()
                    .set_tuple_name(SpaceTuple::Out, "other-range")
                    .0
                    .kind
            ));

            let nested = ctx.map_space(0, 1, 1);
            let plain = ctx.set_space(0, 2).set_tuple_name(SpaceTuple::Set, "S");
            let wrapped = plain.clone().set_nested(SpaceTuple::Set, nested);
            assert!(!space_kind_eq(&plain.0.kind, &wrapped.0.kind));
        });
    }

    #[test]
    fn parameter_moves_propagate_to_nested_spaces_and_preserve_order() {
        Context::with(|ctx| {
            let nested = ctx
                .map_space(2, 1, 1)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            let outer = ctx
                .map_space(2, 2, 2)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b")
                .set_nested(SpaceTuple::Out, nested);
            let moved_from_params = outer
                .clone()
                .move_dims(SpaceDim::In, 0, SpaceDim::Param, 0, 1);
            let nested = moved_from_params
                .nested(SpaceTuple::Out)
                .expect("unaffected nested range");
            assert_eq!(nested.n_param(), 1);
            assert_eq!(
                nested.dim_id(SpaceDim::Param, 0),
                moved_from_params.dim_id(SpaceDim::Param, 0)
            );

            let moved_to_params = outer.move_dims(SpaceDim::Param, 1, SpaceDim::In, 0, 1);
            assert_eq!(
                dimension_name(&moved_to_params, SpaceDim::Param, 0).as_deref(),
                Some("a")
            );
            assert!(dimension_name(&moved_to_params, SpaceDim::Param, 1).is_none());
            assert_eq!(
                dimension_name(&moved_to_params, SpaceDim::Param, 2).as_deref(),
                Some("b")
            );
            let nested = moved_to_params
                .nested(SpaceTuple::Out)
                .expect("unaffected nested range");
            assert_eq!(nested.n_param(), 3);
            for position in 0..3 {
                assert_eq!(
                    nested.dim_id(SpaceDim::Param, position),
                    moved_to_params.dim_id(SpaceDim::Param, position)
                );
            }

            let reordered = ctx
                .set_space(0, 5)
                .set_dim_name(SpaceDim::Set, 0, "s0")
                .set_dim_name(SpaceDim::Set, 1, "s1")
                .set_dim_name(SpaceDim::Set, 2, "s2")
                .set_dim_name(SpaceDim::Set, 3, "s3")
                .set_dim_name(SpaceDim::Set, 4, "s4")
                .move_dims(SpaceDim::Set, 5, SpaceDim::Set, 1, 2);
            assert_eq!(
                dimension_name(&reordered, SpaceDim::Set, 0).as_deref(),
                Some("s0")
            );
            assert_eq!(
                dimension_name(&reordered, SpaceDim::Set, 1).as_deref(),
                Some("s3")
            );
            assert_eq!(
                dimension_name(&reordered, SpaceDim::Set, 2).as_deref(),
                Some("s4")
            );
            assert_eq!(
                dimension_name(&reordered, SpaceDim::Set, 3).as_deref(),
                Some("s1")
            );
            assert_eq!(
                dimension_name(&reordered, SpaceDim::Set, 4).as_deref(),
                Some("s2")
            );
        });
    }
}
