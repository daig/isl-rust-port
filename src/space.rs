use crate::{Context, Id, IntoIdArg, IntoName};
#[cfg(test)]
use core::cell::Cell;
use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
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

#[cfg(test)]
std::thread_local! {
    static METADATA_BYTES: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
fn record_metadata_capacity(entries: usize) {
    let bytes = entries.saturating_mul(core::mem::size_of::<(usize, Id)>());
    METADATA_BYTES.with(|total| total.set(total.get().saturating_add(bytes)));
}

#[cfg(not(test))]
fn record_metadata_capacity(_: usize) {}

#[cfg(test)]
pub(crate) fn reset_metadata_bytes() {
    METADATA_BYTES.with(|total| total.set(0));
}

#[cfg(test)]
pub(crate) fn metadata_bytes() -> usize {
    METADATA_BYTES.with(Cell::get)
}

fn sparse_entries_with_capacity(capacity: usize) -> Vec<(usize, Id)> {
    if capacity == 0 {
        return Vec::new();
    }
    let entries = Vec::with_capacity(capacity);
    record_metadata_capacity(entries.capacity());
    entries
}

fn reserve_sparse_entries(entries: &mut Vec<(usize, Id)>, additional: usize) {
    let previous = entries.capacity();
    entries.reserve(additional);
    record_metadata_capacity(entries.capacity() - previous);
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct SparseIds {
    len: usize,
    entries: Vec<(usize, Id)>,
}

impl SparseIds {
    fn anonymous(len: usize) -> Self {
        Self {
            len,
            entries: Vec::new(),
        }
    }

    fn from_ids(ids: Vec<Id>) -> Self {
        let len = ids.len();
        let mut entries = sparse_entries_with_capacity(len);
        entries.extend(ids.into_iter().enumerate());
        Self { len, entries }
    }

    fn concat(left: &Self, right: &Self) -> Self {
        let len = left
            .len
            .checked_add(right.len)
            .expect("dimension count overflow");
        let mut entries = sparse_entries_with_capacity(left.entries.len() + right.entries.len());
        entries.extend(left.entries.iter().cloned());
        entries.extend(
            right
                .entries
                .iter()
                .map(|(position, id)| (left.len + position, id.clone())),
        );
        Self { len, entries }
    }

    fn len(&self) -> usize {
        self.len
    }

    fn get(&self, position: usize) -> Option<&Id> {
        if position >= self.len {
            return None;
        }
        self.entries
            .binary_search_by_key(&position, |(position, _)| *position)
            .ok()
            .map(|index| &self.entries[index].1)
    }

    fn set(&mut self, position: usize, id: Option<Id>) {
        assert!(position < self.len, "dimension position out of bounds");
        match (
            self.entries
                .binary_search_by_key(&position, |(position, _)| *position),
            id,
        ) {
            (Ok(index), Some(id)) => self.entries[index].1 = id,
            (Ok(index), None) => {
                self.entries.remove(index);
            }
            (Err(index), Some(id)) => {
                if self.entries.len() == self.entries.capacity() {
                    reserve_sparse_entries(&mut self.entries, 1);
                }
                self.entries.insert(index, (position, id));
            }
            (Err(_), None) => {}
        }
    }

    fn insert_empty(&mut self, position: usize, count: usize) {
        assert!(position <= self.len, "dimension position out of bounds");
        self.len = self
            .len
            .checked_add(count)
            .expect("dimension count overflow");
        if count == 0 {
            return;
        }
        for (entry_position, _) in &mut self.entries {
            if *entry_position >= position {
                *entry_position += count;
            }
        }
    }

    fn take_range(&mut self, position: usize, count: usize) -> Self {
        let end = position
            .checked_add(count)
            .expect("dimension range overflow");
        assert!(end <= self.len, "dimension range out of bounds");
        if count == 0 {
            return Self::anonymous(0);
        }
        let source = core::mem::take(&mut self.entries);
        let mut retained = sparse_entries_with_capacity(source.len());
        let mut taken = sparse_entries_with_capacity(
            source
                .iter()
                .filter(|(entry_position, _)| *entry_position >= position && *entry_position < end)
                .count(),
        );
        for (entry_position, id) in source {
            if entry_position < position {
                retained.push((entry_position, id));
            } else if entry_position < end {
                taken.push((entry_position - position, id));
            } else {
                retained.push((entry_position - count, id));
            }
        }
        self.len -= count;
        self.entries = retained;
        Self {
            len: count,
            entries: taken,
        }
    }

    fn insert(&mut self, position: usize, mut inserted: Self) {
        assert!(position <= self.len, "dimension position out of bounds");
        let count = inserted.len;
        self.insert_empty(position, count);
        if inserted.entries.is_empty() {
            return;
        }
        reserve_sparse_entries(&mut self.entries, inserted.entries.len());
        self.entries.extend(
            inserted
                .entries
                .drain(..)
                .map(|(entry_position, id)| (position + entry_position, id)),
        );
        self.entries
            .sort_unstable_by_key(|(entry_position, _)| *entry_position);
    }

    fn drop_range(&mut self, position: usize, count: usize) {
        drop(self.take_range(position, count));
    }
}

#[derive(Clone)]
struct TupleRepr {
    id: Option<Id>,
    dims: SparseIds,
    nested: Option<Space>,
}

impl TupleRepr {
    fn anonymous(dimensions: usize) -> Self {
        Self {
            id: None,
            dims: SparseIds::anonymous(dimensions),
            nested: None,
        }
    }
}

#[derive(Clone)]
enum SpaceKind {
    Params,
    Set(TupleRepr),
    Map { domain: TupleRepr, range: TupleRepr },
}

#[derive(Clone)]
struct SpaceInner {
    ctx: Context,
    params: SparseIds,
    kind: SpaceKind,
}

/// Runtime parameter and tuple metadata for an isl value.
#[derive(Clone)]
pub struct Space(Rc<SpaceInner>);
#[derive(Clone, Copy)]
enum TupleKeyProjection {
    Full,
    Domain,
}

#[derive(Clone)]
pub(crate) struct TupleKey {
    space: Space,
    projection: TupleKeyProjection,
}

impl PartialEq for TupleKey {
    fn eq(&self, other: &Self) -> bool {
        tuple_key_eq(
            &self.space.0.kind,
            self.projection,
            &other.space.0.kind,
            other.projection,
        )
    }
}

impl Eq for TupleKey {}

impl Hash for TupleKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        #[cfg(test)]
        if FORCE_TUPLE_KEY_COLLISIONS.with(Cell::get) {
            0_u8.hash(state);
            return;
        }
        hash_tuple_key(&self.space.0.kind, self.projection, state);
    }
}

#[cfg(test)]
std::thread_local! {
    static FORCE_TUPLE_KEY_COLLISIONS: Cell<bool> = const { Cell::new(false) };
    static TUPLE_KEY_HASHES: Cell<usize> = const { Cell::new(0) };
    static TUPLE_KEY_EQUALITIES: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn with_forced_tuple_key_collisions<R>(operation: impl FnOnce() -> R) -> R {
    struct Reset(bool);

    impl Drop for Reset {
        fn drop(&mut self) {
            FORCE_TUPLE_KEY_COLLISIONS.with(|forced| forced.set(self.0));
        }
    }

    let previous = FORCE_TUPLE_KEY_COLLISIONS.with(|forced| forced.replace(true));
    let _reset = Reset(previous);
    operation()
}

#[cfg(test)]
pub(crate) fn reset_tuple_key_costs() {
    TUPLE_KEY_HASHES.with(|count| count.set(0));
    TUPLE_KEY_EQUALITIES.with(|count| count.set(0));
}

#[cfg(test)]
pub(crate) fn tuple_key_costs() -> (usize, usize) {
    (
        TUPLE_KEY_HASHES.with(Cell::get),
        TUPLE_KEY_EQUALITIES.with(Cell::get),
    )
}

impl Context {
    #[must_use]
    pub fn params_space(&self, parameters: usize) -> Space {
        self.record_op();
        Space(crate::cow::new(SpaceInner {
            ctx: self.clone(),
            params: SparseIds::anonymous(parameters),
            kind: SpaceKind::Params,
        }))
    }

    #[must_use]
    pub fn set_space(&self, parameters: usize, dimensions: usize) -> SetSpace {
        self.record_op();
        SetSpace {
            space: Space(crate::cow::new(SpaceInner {
                ctx: self.clone(),
                params: SparseIds::anonymous(parameters),
                kind: SpaceKind::Set(TupleRepr::anonymous(dimensions)),
            })),
        }
    }

    #[must_use]
    pub fn map_space(
        &self,
        parameters: usize,
        input_dimensions: usize,
        output_dimensions: usize,
    ) -> MapSpace {
        self.record_op();
        MapSpace {
            space: Space(crate::cow::new(SpaceInner {
                ctx: self.clone(),
                params: SparseIds::anonymous(parameters),
                kind: SpaceKind::Map {
                    domain: TupleRepr::anonymous(input_dimensions),
                    range: TupleRepr::anonymous(output_dimensions),
                },
            })),
        }
    }
}

impl Space {
    /// Construct the canonical zero-dimensional parameter space.
    #[must_use]
    pub fn unit(ctx: &Context) -> Self {
        ctx.params_space(0)
    }

    /// Append an anonymous tuple, turning parameters into a set or a set into a map.
    ///
    /// # Panics
    ///
    /// Panics if this space is already map-shaped.
    #[must_use]
    #[track_caller]
    pub fn add_unnamed_tuple(self, arity: usize) -> Self {
        if self.is_params() {
            SetSpace::set_from_params(self)
                .into_space()
                .insert_dims(SpaceDim::Set, 0, arity)
        } else {
            assert!(self.is_set(), "cannot add a tuple to a map space");
            MapSpace::from_domain(SetSpace::try_from_space(self).expect("set-shaped space"))
                .into_space()
                .insert_dims(SpaceDim::Out, 0, arity)
        }
    }

    /// Append a named tuple, turning parameters into a set or a set into a map.
    ///
    /// # Panics
    ///
    /// Panics if this space is already map-shaped.
    #[must_use]
    #[track_caller]
    pub fn add_named_tuple<'name>(self, id: impl IntoIdArg<'name>, arity: usize) -> Self {
        let id = id.into_id_arg().resolve(self.ctx());
        let result = self.add_unnamed_tuple(arity);
        let tuple = if result.is_set() {
            SpaceTuple::Set
        } else {
            SpaceTuple::Out
        };
        result.set_tuple_id_option(tuple, Some(id))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.0.ctx
    }

    #[must_use]
    pub fn is_params(&self) -> bool {
        matches!(self.0.kind, SpaceKind::Params)
    }

    #[must_use]
    pub fn is_set(&self) -> bool {
        self.is_params() || self.is_proper_set()
    }

    /// Whether this set space has a set tuple. Parameter domains lack one.
    #[must_use]
    pub fn is_proper_set(&self) -> bool {
        matches!(self.0.kind, SpaceKind::Set(_))
    }

    #[must_use]
    pub fn is_map(&self) -> bool {
        matches!(self.0.kind, SpaceKind::Map { .. })
    }
    #[must_use]
    pub(crate) fn tuple_key(&self) -> TupleKey {
        TupleKey {
            space: self.clone(),
            projection: TupleKeyProjection::Full,
        }
    }
    #[must_use]
    pub(crate) fn domain_tuple_key(&self) -> TupleKey {
        assert!(self.is_map(), "only map spaces have a domain tuple key");
        TupleKey {
            space: self.clone(),
            projection: TupleKeyProjection::Domain,
        }
    }

    /// # Errors
    ///
    /// Returns `self` when it is not set-shaped.
    pub fn try_into_set(self) -> Result<SetSpace, Self> {
        SetSpace::try_from_space(self)
    }

    /// # Errors
    ///
    /// Returns `self` when it is not map-shaped.
    pub fn try_into_map(self) -> Result<MapSpace, Self> {
        MapSpace::try_from_space(self)
    }

    #[must_use]
    pub fn n_param(&self) -> usize {
        self.0.params.len()
    }
    /// Extract the parameter space.
    #[must_use]
    pub fn params(self) -> Self {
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
                SpaceKind::Params => Some(0),
                SpaceKind::Set(tuple) => Some(tuple.dims.len()),
                SpaceKind::Map { .. } => None,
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

    /// Return the arity of an applicable tuple, including zero for a parameter domain.
    #[must_use]
    pub fn tuple_dim(&self, tuple: SpaceTuple) -> Option<usize> {
        if self.is_params() && tuple == SpaceTuple::Set {
            Some(0)
        } else {
            self.tuple(tuple).map(|value| value.dims.len())
        }
    }

    #[must_use]
    pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id> {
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
    pub fn dim_id(&self, dimension: SpaceDim, position: usize) -> Option<&Id> {
        match dimension {
            SpaceDim::Param => self.0.params.get(position),
            SpaceDim::Set => self.tuple(SpaceTuple::Set)?.dims.get(position),
            SpaceDim::In => self.tuple(SpaceTuple::In)?.dims.get(position),
            SpaceDim::Out => self.tuple(SpaceTuple::Out)?.dims.get(position),
        }
    }

    #[must_use]
    pub fn nested(&self, tuple: SpaceTuple) -> Option<&Space> {
        self.tuple(tuple)?.nested.as_ref()
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_id<'name>(self, tuple: SpaceTuple, id: impl IntoIdArg<'name>) -> Self {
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
    fn set_tuple_id_option(mut self, tuple: SpaceTuple, id: Option<Id>) -> Self {
        assert!(
            self.tuple_dim(tuple).is_some(),
            "tuple is not present in this space"
        );
        crate::cow::make_mut(&mut self.0)
            .tuple_mut_for_write(tuple)
            .id = id;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'name>(
        self,
        dimension: SpaceDim,
        position: usize,
        id: impl IntoIdArg<'name>,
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
    fn set_dim_id_option(mut self, dimension: SpaceDim, position: usize, id: Option<Id>) -> Self {
        self.set_dim_id_option_mut(dimension, position, id);
        self
    }

    fn set_dim_id_option_mut(&mut self, dimension: SpaceDim, position: usize, id: Option<Id>) {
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
                    nested.set_dim_id_option_mut(SpaceDim::Param, position, id.clone());
                }
            }
        }
        inner
            .dims_mut(dimension)
            .expect("validated dimension category")
            .set(position, id);
    }
    pub(crate) fn reset_dim_ids(mut self, dimension: SpaceDim) -> Self {
        assert!(
            self.dim(dimension).is_some(),
            "dimension category is invalid for this space"
        );
        if self.is_params() && dimension == SpaceDim::Set {
            return self;
        }
        crate::cow::make_mut(&mut self.0)
            .dims_mut(dimension)
            .expect("validated dimension category")
            .entries
            .clear();
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `nested` is not map-shaped, or `tuple` is absent or incompatible.
    pub fn set_nested(mut self, tuple: SpaceTuple, nested: Space) -> Self {
        self.ctx().assert_same(nested.ctx());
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
            SpaceKind::Map { domain, range } => SparseIds::concat(&domain.dims, &range.dims),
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
    fn reset_nested_tuple(mut self, tuple: SpaceTuple) -> Self {
        assert!(
            self.tuple(tuple).is_some(),
            "tuple is not present in this space"
        );
        let tuple = crate::cow::make_mut(&mut self.0)
            .tuple_mut(tuple)
            .expect("validated tuple");
        tuple.id = None;
        tuple.nested = None;
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the dimension category or insertion position is invalid, or the resulting size overflows.
    pub fn insert_dims(mut self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        self.insert_dims_mut(dimension, position, count);
        self
    }

    pub(crate) fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let size = self
            .dim(dimension)
            .expect("dimension category is invalid for this space");
        let affected_tuple = (dimension != SpaceDim::Param)
            .then(|| Self::tuple_for_dim(dimension).expect("validated dimension"));
        if count == 0 {
            if self.is_named_or_nested(dimension) {
                let tuple = crate::cow::make_mut(&mut self.0)
                    .tuple_mut_for_write(affected_tuple.expect("named tuple"));
                tuple.id = None;
                tuple.nested = None;
            }
            return;
        }
        assert!(position <= size, "dimension position out of bounds");
        self.ctx().record_op();
        let inner = crate::cow::make_mut(&mut self.0);
        if let Some(tuple) = affected_tuple {
            let tuple = inner.tuple_mut_for_write(tuple);
            tuple.id = None;
            tuple.nested = None;
        }
        inner
            .dims_mut(dimension)
            .expect("validated dimension category")
            .insert_empty(position, count);
        if dimension == SpaceDim::Param {
            for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
                if let Some(nested) = inner
                    .tuple_mut(tuple)
                    .and_then(|tuple| tuple.nested.as_mut())
                {
                    nested.insert_dims_mut(SpaceDim::Param, position, count);
                }
            }
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the dimension category or removal range is invalid.
    pub fn drop_dims(mut self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        self.drop_dims_mut(dimension, position, count);
        self
    }

    // The rectangular matrix preimage changes C's set arity in place.
    pub(crate) fn truncate_set_dims_preserving_tuple(&mut self, count: usize) {
        let SpaceKind::Set(tuple) = &mut crate::cow::make_mut(&mut self.0).kind else {
            unreachable!("matrix preimage requires a set tuple");
        };
        tuple.dims.drop_range(count, tuple.dims.len - count);
    }

    pub(crate) fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let size = self
            .dim(dimension)
            .expect("dimension category is invalid for this space");
        let affected_tuple = (dimension != SpaceDim::Param)
            .then(|| Self::tuple_for_dim(dimension).expect("validated dimension"));
        if count == 0 {
            if self.is_named_or_nested(dimension) {
                let tuple = crate::cow::make_mut(&mut self.0)
                    .tuple_mut_for_write(affected_tuple.expect("named tuple"));
                tuple.id = None;
                tuple.nested = None;
            }
            return;
        }
        let end = position
            .checked_add(count)
            .expect("dimension range overflow");
        assert!(end <= size, "dimension range out of bounds");
        let inner = crate::cow::make_mut(&mut self.0);
        if let Some(tuple) = affected_tuple {
            let tuple = inner.tuple_mut_for_write(tuple);
            tuple.id = None;
            tuple.nested = None;
        }
        inner
            .dims_mut(dimension)
            .expect("validated dimension category")
            .drop_range(position, count);
        if dimension == SpaceDim::Param {
            for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
                if let Some(nested) = inner
                    .tuple_mut(tuple)
                    .and_then(|tuple| tuple.nested.as_mut())
                {
                    nested.drop_dims_mut(SpaceDim::Param, position, count);
                }
            }
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if either dimension category or range is invalid, or if nonzero dimensions are
    /// moved between distinct positions in the same category.
    pub fn move_dims(
        mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) -> Self {
        self.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        self
    }

    pub(crate) fn move_dims_mut(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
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
            if self.is_named_or_nested(source) || self.is_named_or_nested(destination) {
                let inner = crate::cow::make_mut(&mut self.0);
                for tuple in [source_tuple, destination_tuple].into_iter().flatten() {
                    let tuple = inner.tuple_mut_for_write(tuple);
                    tuple.id = None;
                    tuple.nested = None;
                }
            }
            return;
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
            !same || destination_position == source_position,
            "moving dimensions within the same category is unsupported"
        );

        let inner = crate::cow::make_mut(&mut self.0);
        for tuple in [source_tuple, destination_tuple].into_iter().flatten() {
            let tuple = inner.tuple_mut_for_write(tuple);
            tuple.id = None;
            tuple.nested = None;
        }
        if same {
            return;
        }
        let moved = inner
            .dims_mut(source)
            .expect("validated source")
            .take_range(source_position, count);
        inner
            .dims_mut(destination)
            .expect("validated destination")
            .insert(destination_position, moved);
        if source == SpaceDim::Param || destination == SpaceDim::Param {
            let parameters = inner.params.clone();
            for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
                if let Some(nested) = inner
                    .tuple_mut(tuple)
                    .and_then(|tuple| tuple.nested.as_mut())
                {
                    replace_parameters_mut(nested, &parameters);
                }
            }
        }
    }

    #[must_use]
    pub fn dim_name(&self, dimension: SpaceDim, position: usize) -> Option<&str> {
        self.dim_id(dimension, position).and_then(Id::name)
    }

    #[must_use]
    pub fn has_dim_id(&self, dimension: SpaceDim, position: usize) -> bool {
        self.dim_id(dimension, position).is_some()
    }

    #[must_use]
    pub fn has_dim_name(&self, dimension: SpaceDim, position: usize) -> bool {
        self.dim_name(dimension, position).is_some()
    }

    #[must_use]
    pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool {
        self.tuple_id(tuple).is_some()
    }

    #[must_use]
    pub fn domain_tuple_id(&self) -> Option<&Id> {
        self.tuple_id(SpaceTuple::In)
    }

    #[must_use]
    pub fn range_tuple_id(&self) -> Option<&Id> {
        self.tuple_id(SpaceTuple::Out)
    }

    #[must_use]
    pub fn has_domain_tuple_id(&self) -> bool {
        self.domain_tuple_id().is_some()
    }

    #[must_use]
    pub fn has_range_tuple_id(&self) -> bool {
        self.range_tuple_id().is_some()
    }

    #[must_use]
    pub fn find_dim_by_id(&self, dimension: SpaceDim, id: &Id) -> Option<usize> {
        let count = self.dim(dimension)?;
        (0..count).find(|&position| self.dim_id(dimension, position) == Some(id))
    }

    #[must_use]
    pub fn find_dim_by_name(&self, dimension: SpaceDim, name: &str) -> Option<usize> {
        let count = self.dim(dimension)?;
        (0..count).find(|&position| self.dim_name(dimension, position) == Some(name))
    }

    #[must_use]
    pub fn has_equal_params(&self, other: &Self) -> bool {
        parameters_equal(self, other)
    }

    #[must_use]
    pub fn has_equal_tuples(&self, other: &Self) -> bool {
        match (&self.0.kind, &other.0.kind) {
            (SpaceKind::Params, SpaceKind::Params) => true,
            (SpaceKind::Set(a), SpaceKind::Set(b)) => tuple_eq(a, b),
            (
                SpaceKind::Map {
                    domain: ld,
                    range: lr,
                },
                SpaceKind::Map {
                    domain: rd,
                    range: rr,
                },
            ) => tuple_eq(ld, rd) && tuple_eq(lr, rr),
            _ => false,
        }
    }

    /// Whether the tuples and their individual variable identifiers match.
    /// Parameter identifiers and nested parameter metadata do not participate.
    #[allow(dead_code)] // Internal seam for relation algorithms.
    pub(crate) fn has_equal_ids(&self, other: &Self) -> bool {
        self.c_tuples()
            .into_iter()
            .zip(other.c_tuples())
            .all(|(left, right)| match (left, right) {
                (Some(left), Some(right)) => tuple_eq(left, right) && left.dims == right.dims,
                (None, None) => true,
                _ => false,
            })
    }

    /// The ordering of `isl_space_cmp`, which ignores tuple variable identifiers.
    #[allow(dead_code)] // Internal seam for relation algorithms.
    pub(crate) fn cmp(&self, other: &Self) -> Ordering {
        let [left_in, left_out] = self.c_tuples();
        let [right_in, right_out] = other.c_tuples();
        self.n_param()
            .cmp(&other.n_param())
            .then_with(|| cmp_tuple(left_in, right_in))
            .then_with(|| cmp_tuple(left_out, right_out))
            .then_with(|| cmp_sparse_ids(&self.0.params, &other.0.params))
    }

    /// Flatten parameters, tuples and local divisions into an anonymous set tuple.
    #[allow(dead_code)] // Internal seam for relation algorithms.
    pub(crate) fn underlying(self, n_div: usize) -> Self {
        let dimensions = self
            .c_tuples()
            .into_iter()
            .flatten()
            .try_fold(self.n_param(), |total, tuple| {
                total.checked_add(tuple.dims.len())
            })
            .and_then(|total| total.checked_add(n_div))
            .expect("dimension count overflow");
        self.ctx().set_space(0, dimensions).into_space()
    }

    // C represents absent input/output tuples using the static isl_id_none.
    // A present tuple with no identifier is distinct from an absent tuple.
    fn c_tuples(&self) -> [Option<&TupleRepr>; 2] {
        match &self.0.kind {
            SpaceKind::Params => [None, None],
            SpaceKind::Set(set) => [None, Some(set)],
            SpaceKind::Map { domain, range } => [Some(domain), Some(range)],
        }
    }

    #[must_use]
    pub fn tuple_is_equal(&self, tuple: SpaceTuple, other: &Self, other_tuple: SpaceTuple) -> bool {
        match (self.tuple(tuple), other.tuple(other_tuple)) {
            (Some(left), Some(right)) => tuple_eq(left, right),
            (None, None) => {
                self.is_params()
                    && other.is_params()
                    && tuple == SpaceTuple::Set
                    && other_tuple == SpaceTuple::Set
            }
            _ => false,
        }
    }

    #[must_use]
    pub(crate) fn is_wrapping(&self) -> bool {
        self.is_set() && self.nested(SpaceTuple::Set).is_some()
    }

    #[must_use]
    pub(crate) fn domain_is_wrapping(&self) -> bool {
        self.is_map() && self.nested(SpaceTuple::In).is_some()
    }

    #[must_use]
    pub(crate) fn range_is_wrapping(&self) -> bool {
        self.is_map() && self.nested(SpaceTuple::Out).is_some()
    }

    #[must_use]
    pub(crate) fn is_product(&self) -> bool {
        if self.is_set() {
            self.is_wrapping()
        } else {
            self.domain_is_wrapping() && self.range_is_wrapping()
        }
    }

    #[must_use]
    pub fn is_domain_of(&self, other: &Self) -> bool {
        other.is_map()
            && self.is_set()
            && self.has_equal_params(other)
            && self.tuple_is_equal(SpaceTuple::Set, other, SpaceTuple::In)
    }

    #[must_use]
    pub fn is_range_of(&self, other: &Self) -> bool {
        other.is_map()
            && self.is_set()
            && self.has_equal_params(other)
            && self.tuple_is_equal(SpaceTuple::Set, other, SpaceTuple::Out)
    }

    #[must_use]
    pub(crate) fn can_curry(&self) -> bool {
        self.domain_is_wrapping()
    }

    #[must_use]
    pub(crate) fn can_uncurry(&self) -> bool {
        self.range_is_wrapping()
    }

    #[must_use]
    pub(crate) fn can_range_curry(&self) -> bool {
        self.range_is_wrapping() && self.nested(SpaceTuple::Out).is_some_and(Space::can_curry)
    }

    #[must_use]
    pub(crate) fn can_zip(&self) -> bool {
        self.is_product() && self.is_map()
    }

    /// # Panics
    ///
    /// Panics if the dimension category is invalid or the new dimension count overflows.
    #[must_use]
    #[track_caller]
    pub fn add_dims(self, dimension: SpaceDim, count: usize) -> Self {
        let position = self
            .dim(dimension)
            .expect("dimension category is invalid for this space");
        self.insert_dims(dimension, position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_all_params(self) -> Self {
        let n = self.n_param();
        self.drop_dims(SpaceDim::Param, 0, n)
    }

    #[must_use]
    #[track_caller]
    pub fn add_param<'name>(self, id: impl IntoIdArg<'name>) -> Self {
        let id = id.into_id_arg().resolve(self.ctx());
        if self.find_dim_by_id(SpaceDim::Param, &id).is_some() {
            return self;
        }
        let position = self.n_param();
        self.insert_dims(SpaceDim::Param, position, 1)
            .set_dim_id(SpaceDim::Param, position, id)
    }

    /// Public parameter alignment. Both spaces must have only named parameters.
    ///
    /// # Panics
    ///
    /// Panics if the spaces belong to different contexts or have unnamed parameters.
    #[must_use]
    #[track_caller]
    pub fn align_params(self, model: &Self) -> Self {
        self.ctx().assert_same(model.ctx());
        assert!(
            self.has_named_params() && model.has_named_params(),
            "align_params requires named parameters on both spaces"
        );
        self.align_params_to_owned(model).0
    }

    #[must_use]
    pub(crate) fn has_named_params(&self) -> bool {
        self.n_param() == 0 || self.0.params.entries.len() == self.0.params.len
    }

    #[must_use]
    pub(crate) fn is_named_or_nested(&self, dimension: SpaceDim) -> bool {
        // The implicit isl_id_none marker is cleared by tuple dimension surgery.
        if self.is_params() && dimension == SpaceDim::Set {
            return true;
        }
        Self::tuple_for_dim(dimension)
            .and_then(|tuple| self.tuple(tuple))
            .is_some_and(|tuple| tuple.id.is_some() || tuple.nested.is_some())
    }

    #[must_use]
    #[track_caller]
    pub fn set_domain_tuple_id<'name>(self, id: impl IntoIdArg<'name>) -> Self {
        self.set_tuple_id(SpaceTuple::In, id)
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_id<'name>(self, id: impl IntoIdArg<'name>) -> Self {
        self.set_tuple_id(SpaceTuple::Out, id)
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn into_domain_map_raw(self) -> Self {
        assert!(self.is_set(), "from_domain requires a set space");
        if self.is_params() {
            return SetSpace::set_from_params(self).into_space();
        }
        let ctx = self.ctx().clone();
        let params = self.0.params.clone();
        let domain = match &self.0.kind {
            SpaceKind::Set(tuple) => tuple.clone(),
            _ => unreachable!(),
        };
        Self(crate::cow::new(SpaceInner {
            ctx,
            params,
            kind: SpaceKind::Map {
                domain,
                range: TupleRepr::anonymous(0),
            },
        }))
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn into_range_map_raw(self) -> Self {
        assert!(
            self.is_proper_set(),
            "from_range requires a proper set space"
        );
        let ctx = self.ctx().clone();
        let params = self.0.params.clone();
        let range = match &self.0.kind {
            SpaceKind::Set(tuple) => tuple.clone(),
            _ => unreachable!(),
        };
        Self(crate::cow::new(SpaceInner {
            ctx,
            params,
            kind: SpaceKind::Map {
                domain: TupleRepr::anonymous(0),
                range,
            },
        }))
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn domain_raw(self) -> Self {
        assert!(self.is_map(), "domain requires a map space");
        let ctx = self.ctx().clone();
        let params = self.0.params.clone();
        let domain = match &self.0.kind {
            SpaceKind::Map { domain, .. } => domain.clone(),
            _ => unreachable!(),
        };
        Self(crate::cow::new(SpaceInner {
            ctx,
            params,
            kind: SpaceKind::Set(domain),
        }))
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn result_set_space(&self) -> SetSpace {
        match SetSpace::try_from(self.clone()) {
            Ok(set) => set,
            Err(map) => MapSpace::from_known_shape(map).range(),
        }
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn range_raw(self) -> Self {
        assert!(self.is_map(), "range requires a map space");
        let ctx = self.ctx().clone();
        let params = self.0.params.clone();
        let range = match &self.0.kind {
            SpaceKind::Map { range, .. } => range.clone(),
            _ => unreachable!(),
        };
        Self(crate::cow::new(SpaceInner {
            ctx,
            params,
            kind: SpaceKind::Set(range),
        }))
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn join_raw(&self, right: &Self) -> Self {
        self.ctx().assert_same(right.ctx());
        assert!(
            self.has_equal_params(right),
            "join requires equal parameter spaces"
        );
        assert!(self.is_map() && right.is_map(), "join requires map spaces");
        assert!(
            self.tuple_is_equal(SpaceTuple::Out, right, SpaceTuple::In),
            "join requires matching left range and right domain tuples"
        );
        let ctx = self.ctx().clone();
        let params = self.0.params.clone();
        let (domain, _) = match &self.0.kind {
            SpaceKind::Map { domain, range } => (domain.clone(), range),
            _ => unreachable!(),
        };
        let (_, range) = match &right.0.kind {
            SpaceKind::Map { domain, range } => (domain, range.clone()),
            _ => unreachable!(),
        };
        Self(crate::cow::new(SpaceInner {
            ctx,
            params,
            kind: SpaceKind::Map { domain, range },
        }))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this space is not map-shaped.
    pub(crate) fn reverse(self) -> Self {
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
    pub(crate) fn wrap(self) -> Self {
        assert!(self.is_map(), "only a map space can be wrapped");
        let ctx = self.ctx().clone();
        let params = self.0.params.clone();
        let dims = match &self.0.kind {
            SpaceKind::Map { domain, range } => SparseIds::concat(&domain.dims, &range.dims),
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
    pub(crate) fn unwrap(self) -> Self {
        assert!(
            self.is_proper_set(),
            "only a proper set space can be unwrapped"
        );
        let nested = self
            .nested(SpaceTuple::Set)
            .cloned()
            .expect("set tuple is not wrapped");
        assert!(nested.is_map(), "wrapped tuple does not contain a map");
        nested
    }

    #[cfg(feature = "polynomial")]
    pub(crate) fn reset_user(self) -> crate::LimitResult<Self> {
        self.reset_user_ids(&mut None)
    }

    pub(crate) fn reset_user_ids(mut self, anonymous: &mut Option<Id>) -> crate::LimitResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let inner = crate::cow::make_mut(&mut self.0);
        let mut reset = |id: &mut Id| {
            if id.token().is_some() {
                *id = id.name().map_or_else(
                    || anonymous.get_or_insert_with(|| ctx.anonymous_id()).clone(),
                    |name| ctx.id(name),
                );
            }
        };
        for (_, id) in &mut inner.params.entries {
            ctx.check_tick()?;
            reset(id);
        }
        for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
            ctx.check_tick()?;
            if let Some(id) = inner.tuple_mut(tuple).and_then(|tuple| tuple.id.as_mut()) {
                reset(id);
            }
        }
        for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
            ctx.check_tick()?;
            if let Some(tuple) = inner.tuple_mut(tuple) {
                tuple.nested = tuple
                    .nested
                    .take()
                    .map(|nested| nested.reset_user_ids(anonymous))
                    .transpose()?;
            }
        }
        Ok(self)
    }

    pub(crate) fn replace_param_ids(&mut self, model: &Self) {
        replace_parameters_mut(self, &model.0.params);
    }

    /// Replace the domain metadata while preserving the expression's result tuple.
    pub(crate) fn replace_expression_domain(mut self, domain: &Self) -> Self {
        self.replace_param_ids(domain);
        if let SpaceKind::Set(tuple) = &domain.0.kind {
            let SpaceKind::Map { domain, .. } = &mut crate::cow::make_mut(&mut self.0).kind else {
                unreachable!("a set domain requires a map-shaped expression");
            };
            *domain = tuple.clone();
        }
        self
    }

    #[must_use]
    pub(crate) fn align_params_to(&self, model: &Self) -> (Self, Reordering) {
        self.clone().align_params_to_owned(model)
    }

    #[must_use]
    pub(crate) fn align_params_to_owned(mut self, model: &Self) -> (Self, Reordering) {
        let reordering = self.align_params_to_mut(model);
        (self, reordering)
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &Self) -> Reordering {
        self.ctx().assert_same(model.ctx());
        if self.0.params == model.0.params {
            return Reordering {
                source_len: self.n_param(),
                destination_len: self.n_param(),
                positions: (0..self.n_param()).collect(),
            };
        }
        let source_ids = named_parameters(self);
        let model_ids = named_parameters(model);
        let mut target = model_ids.clone();
        let positions = source_ids
            .iter()
            .map(|id| {
                if let Some(position) = model_ids.iter().position(|candidate| candidate == id) {
                    position
                } else {
                    let position = target.len();
                    target.push(id.clone());
                    position
                }
            })
            .collect::<Vec<_>>();
        let target_parameters = SparseIds::from_ids(target.clone());
        replace_parameters_mut(self, &target_parameters);
        Reordering {
            source_len: source_ids.len(),
            destination_len: target.len(),
            positions,
        }
    }

    fn tuple(&self, tuple: SpaceTuple) -> Option<&TupleRepr> {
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

impl SpaceInner {
    /// Writing tuple metadata or changing set dimensions clears the parameter-space marker.
    #[track_caller]
    fn tuple_mut_for_write(&mut self, tuple: SpaceTuple) -> &mut TupleRepr {
        if matches!(self.kind, SpaceKind::Params) && tuple == SpaceTuple::Set {
            self.kind = SpaceKind::Set(TupleRepr::anonymous(0));
        }
        self.tuple_mut(tuple)
            .expect("tuple is not present in this space")
    }

    fn tuple_mut(&mut self, tuple: SpaceTuple) -> Option<&mut TupleRepr> {
        match (&mut self.kind, tuple) {
            (SpaceKind::Set(set), SpaceTuple::Set) => Some(set),
            (SpaceKind::Map { domain, .. }, SpaceTuple::In) => Some(domain),
            (SpaceKind::Map { range, .. }, SpaceTuple::Out) => Some(range),
            _ => None,
        }
    }

    fn dims_mut(&mut self, dimension: SpaceDim) -> Option<&mut SparseIds> {
        match dimension {
            SpaceDim::Param => Some(&mut self.params),
            SpaceDim::Set => self.tuple_mut(SpaceTuple::Set).map(|tuple| &mut tuple.dims),
            SpaceDim::In => self.tuple_mut(SpaceTuple::In).map(|tuple| &mut tuple.dims),
            SpaceDim::Out => self.tuple_mut(SpaceTuple::Out).map(|tuple| &mut tuple.dims),
        }
    }
}

fn parameters_equal(left: &Space, right: &Space) -> bool {
    left.0.params == right.0.params
}
fn replace_parameters_mut(space: &mut Space, parameters: &SparseIds) {
    let inner = crate::cow::make_mut(&mut space.0);
    inner.params = parameters.clone();
    for tuple in [SpaceTuple::Set, SpaceTuple::In, SpaceTuple::Out] {
        if let Some(nested) = inner
            .tuple_mut(tuple)
            .and_then(|tuple| tuple.nested.as_mut())
        {
            replace_parameters_mut(nested, parameters);
        }
    }
}

fn named_parameters(space: &Space) -> Vec<Id> {
    assert_eq!(
        space.0.params.entries.len(),
        space.0.params.len,
        "parameter alignment requires named parameters"
    );
    space
        .0
        .params
        .entries
        .iter()
        .enumerate()
        .map(|(expected, (position, id))| {
            assert_eq!(
                *position, expected,
                "parameter alignment requires named parameters"
            );
            id.clone()
        })
        .collect()
}

impl PartialEq for Space {
    fn eq(&self, other: &Space) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.params == other.0.params && space_kind_eq(&self.0.kind, &other.0.kind))
    }
}

impl Eq for Space {}

impl Hash for Space {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.params.hash(state);
        hash_space_kind(&self.0.kind, state);
    }
}

fn hash_space_kind<H: Hasher>(kind: &SpaceKind, state: &mut H) {
    match kind {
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

fn hash_tuple<H: Hasher>(tuple: &TupleRepr, state: &mut H) {
    tuple.id.hash(state);
    tuple.dims.len().hash(state);
    match &tuple.nested {
        Some(nested) => {
            true.hash(state);
            hash_space_kind(&nested.0.kind, state);
        }
        None => false.hash(state),
    }
}

fn cmp_sparse_ids(left: &SparseIds, right: &SparseIds) -> Ordering {
    for ((left_pos, left_id), (right_pos, right_id)) in left.entries.iter().zip(&right.entries) {
        // A present ID sorts after a missing ID. If their positions differ,
        // the earlier entry is compared with a missing ID on the other side.
        let cmp = right_pos
            .cmp(left_pos)
            .then_with(|| left_id.cmp_c(right_id));
        if cmp != Ordering::Equal {
            return cmp;
        }
    }
    left.entries.len().cmp(&right.entries.len())
}

fn cmp_tuple(left: Option<&TupleRepr>, right: Option<&TupleRepr>) -> Ordering {
    left.map_or(0, |tuple| tuple.dims.len())
        .cmp(&right.map_or(0, |tuple| tuple.dims.len()))
        .then_with(|| match (left, right) {
            (Some(left), Some(right)) => {
                let by_id = match (&left.id, &right.id) {
                    (Some(left), Some(right)) => left.cmp_c(right),
                    (Some(_), None) => Ordering::Greater,
                    (None, Some(_)) => Ordering::Less,
                    (None, None) => Ordering::Equal,
                };
                by_id.then_with(|| match (&left.nested, &right.nested) {
                    (Some(left), Some(right)) => left.cmp(right),
                    (Some(_), None) => Ordering::Less,
                    (None, Some(_)) => Ordering::Greater,
                    (None, None) => Ordering::Equal,
                })
            }
            (None, Some(right)) => cmp_absent_tuple_id(right.id.as_ref()),
            (Some(left), None) => cmp_absent_tuple_id(left.id.as_ref()).reverse(),
            (None, None) => Ordering::Equal,
        })
}

fn cmp_absent_tuple_id(id: Option<&Id>) -> Ordering {
    match id {
        None => Ordering::Greater,
        Some(id) => {
            // The C marker isl_id_none is named "#none" with a null user pointer.
            // Keep it distinct from any user-provided identifier with that name.
            id.name().map_or(Ordering::Less, |name| {
                "#none".cmp(name).then(Ordering::Less)
            })
        }
    }
}

fn space_kind_eq(left: &SpaceKind, right: &SpaceKind) -> bool {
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

fn tuple_eq(left: &TupleRepr, right: &TupleRepr) -> bool {
    let ids_equal = match (&left.id, &right.id) {
        (Some(left), Some(right)) => left == right,
        (None, None) => true,
        _ => false,
    };
    let nested_equal = match (&left.nested, &right.nested) {
        (Some(left), Some(right)) => space_kind_eq(&left.0.kind, &right.0.kind),
        (None, None) => true,
        _ => false,
    };
    ids_equal && left.dims.len() == right.dims.len() && nested_equal
}
fn tuple_key_eq(
    left: &SpaceKind,
    left_projection: TupleKeyProjection,
    right: &SpaceKind,
    right_projection: TupleKeyProjection,
) -> bool {
    #[cfg(test)]
    TUPLE_KEY_EQUALITIES.with(|count| count.set(count.get() + 1));
    match (left_projection, right_projection, left, right) {
        (TupleKeyProjection::Full, TupleKeyProjection::Full, left, right) => {
            tuple_key_kind_eq(left, right)
        }
        (
            TupleKeyProjection::Domain,
            TupleKeyProjection::Domain,
            SpaceKind::Map {
                domain: left_domain,
                ..
            },
            SpaceKind::Map {
                domain: right_domain,
                ..
            },
        ) => tuple_key_tuple_eq(left_domain, right_domain),
        (
            TupleKeyProjection::Full,
            TupleKeyProjection::Domain,
            SpaceKind::Set(left),
            SpaceKind::Map { domain: right, .. },
        )
        | (
            TupleKeyProjection::Domain,
            TupleKeyProjection::Full,
            SpaceKind::Map { domain: left, .. },
            SpaceKind::Set(right),
        ) => tuple_key_tuple_eq(left, right),
        _ => false,
    }
}

fn tuple_key_kind_eq(left: &SpaceKind, right: &SpaceKind) -> bool {
    #[cfg(test)]
    TUPLE_KEY_EQUALITIES.with(|count| count.set(count.get() + 1));
    match (left, right) {
        (SpaceKind::Params, SpaceKind::Params) => true,
        (SpaceKind::Set(left), SpaceKind::Set(right)) => tuple_key_tuple_eq(left, right),
        (
            SpaceKind::Map {
                domain: left_domain,
                range: left_range,
            },
            SpaceKind::Map {
                domain: right_domain,
                range: right_range,
            },
        ) => {
            tuple_key_tuple_eq(left_domain, right_domain)
                && tuple_key_tuple_eq(left_range, right_range)
        }
        _ => false,
    }
}

fn tuple_key_tuple_eq(left: &TupleRepr, right: &TupleRepr) -> bool {
    let ids_equal = match (&left.id, &right.id) {
        (Some(left), Some(right)) => left == right,
        (None, None) => true,
        _ => false,
    };
    let nested_equal = match (&left.nested, &right.nested) {
        (Some(left), Some(right)) => tuple_key_kind_eq(&left.0.kind, &right.0.kind),
        (None, None) => true,
        _ => false,
    };
    ids_equal && left.dims.len() == right.dims.len() && nested_equal
}

fn hash_tuple_key<H: Hasher>(kind: &SpaceKind, projection: TupleKeyProjection, state: &mut H) {
    match (projection, kind) {
        (TupleKeyProjection::Full, kind) => hash_tuple_key_kind(kind, state),
        (TupleKeyProjection::Domain, SpaceKind::Map { domain, .. }) => {
            #[cfg(test)]
            TUPLE_KEY_HASHES.with(|count| count.set(count.get() + 1));
            0_u8.hash(state);
            hash_tuple_key_tuple(domain, state);
        }
        (TupleKeyProjection::Domain, _) => {
            unreachable!("only map spaces have a domain tuple key")
        }
    }
}

fn hash_tuple_key_kind<H: Hasher>(kind: &SpaceKind, state: &mut H) {
    #[cfg(test)]
    TUPLE_KEY_HASHES.with(|count| count.set(count.get() + 1));
    match kind {
        SpaceKind::Params => 2_u8.hash(state),
        SpaceKind::Set(tuple) => {
            0_u8.hash(state);
            hash_tuple_key_tuple(tuple, state);
        }
        SpaceKind::Map { domain, range } => {
            1_u8.hash(state);
            hash_tuple_key_tuple(domain, state);
            hash_tuple_key_tuple(range, state);
        }
    }
}

fn hash_tuple_key_tuple<H: Hasher>(tuple: &TupleRepr, state: &mut H) {
    tuple.id.hash(state);
    tuple.dims.len().hash(state);
    match &tuple.nested {
        Some(nested) => {
            true.hash(state);
            hash_tuple_key_kind(&nested.0.kind, state);
        }
        None => false.hash(state),
    }
}

impl fmt::Debug for Space {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Space")
            .field("parameters", &self.0.params)
            .field("kind", &SpaceKindDebug(&self.0.kind))
            .finish()
    }
}

struct SpaceKindDebug<'view>(&'view SpaceKind);

impl fmt::Debug for SpaceKindDebug<'_> {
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

/// A checked set-shaped space, including parameter domains.
#[derive(Clone)]
pub struct SetSpace {
    space: Space,
}

impl PartialEq for SetSpace {
    fn eq(&self, other: &SetSpace) -> bool {
        self.space == other.space
    }
}

impl Eq for SetSpace {}

impl Hash for SetSpace {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.space.hash(state);
    }
}

impl From<SetSpace> for Space {
    fn from(value: SetSpace) -> Self {
        value.into_space()
    }
}

impl AsRef<Space> for SetSpace {
    fn as_ref(&self) -> &Space {
        self.as_space()
    }
}

impl TryFrom<Space> for SetSpace {
    type Error = Space;
    fn try_from(space: Space) -> Result<Self, Space> {
        Self::try_from_space(space)
    }
}

impl From<SetDim> for SpaceDim {
    fn from(dim: SetDim) -> Self {
        match dim {
            SetDim::Param => Self::Param,
            SetDim::Set => Self::Set,
        }
    }
}

impl SetSpace {
    pub(crate) fn from_known_shape(space: Space) -> Self {
        Self::try_from_space(space).expect("expected set space")
    }

    #[must_use]
    pub fn n_param(&self) -> usize {
        self.space.n_param()
    }

    #[must_use]
    pub fn add_params(self, count: usize) -> Self {
        Self {
            space: self.space.add_dims(SpaceDim::Param, count),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_param_name<'a>(self, pos: usize, name: impl IntoName<'a>) -> Self {
        self.set_dim_name(SetDim::Param, pos, name)
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self {
        Self {
            space: self.space.set_dim_name(dim.into(), pos, name),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_param_id<'a>(self, pos: usize, id: impl IntoIdArg<'a>) -> Self {
        self.set_dim_id(SetDim::Param, pos, id)
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'a>(self, dim: SetDim, pos: usize, id: impl IntoIdArg<'a>) -> Self {
        Self {
            space: self.space.set_dim_id(dim.into(), pos, id),
        }
    }

    #[must_use]
    pub fn n_set(&self) -> usize {
        self.space.dim(SpaceDim::Set).unwrap_or_default()
    }

    #[must_use]
    pub fn add_set_dims(self, count: usize) -> Self {
        Self {
            space: self.space.add_dims(SpaceDim::Set, count),
        }
    }

    #[must_use]
    pub fn reset_tuple_id(self) -> Self {
        Self {
            space: self.space.reset_tuple_id(SpaceTuple::Set),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_name<'a>(self, name: impl IntoName<'a>) -> Self {
        Self {
            space: self.space.set_tuple_name(SpaceTuple::Set, name),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Self {
        Self {
            space: self.space.set_tuple_id(SpaceTuple::Set, id),
        }
    }

    /// Anonymous set space with complete parameter and set counts.
    #[must_use]
    pub fn anonymous(ctx: &Context, n_params: usize, n_set: usize) -> Self {
        ctx.set_space(n_params, n_set)
    }

    /// # Errors
    ///
    /// Returns `space` when it is not set-shaped.
    pub fn try_from_space(space: Space) -> Result<Self, Space> {
        if space.is_set() {
            Ok(Self { space })
        } else {
            Err(space)
        }
    }

    /// Typed refinement of [`Space::is_set`].
    #[must_use]
    pub const fn is_set(&self) -> bool {
        true
    }

    #[must_use]
    pub fn is_params(&self) -> bool {
        self.space.is_params()
    }

    #[must_use]
    pub fn is_proper_set(&self) -> bool {
        self.space.is_proper_set()
    }

    #[must_use]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.insert_dims(SpaceDim::Param, position, count),
        }
    }

    #[must_use]
    pub fn insert_set_dims(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.insert_dims(SpaceDim::Set, position, count),
        }
    }

    #[must_use]
    pub fn drop_params(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.drop_dims(SpaceDim::Param, position, count),
        }
    }

    #[must_use]
    pub fn drop_set_dims(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.drop_dims(SpaceDim::Set, position, count),
        }
    }

    #[must_use]
    pub fn as_space(&self) -> &Space {
        &self.space
    }

    #[must_use]
    pub fn into_space(self) -> Space {
        self.space
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.space.ctx()
    }

    #[must_use]
    pub fn is_wrapping(&self) -> bool {
        self.space.is_wrapping()
    }

    #[must_use]
    pub fn is_product(&self) -> bool {
        self.space.is_product()
    }

    #[must_use]
    #[track_caller]
    pub fn params(self) -> Space {
        self.space.params()
    }

    /// # Panics
    ///
    /// Panics unless `space` is parameter-only.
    #[must_use]
    #[track_caller]
    #[allow(clippy::needless_pass_by_value)] // Preserve the consuming public API.
    pub fn set_from_params(space: Space) -> Self {
        assert!(
            space.is_params(),
            "set_from_params requires a parameter space"
        );
        Self {
            space: Space(crate::cow::new(SpaceInner {
                ctx: space.ctx().clone(),
                params: space.0.params.clone(),
                kind: SpaceKind::Set(TupleRepr::anonymous(0)),
            })),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn unwrap(self) -> MapSpace {
        MapSpace {
            space: self.space.unwrap(),
        }
    }

    /// # Panics
    ///
    /// Panics unless this space wraps a map.
    #[must_use]
    #[track_caller]
    pub fn wrapped_reverse(self) -> Self {
        assert!(
            self.is_wrapping(),
            "wrapped_reverse requires a wrapping set space"
        );
        let nested = self
            .space
            .nested(SpaceTuple::Set)
            .expect("wrapping")
            .clone();
        let equal_tuples = nested.tuple_is_equal(SpaceTuple::In, &nested, SpaceTuple::Out);
        let reversed = nested.reverse();
        let mut result = self.space.set_nested(SpaceTuple::Set, reversed);
        if !equal_tuples {
            result = result.reset_tuple_id(SpaceTuple::Set);
        }
        // Refresh flat dim ids from nested after reverse.
        if let Some(nested) = result.nested(SpaceTuple::Set).cloned() {
            let n_in = nested.dim(SpaceDim::In).expect("in");
            let n_out = nested.dim(SpaceDim::Out).expect("out");
            for i in 0..n_in {
                let id = nested.dim_id(SpaceDim::In, i).cloned();
                result = result.set_dim_id_option(SpaceDim::Set, i, id);
            }
            for i in 0..n_out {
                let id = nested.dim_id(SpaceDim::Out, i).cloned();
                result = result.set_dim_id_option(SpaceDim::Set, n_in + i, id);
            }
        }
        Self { space: result }
    }

    /// # Panics
    ///
    /// Panics unless this space wraps a map.
    #[must_use]
    #[track_caller]
    pub fn factor_domain(self) -> Self {
        assert!(self.is_wrapping(), "factor_domain requires a wrapping set");
        let nested = self
            .space
            .nested(SpaceTuple::Set)
            .expect("wrapping")
            .clone();
        Self {
            space: nested.domain_raw(),
        }
    }

    /// # Panics
    ///
    /// Panics unless this space wraps a map.
    #[must_use]
    #[track_caller]
    pub fn factor_range(self) -> Self {
        assert!(self.is_wrapping(), "factor_range requires a wrapping set");
        let nested = self
            .space
            .nested(SpaceTuple::Set)
            .expect("wrapping")
            .clone();
        Self {
            space: nested.range_raw(),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Both operands must have a set tuple to construct the wrapped map.
    pub fn product(self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        assert!(
            self.is_proper_set() && other.is_proper_set(),
            "product requires proper set spaces"
        );
        // C set product = wrap(join(reverse(A_as_range_map), B_as_range_map)).
        let nest = self
            .space
            .into_range_map_raw()
            .reverse()
            .join_raw(&other.space.into_range_map_raw())
            .wrap();
        Self { space: nest }
    }

    #[must_use]
    #[track_caller]
    pub fn flatten(self) -> Self {
        let space = if self.space.nested(SpaceTuple::Set).is_some() {
            self.space.reset_nested_tuple(SpaceTuple::Set)
        } else {
            self.space
        };
        Self { space }
    }
}

/// A checked map-shaped space.
#[derive(Clone)]
pub struct MapSpace {
    space: Space,
}

impl PartialEq for MapSpace {
    fn eq(&self, other: &MapSpace) -> bool {
        self.space == other.space
    }
}

impl Eq for MapSpace {}

impl Hash for MapSpace {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.space.hash(state);
    }
}

impl From<MapSpace> for Space {
    fn from(value: MapSpace) -> Self {
        value.into_space()
    }
}

impl AsRef<Space> for MapSpace {
    fn as_ref(&self) -> &Space {
        self.as_space()
    }
}

impl TryFrom<Space> for MapSpace {
    type Error = Space;
    fn try_from(space: Space) -> Result<Self, Space> {
        Self::try_from_space(space)
    }
}

impl From<MapDim> for SpaceDim {
    fn from(dim: MapDim) -> Self {
        match dim {
            MapDim::Param => Self::Param,
            MapDim::In => Self::In,
            MapDim::Out => Self::Out,
        }
    }
}

impl MapSpace {
    pub(crate) fn from_known_shape(space: Space) -> Self {
        Self::try_from_space(space).expect("expected map space")
    }

    #[must_use]
    pub fn n_param(&self) -> usize {
        self.space.n_param()
    }

    #[must_use]
    pub fn add_params(self, count: usize) -> Self {
        Self {
            space: self.space.add_dims(SpaceDim::Param, count),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_param_name<'a>(self, pos: usize, name: impl IntoName<'a>) -> Self {
        self.set_dim_name(MapDim::Param, pos, name)
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_name<'a>(self, dim: MapDim, pos: usize, name: impl IntoName<'a>) -> Self {
        Self {
            space: self.space.set_dim_name(dim.into(), pos, name),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_param_id<'a>(self, pos: usize, id: impl IntoIdArg<'a>) -> Self {
        self.set_dim_id(MapDim::Param, pos, id)
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'a>(self, dim: MapDim, pos: usize, id: impl IntoIdArg<'a>) -> Self {
        Self {
            space: self.space.set_dim_id(dim.into(), pos, id),
        }
    }

    #[must_use]
    pub fn n_domain(&self) -> usize {
        self.space.dim(SpaceDim::In).unwrap_or_default()
    }

    #[must_use]
    pub fn add_domain_dims(self, count: usize) -> Self {
        Self {
            space: self.space.add_dims(SpaceDim::In, count),
        }
    }

    #[must_use]
    pub fn reset_domain_tuple_id(self) -> Self {
        Self {
            space: self.space.reset_tuple_id(SpaceTuple::In),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_domain_tuple_name<'a>(self, name: impl IntoName<'a>) -> Self {
        Self {
            space: self.space.set_tuple_name(SpaceTuple::In, name),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Self {
        Self {
            space: self.space.set_tuple_id(SpaceTuple::In, id),
        }
    }

    #[must_use]
    pub fn n_range(&self) -> usize {
        self.space.dim(SpaceDim::Out).unwrap_or_default()
    }

    #[must_use]
    pub fn add_range_dims(self, count: usize) -> Self {
        Self {
            space: self.space.add_dims(SpaceDim::Out, count),
        }
    }

    #[must_use]
    pub fn reset_range_tuple_id(self) -> Self {
        Self {
            space: self.space.reset_tuple_id(SpaceTuple::Out),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> Self {
        Self {
            space: self.space.set_tuple_name(SpaceTuple::Out, name),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Self {
        Self {
            space: self.space.set_tuple_id(SpaceTuple::Out, id),
        }
    }

    /// Anonymous map space with complete parameter, domain, and range counts.
    #[must_use]
    pub fn anonymous(ctx: &Context, n_params: usize, n_domain: usize, n_range: usize) -> Self {
        ctx.map_space(n_params, n_domain, n_range)
    }

    /// Refines a general space to a map space.
    ///
    /// # Errors
    ///
    /// Returns the original space if it is not map-shaped.
    pub fn try_from_space(space: Space) -> Result<Self, Space> {
        if space.is_map() {
            Ok(Self { space })
        } else {
            Err(space)
        }
    }

    /// Typed refinement of [`Space::is_map`].
    #[must_use]
    pub const fn is_map(&self) -> bool {
        true
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Both input spaces must be proper sets with matching parameters.
    pub fn from_domain_and_range(domain: SetSpace, range: SetSpace) -> Self {
        domain.ctx().assert_same(range.ctx());
        assert!(
            domain.is_proper_set() && range.is_proper_set(),
            "map construction requires proper set spaces"
        );
        assert!(
            domain.space.has_equal_params(&range.space),
            "from_domain_and_range requires equal parameters"
        );
        // C set spaces are maps with n_in = 0. reverse(set-as-range-map) yields domain=set.
        let left = domain.space.into_range_map_raw().reverse();
        let right = range.space.into_range_map_raw();
        Self {
            space: left.join_raw(&right),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// The input must be a proper set with a tuple to use as both domain and range.
    pub fn from_set(space: SetSpace) -> Self {
        // C map_from_set: map with equal domain and range tuples copied from set.
        let set = space.space;
        assert!(
            set.is_proper_set(),
            "map_from_set requires a proper set space"
        );
        let ctx = set.ctx().clone();
        let params = set.0.params.clone();
        let tuple = match &set.0.kind {
            SpaceKind::Set(t) => t.clone(),
            _ => unreachable!(),
        };
        Self {
            space: Space(crate::cow::new(SpaceInner {
                ctx,
                params,
                kind: SpaceKind::Map {
                    domain: tuple.clone(),
                    range: tuple,
                },
            })),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// The input must be a proper set with a domain tuple.
    pub fn from_domain(space: SetSpace) -> Self {
        assert!(
            space.is_proper_set(),
            "map construction requires a proper set space"
        );
        Self {
            space: space.space.into_domain_map_raw(),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// The input must be a proper set with a range tuple.
    pub fn from_range(space: SetSpace) -> Self {
        Self {
            space: space.space.into_range_map_raw(),
        }
    }

    #[must_use]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.insert_dims(SpaceDim::Param, position, count),
        }
    }

    #[must_use]
    pub fn insert_input_dims(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.insert_dims(SpaceDim::In, position, count),
        }
    }

    #[must_use]
    pub fn insert_output_dims(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.insert_dims(SpaceDim::Out, position, count),
        }
    }

    #[must_use]
    pub fn drop_params(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.drop_dims(SpaceDim::Param, position, count),
        }
    }

    #[must_use]
    pub fn drop_input_dims(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.drop_dims(SpaceDim::In, position, count),
        }
    }

    #[must_use]
    pub fn drop_output_dims(self, position: usize, count: usize) -> Self {
        Self {
            space: self.space.drop_dims(SpaceDim::Out, position, count),
        }
    }

    #[must_use]
    pub fn as_space(&self) -> &Space {
        &self.space
    }

    #[must_use]
    pub fn into_space(self) -> Space {
        self.space
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.space.ctx()
    }

    #[must_use]
    pub fn can_curry(&self) -> bool {
        self.space.can_curry()
    }

    #[must_use]
    pub fn can_uncurry(&self) -> bool {
        self.space.can_uncurry()
    }

    #[must_use]
    pub fn can_range_curry(&self) -> bool {
        self.space.can_range_curry()
    }

    #[must_use]
    pub fn can_zip(&self) -> bool {
        self.space.can_zip()
    }

    #[must_use]
    pub fn domain_is_wrapping(&self) -> bool {
        self.space.domain_is_wrapping()
    }

    #[must_use]
    pub fn range_is_wrapping(&self) -> bool {
        self.space.range_is_wrapping()
    }

    #[must_use]
    pub fn is_product(&self) -> bool {
        self.space.is_product()
    }

    #[must_use]
    #[track_caller]
    pub fn reverse(self) -> Self {
        Self {
            space: self.space.reverse(),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn wrap(self) -> SetSpace {
        SetSpace {
            space: self.space.wrap(),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn domain(self) -> SetSpace {
        SetSpace {
            space: self.space.domain_raw(),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn range(self) -> SetSpace {
        SetSpace {
            space: self.space.range_raw(),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn params(self) -> Space {
        self.space.params()
    }

    #[must_use]
    #[track_caller]
    pub fn join(self, right: Self) -> Self {
        Self {
            space: self.into_space().join_raw(&right.into_space()),
        }
    }

    /// # Panics
    ///
    /// Panics if the spaces belong to different contexts or have unequal parameters.
    #[must_use]
    #[track_caller]
    pub fn product(self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        // C: nest1 = wrap(join(reverse(domain(left)), domain(right))); same for ranges;
        // result = join(reverse(nest1), nest2). reverse on a set is range-map then reverse.
        let left = self.space;
        let right = other.space;
        assert!(
            left.has_equal_params(&right),
            "product requires equal parameters"
        );
        let nest1 = left
            .clone()
            .domain_raw()
            .into_range_map_raw()
            .reverse()
            .join_raw(&right.clone().domain_raw().into_range_map_raw())
            .wrap();
        let nest2 = left
            .range_raw()
            .into_range_map_raw()
            .reverse()
            .join_raw(&right.range_raw().into_range_map_raw())
            .wrap();
        Self {
            space: nest1
                .into_range_map_raw()
                .reverse()
                .join_raw(&nest2.into_range_map_raw()),
        }
    }

    /// # Panics
    ///
    /// Panics if the spaces belong to different contexts or have unequal parameters or range tuples.
    #[must_use]
    #[track_caller]
    pub fn domain_product(self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        let left = self.space;
        let right = other.space;
        assert!(
            left.has_equal_params(&right),
            "domain_product requires equal parameters"
        );
        assert!(
            left.tuple_is_equal(SpaceTuple::Out, &right, SpaceTuple::Out),
            "domain_product requires equal ranges"
        );
        let ran = left.clone().range_raw();
        let nest = left
            .domain_raw()
            .into_range_map_raw()
            .reverse()
            .join_raw(&right.domain_raw().into_range_map_raw())
            .wrap();
        Self {
            space: nest
                .into_range_map_raw()
                .reverse()
                .join_raw(&ran.into_range_map_raw()),
        }
    }

    /// # Panics
    ///
    /// Panics if the spaces belong to different contexts or have unequal parameters or domain tuples.
    #[must_use]
    #[track_caller]
    pub fn range_product(self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        let left = self.space;
        let right = other.space;
        assert!(
            left.has_equal_params(&right),
            "range_product requires equal parameters"
        );
        assert!(
            left.tuple_is_equal(SpaceTuple::In, &right, SpaceTuple::In),
            "range_product requires equal domains"
        );
        let dom = left.clone().domain_raw();
        let nest = left
            .range_raw()
            .into_range_map_raw()
            .reverse()
            .join_raw(&right.range_raw().into_range_map_raw())
            .wrap();
        Self {
            space: dom
                .into_range_map_raw()
                .reverse()
                .join_raw(&nest.into_range_map_raw()),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn domain_map(self) -> Self {
        // C: domain_map of A->B is [A->B] -> A
        let wrapped = self.space.clone().wrap();
        let domain = self.space.domain_raw();
        Self::from_domain_and_range(SetSpace { space: wrapped }, SetSpace { space: domain })
    }

    #[must_use]
    #[track_caller]
    pub fn range_map(self) -> Self {
        let wrapped = self.space.clone().wrap();
        let range = self.space.range_raw();
        Self::from_domain_and_range(SetSpace { space: wrapped }, SetSpace { space: range })
    }

    #[must_use]
    #[track_caller]
    pub fn flatten_domain(self) -> Self {
        let space = if self.space.nested(SpaceTuple::In).is_some() {
            self.space.reset_nested_tuple(SpaceTuple::In)
        } else {
            self.space
        };
        Self { space }
    }

    #[must_use]
    #[track_caller]
    pub fn flatten_range(self) -> Self {
        let space = if self.space.nested(SpaceTuple::Out).is_some() {
            self.space.reset_nested_tuple(SpaceTuple::Out)
        } else {
            self.space
        };
        Self { space }
    }

    /// # Panics
    ///
    /// Panics unless the domain wraps a map.
    #[must_use]
    #[track_caller]
    pub fn domain_factor_domain(self) -> Self {
        assert!(
            self.domain_is_wrapping(),
            "domain_factor_domain requires wrapping domain"
        );
        let nested = self.space.nested(SpaceTuple::In).expect("nested").clone();
        let n_in = nested.dim(SpaceDim::In).expect("in");
        let n_out = nested.dim(SpaceDim::Out).expect("out");
        let mut domain = self.space.drop_dims(SpaceDim::In, n_in, n_out);
        // restore domain tuple id/nested from nested domain
        if let Some(id) = nested.tuple_id(SpaceTuple::In).cloned() {
            domain = domain.set_tuple_id(SpaceTuple::In, id);
        } else {
            domain = domain.reset_tuple_id(SpaceTuple::In);
        }
        if let Some(n) = nested.nested(SpaceTuple::In).cloned() {
            domain = domain.set_nested(SpaceTuple::In, n);
        } else {
            domain = domain.clear_nested(SpaceTuple::In);
        }
        Self { space: domain }
    }

    /// # Panics
    ///
    /// Panics unless the domain wraps a map.
    #[must_use]
    #[track_caller]
    pub fn domain_factor_range(self) -> Self {
        assert!(
            self.domain_is_wrapping(),
            "domain_factor_range requires wrapping domain"
        );
        let nested = self.space.nested(SpaceTuple::In).expect("nested").clone();
        let n_in = nested.dim(SpaceDim::In).expect("in");
        let mut domain = self.space.drop_dims(SpaceDim::In, 0, n_in);
        if let Some(id) = nested.tuple_id(SpaceTuple::Out).cloned() {
            domain = domain.set_tuple_id(SpaceTuple::In, id);
        } else {
            domain = domain.reset_tuple_id(SpaceTuple::In);
        }
        if let Some(n) = nested.nested(SpaceTuple::Out).cloned() {
            domain = domain.set_nested(SpaceTuple::In, n);
        } else {
            domain = domain.clear_nested(SpaceTuple::In);
        }
        Self { space: domain }
    }

    /// # Panics
    ///
    /// Panics unless the range wraps a map.
    #[must_use]
    #[track_caller]
    pub fn range_factor_domain(self) -> Self {
        assert!(
            self.range_is_wrapping(),
            "range_factor_domain requires wrapping range"
        );
        let nested = self.space.nested(SpaceTuple::Out).expect("nested").clone();
        let n_in = nested.dim(SpaceDim::In).expect("in");
        let n_out = nested.dim(SpaceDim::Out).expect("out");
        let mut range = self.space.drop_dims(SpaceDim::Out, n_in, n_out);
        if let Some(id) = nested.tuple_id(SpaceTuple::In).cloned() {
            range = range.set_tuple_id(SpaceTuple::Out, id);
        } else {
            range = range.reset_tuple_id(SpaceTuple::Out);
        }
        if let Some(n) = nested.nested(SpaceTuple::In).cloned() {
            range = range.set_nested(SpaceTuple::Out, n);
        } else {
            range = range.clear_nested(SpaceTuple::Out);
        }
        Self { space: range }
    }

    /// # Panics
    ///
    /// Panics unless the range wraps a map.
    #[must_use]
    #[track_caller]
    pub fn range_factor_range(self) -> Self {
        assert!(
            self.range_is_wrapping(),
            "range_factor_range requires wrapping range"
        );
        let nested = self.space.nested(SpaceTuple::Out).expect("nested").clone();
        let n_in = nested.dim(SpaceDim::In).expect("in");
        let mut range = self.space.drop_dims(SpaceDim::Out, 0, n_in);
        if let Some(id) = nested.tuple_id(SpaceTuple::Out).cloned() {
            range = range.set_tuple_id(SpaceTuple::Out, id);
        } else {
            range = range.reset_tuple_id(SpaceTuple::Out);
        }
        if let Some(n) = nested.nested(SpaceTuple::Out).cloned() {
            range = range.set_nested(SpaceTuple::Out, n);
        } else {
            range = range.clear_nested(SpaceTuple::Out);
        }
        Self { space: range }
    }

    /// # Panics
    ///
    /// Panics unless both the domain and the range wrap maps.
    #[must_use]
    #[track_caller]
    pub fn factor_domain(self) -> Self {
        // map product factor domain: [A->B]->[C->D] -> A->C
        assert!(self.is_product() && self.as_space().is_map());
        self.domain_factor_domain().range_factor_domain()
    }

    /// # Panics
    ///
    /// Panics unless both the domain and the range wrap maps.
    #[must_use]
    #[track_caller]
    pub fn factor_range(self) -> Self {
        assert!(self.is_product() && self.as_space().is_map());
        self.domain_factor_range().range_factor_range()
    }

    /// # Panics
    ///
    /// Panics unless the domain wraps a map.
    #[must_use]
    #[track_caller]
    pub fn domain_wrapped_domain(self) -> SetSpace {
        assert!(self.domain_is_wrapping());
        SetSpace {
            space: self
                .space
                .nested(SpaceTuple::In)
                .expect("nested")
                .clone()
                .domain_raw(),
        }
    }

    /// # Panics
    ///
    /// Panics unless the domain wraps a map.
    #[must_use]
    #[track_caller]
    pub fn domain_wrapped_range(self) -> SetSpace {
        assert!(self.domain_is_wrapping());
        SetSpace {
            space: self
                .space
                .nested(SpaceTuple::In)
                .expect("nested")
                .clone()
                .range_raw(),
        }
    }

    /// # Panics
    ///
    /// Panics unless the range wraps a map.
    #[must_use]
    #[track_caller]
    pub fn range_wrapped_domain(self) -> SetSpace {
        assert!(self.range_is_wrapping());
        SetSpace {
            space: self
                .space
                .nested(SpaceTuple::Out)
                .expect("nested")
                .clone()
                .domain_raw(),
        }
    }

    /// # Panics
    ///
    /// Panics unless the range wraps a map.
    #[must_use]
    #[track_caller]
    pub fn range_wrapped_range(self) -> SetSpace {
        assert!(self.range_is_wrapping());
        SetSpace {
            space: self
                .space
                .nested(SpaceTuple::Out)
                .expect("nested")
                .clone()
                .range_raw(),
        }
    }

    /// # Panics
    ///
    /// Panics unless the domain wraps a map.
    #[must_use]
    #[track_caller]
    pub fn domain_reverse(self) -> Self {
        assert!(self.domain_is_wrapping());
        let nested = self.space.nested(SpaceTuple::In).expect("nested").clone();
        let equal = nested.tuple_is_equal(SpaceTuple::In, &nested, SpaceTuple::Out);
        let reversed = nested.reverse();
        let mut space = self.space.set_nested(SpaceTuple::In, reversed);
        if !equal {
            space = space.reset_tuple_id(SpaceTuple::In);
        }
        Self {
            space: copy_wrapped_dim_ids(space, SpaceTuple::In),
        }
    }

    /// # Panics
    ///
    /// Panics unless the range wraps a map.
    #[must_use]
    #[track_caller]
    pub fn range_reverse(self) -> Self {
        assert!(self.range_is_wrapping());
        let nested = self.space.nested(SpaceTuple::Out).expect("nested").clone();
        let equal = nested.tuple_is_equal(SpaceTuple::In, &nested, SpaceTuple::Out);
        let reversed = nested.reverse();
        let mut space = self.space.set_nested(SpaceTuple::Out, reversed);
        if !equal {
            space = space.reset_tuple_id(SpaceTuple::Out);
        }
        Self {
            space: copy_wrapped_dim_ids(space, SpaceTuple::Out),
        }
    }

    /// # Panics
    ///
    /// Panics unless the domain wraps a map.
    #[must_use]
    #[track_caller]
    pub fn curry(self) -> Self {
        assert!(self.can_curry(), "space cannot be curried");
        // (A -> B) -> C  =>  A -> (B -> C)
        let dom = self.space.clone().domain_raw().unwrap(); // map A->B
        let ran = self.space.range_raw();
        let dom_dom = dom.clone().domain_raw();
        let dom_ran = dom.range_raw();
        let ran = dom_ran
            .into_domain_map_raw()
            .join_raw(&ran.into_range_map_raw())
            .wrap();
        Self {
            space: dom_dom
                .into_domain_map_raw()
                .join_raw(&ran.into_range_map_raw()),
        }
    }

    /// # Panics
    ///
    /// Panics unless the range wraps a map.
    #[must_use]
    #[track_caller]
    pub fn uncurry(self) -> Self {
        assert!(self.can_uncurry(), "space cannot be uncurried");
        // A -> (B -> C) => (A -> B) -> C
        let dom = self.space.clone().domain_raw();
        let ran = self.space.range_raw().unwrap();
        let ran_dom = ran.clone().domain_raw();
        let ran_ran = ran.range_raw();
        let dom = dom
            .into_domain_map_raw()
            .join_raw(&ran_dom.into_range_map_raw())
            .wrap();
        Self {
            space: dom
                .into_domain_map_raw()
                .join_raw(&ran_ran.into_range_map_raw()),
        }
    }

    /// # Panics
    ///
    /// Panics unless the range wraps a map whose domain also wraps a map.
    #[must_use]
    #[track_caller]
    pub fn range_curry(self) -> Self {
        assert!(self.can_range_curry(), "space range cannot be curried");
        let nested = self.space.nested(SpaceTuple::Out).expect("nested").clone();
        let curried = MapSpace { space: nested }.curry().space;
        Self {
            space: self.space.set_nested(SpaceTuple::Out, curried),
        }
    }

    /// # Panics
    ///
    /// Panics unless both the domain and the range wrap maps.
    #[must_use]
    #[track_caller]
    pub fn zip(self) -> Self {
        assert!(self.can_zip(), "space cannot be zipped");
        // [A->B] -> [C->D] => [A->C] -> [B->D]
        let dom = self.space.clone().domain_raw().unwrap();
        let ran = self.space.range_raw().unwrap();
        let dom_dom = dom.clone().domain_raw();
        let dom_ran = dom.range_raw();
        let ran_dom = ran.clone().domain_raw();
        let ran_ran = ran.range_raw();
        let new_dom = dom_dom
            .into_domain_map_raw()
            .join_raw(&ran_dom.into_range_map_raw())
            .wrap();
        let new_ran = dom_ran
            .into_domain_map_raw()
            .join_raw(&ran_ran.into_range_map_raw())
            .wrap();
        Self {
            space: new_dom
                .into_domain_map_raw()
                .join_raw(&new_ran.into_range_map_raw()),
        }
    }
}

fn copy_wrapped_dim_ids(mut space: Space, tuple: SpaceTuple) -> Space {
    let Some(nested) = space.nested(tuple).cloned() else {
        return space;
    };
    let dim = match tuple {
        SpaceTuple::Set => SpaceDim::Set,
        SpaceTuple::In => SpaceDim::In,
        SpaceTuple::Out => SpaceDim::Out,
    };
    let n_in = nested.dim(SpaceDim::In).expect("in");
    let n_out = nested.dim(SpaceDim::Out).expect("out");
    for i in 0..n_in {
        let id = nested.dim_id(SpaceDim::In, i).cloned();
        space = space.set_dim_id_option(dim, i, id);
    }
    for i in 0..n_out {
        let id = nested.dim_id(SpaceDim::Out, i).cloned();
        space = space.set_dim_id_option(dim, n_in + i, id);
    }
    space
}

impl fmt::Debug for SetSpace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SetSpace").field(&self.space).finish()
    }
}

impl fmt::Debug for MapSpace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("MapSpace").field(&self.space).finish()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Reordering {
    pub(crate) source_len: usize,
    pub(crate) destination_len: usize,
    pub(crate) positions: Vec<usize>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::assert_panics;

    #[test]
    fn parameter_spaces_refine_as_sets_and_have_distinct_tuple_keys() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(2).set_dim_name(SpaceDim::Param, 0, "p");
            let other = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "q");
            let proper = ctx
                .set_space(2, 0)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "p");
            assert!(parameters.is_set());
            assert!(SetSpace::try_from_space(parameters.clone()).is_ok());
            assert_eq!(parameters.dim(SpaceDim::Set), Some(0));
            assert_eq!(parameters.tuple_dim(SpaceTuple::Set), Some(0));
            assert!(parameters.tuple_is_equal(SpaceTuple::Set, &other, SpaceTuple::Set));
            assert!(!parameters.tuple_is_equal(SpaceTuple::Set, &proper, SpaceTuple::Set));
            let key = parameters.tuple_key();
            let same_tuple = other.tuple_key();
            #[allow(clippy::mutable_key_type)] // TupleKey metadata is immutable through COW.
            let mut keys = std::collections::HashSet::new();
            keys.insert(key);
            assert!(keys.contains(&same_tuple));
            assert!(keys.insert(proper.tuple_key()));
            assert_eq!(keys.len(), 2);
        });
    }

    #[test]
    fn typed_map_constructors_preserve_map_shape() {
        Context::with(|ctx| {
            let params = SetSpace::try_from_space(ctx.params_space(0)).unwrap();
            let proper = SetSpace::anonymous(&ctx, 0, 0);
            assert!(params.is_params());
            assert!(!params.is_proper_set());
            assert!(proper.is_proper_set());
            assert_panics(|| {
                let _ = MapSpace::from_domain(params.clone());
            });
            assert_panics(|| {
                let _ = MapSpace::from_range(params.clone());
            });
            assert_panics(|| {
                let _ = MapSpace::from_set(params.clone());
            });
            assert_panics(|| {
                let _ = MapSpace::from_domain_and_range(params.clone(), proper.clone());
            });
            assert_panics(|| {
                let _ = params.product(proper);
            });
        });
    }
    fn dimension_name(space: &Space, dimension: SpaceDim, position: usize) -> Option<String> {
        space
            .dim_id(dimension, position)
            .and_then(|id| id.name().map(ToOwned::to_owned))
    }

    #[test]
    fn unnamed_high_arity_metadata_is_sparse_and_named_surgery_is_exact() {
        Context::with(|ctx| {
            for arity in [0, 1, 1_024, 1_000_000] {
                reset_metadata_bytes();
                let params = ctx.params_space(arity);
                let set = ctx.set_space(arity, arity).into_space();
                let map = ctx.map_space(arity, arity, arity).into_space();
                assert_eq!(params.n_param(), arity);
                assert_eq!(set.tuple_dim(SpaceTuple::Set), Some(arity));
                assert_eq!(map.tuple_dim(SpaceTuple::In), Some(arity));
                assert_eq!(map.tuple_dim(SpaceTuple::Out), Some(arity));
                assert_eq!(
                    metadata_bytes(),
                    0,
                    "unnamed arity {arity} allocated metadata entries"
                );
            }

            let mut one_name_bytes = None;
            for arity in [1, 1_024, 1_000_000] {
                reset_metadata_bytes();
                let named = ctx.set_space(0, arity).into_space().set_dim_name(
                    SpaceDim::Set,
                    arity - 1,
                    "last",
                );
                assert_eq!(
                    named.dim_id(SpaceDim::Set, arity - 1).and_then(Id::name),
                    Some("last")
                );
                let bytes = metadata_bytes();
                assert!(bytes > 0);
                if let Some(expected) = one_name_bytes {
                    assert_eq!(
                        bytes, expected,
                        "one named dimension must cost the same at every arity"
                    );
                } else {
                    one_name_bytes = Some(bytes);
                }
            }

            let sparse = ctx
                .set_space(0, 6)
                .into_space()
                .set_dim_name(SpaceDim::Set, 0, "first")
                .set_dim_name(SpaceDim::Set, 3, "middle")
                .set_dim_name(SpaceDim::Set, 5, "last")
                .insert_dims(SpaceDim::Set, 0, 1)
                .insert_dims(SpaceDim::Set, 4, 2)
                .drop_dims(SpaceDim::Set, 2, 2);
            assert_eq!(sparse.tuple_dim(SpaceTuple::Set), Some(7));
            assert_eq!(
                dimension_name(&sparse, SpaceDim::Set, 1).as_deref(),
                Some("first")
            );
            assert_eq!(
                dimension_name(&sparse, SpaceDim::Set, 4).as_deref(),
                Some("middle")
            );
            assert_eq!(
                dimension_name(&sparse, SpaceDim::Set, 6).as_deref(),
                Some("last")
            );

            let nested = ctx
                .set_space(0, 2)
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "wrapped")
                .set_nested(SpaceTuple::Set, ctx.map_space(0, 1, 1).into_space())
                .insert_dims(SpaceDim::Set, 1, 0);
            assert!(nested.nested(SpaceTuple::Set).is_none());
            assert!(nested.tuple_id(SpaceTuple::Set).is_none());
            assert_eq!(nested.tuple_dim(SpaceTuple::Set), Some(2));
        });
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn flatten_resets_only_nested_tuple_identity_and_preserves_flat_metadata() {
        Context::with(|ctx| {
            let parameter = ctx.id("p");
            let input = ctx.id("x");
            let output = ctx.id("y");
            let inner = ctx
                .map_space(1, 1, 1)
                .into_space()
                .set_dim_id(SpaceDim::Param, 0, parameter.clone())
                .set_tuple_id(SpaceTuple::In, ctx.id("InnerDomain"))
                .set_tuple_id(SpaceTuple::Out, ctx.id("InnerRange"))
                .set_dim_id(SpaceDim::In, 0, input.clone())
                .set_dim_id(SpaceDim::Out, 0, output.clone());
            let wrapped_id = ctx.id("Wrapped");
            let wrapped = SetSpace::try_from(
                ctx.set_space(1, 2)
                    .set_dim_id(SetDim::Param, 0, parameter.clone())
                    .set_tuple_id(wrapped_id.clone())
                    .into_space()
                    .set_nested(SpaceTuple::Set, inner.clone()),
            )
            .unwrap();

            let retained = wrapped.clone();
            let retained_core = Rc::as_ptr(&retained.space.0);
            let flattened = wrapped.flatten();
            assert_ne!(Rc::as_ptr(&flattened.space.0), retained_core);
            assert!(flattened.as_space().tuple_id(SpaceTuple::Set).is_none());
            assert!(flattened.as_space().nested(SpaceTuple::Set).is_none());
            assert_eq!(
                flattened.as_space().dim_id(SpaceDim::Param, 0),
                Some(&parameter)
            );
            assert_eq!(flattened.as_space().dim_id(SpaceDim::Set, 0), Some(&input));
            assert_eq!(flattened.as_space().dim_id(SpaceDim::Set, 1), Some(&output));
            assert_eq!(
                retained.as_space().tuple_id(SpaceTuple::Set),
                Some(&wrapped_id)
            );
            assert!(retained.is_wrapping());

            let unique = SetSpace::try_from(
                ctx.set_space(0, 2)
                    .set_tuple_name("UniqueWrapped")
                    .into_space()
                    .set_nested(SpaceTuple::Set, ctx.map_space(0, 1, 1).into_space()),
            )
            .unwrap();
            let unique_core = Rc::as_ptr(&unique.space.0);
            let unique = unique.flatten();
            assert_eq!(Rc::as_ptr(&unique.space.0), unique_core);
            assert!(unique.as_space().tuple_id(SpaceTuple::Set).is_none());

            let domain_id = ctx.id("DomainWrap");
            let range_id = ctx.id("RangeWrap");
            let range_input = ctx.id("u");
            let range_output = ctx.id("v");
            let range_nested = ctx
                .map_space(1, 1, 1)
                .into_space()
                .set_dim_id(SpaceDim::Param, 0, parameter.clone())
                .set_dim_id(SpaceDim::In, 0, range_input.clone())
                .set_dim_id(SpaceDim::Out, 0, range_output.clone());
            let domain = SetSpace::try_from(
                ctx.set_space(1, 2)
                    .set_dim_id(SetDim::Param, 0, parameter.clone())
                    .set_tuple_id(domain_id.clone())
                    .into_space()
                    .set_nested(SpaceTuple::Set, inner),
            )
            .unwrap();
            let range = SetSpace::try_from(
                ctx.set_space(1, 2)
                    .set_dim_id(SetDim::Param, 0, parameter.clone())
                    .set_tuple_id(range_id.clone())
                    .into_space()
                    .set_nested(SpaceTuple::Set, range_nested),
            )
            .unwrap();
            let map = MapSpace::from_domain_and_range(domain, range);

            let flat_domain = map.clone().flatten_domain();
            assert!(flat_domain.as_space().tuple_id(SpaceTuple::In).is_none());
            assert!(flat_domain.as_space().nested(SpaceTuple::In).is_none());
            assert_eq!(
                flat_domain.as_space().tuple_id(SpaceTuple::Out),
                Some(&range_id)
            );
            assert!(flat_domain.as_space().nested(SpaceTuple::Out).is_some());
            assert_eq!(flat_domain.as_space().dim_id(SpaceDim::In, 0), Some(&input));
            assert_eq!(
                flat_domain.as_space().dim_id(SpaceDim::In, 1),
                Some(&output)
            );

            let flat_range = map.flatten_range();
            assert_eq!(
                flat_range.as_space().tuple_id(SpaceTuple::In),
                Some(&domain_id)
            );
            assert!(flat_range.as_space().nested(SpaceTuple::In).is_some());
            assert!(flat_range.as_space().tuple_id(SpaceTuple::Out).is_none());
            assert!(flat_range.as_space().nested(SpaceTuple::Out).is_none());
            assert_eq!(
                flat_range.as_space().dim_id(SpaceDim::Out, 0),
                Some(&range_input)
            );
            assert_eq!(
                flat_range.as_space().dim_id(SpaceDim::Out, 1),
                Some(&range_output)
            );

            let plain_id = ctx.id("Plain");
            let plain = ctx.set_space(0, 0).set_tuple_id(plain_id.clone());
            let plain_core = Rc::as_ptr(&plain.space.0);
            let plain = plain.flatten();
            assert_eq!(Rc::as_ptr(&plain.space.0), plain_core);
            assert_eq!(plain.as_space().tuple_id(SpaceTuple::Set), Some(&plain_id));

            let zero = SetSpace::try_from(
                ctx.set_space(0, 0)
                    .set_tuple_name("ZeroWrap")
                    .into_space()
                    .set_nested(SpaceTuple::Set, ctx.map_space(0, 0, 0).into_space()),
            )
            .unwrap()
            .flatten();
            assert_eq!(zero.as_space().dim(SpaceDim::Set), Some(0));
            assert!(zero.as_space().tuple_id(SpaceTuple::Set).is_none());
            assert!(zero.as_space().nested(SpaceTuple::Set).is_none());

            let left_id = ctx.id("left");
            let right_id = ctx.id("right");
            let left = ctx.set_space(0, 1).set_tuple_name("Left").set_dim_id(
                SetDim::Set,
                0,
                left_id.clone(),
            );
            let right = ctx.set_space(0, 1).set_tuple_name("Right").set_dim_id(
                SetDim::Set,
                0,
                right_id.clone(),
            );
            let product = left.clone().product(right.clone());
            assert_eq!(product.clone().factor_domain(), left);
            assert_eq!(product.clone().factor_range(), right);
            let product = SetSpace::try_from_space(
                product
                    .into_space()
                    .set_tuple_name(SpaceTuple::Set, "Product"),
            )
            .expect("named product")
            .flatten();
            assert!(!product.is_wrapping());
            assert!(product.as_space().tuple_id(SpaceTuple::Set).is_none());
            assert_eq!(product.as_space().dim_id(SpaceDim::Set, 0), Some(&left_id));
            assert_eq!(product.as_space().dim_id(SpaceDim::Set, 1), Some(&right_id));
        });
    }

    #[test]
    fn range_parameter_and_kind_comparisons_use_every_component() {
        assert_eq!(normalize_range(5, 1..4), (1, 3));
        assert_eq!(normalize_range(5, ..=2), (0, 3));
        assert_eq!(normalize_range(5, 2..), (2, 3));

        Context::with(|ctx| {
            let parameters = ctx
                .set_space(2, 0)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            assert!(parameters_equal(&parameters, &parameters));
            assert!(!parameters_equal(
                &parameters,
                &ctx.set_space(1, 0)
                    .into_space()
                    .set_dim_name(SpaceDim::Param, 0, "a")
            ));
            assert!(!parameters_equal(
                &parameters,
                &ctx.set_space(2, 0)
                    .into_space()
                    .set_dim_name(SpaceDim::Param, 0, "a")
                    .set_dim_name(SpaceDim::Param, 1, "other")
            ));

            let map = ctx
                .map_space(0, 1, 1)
                .into_space()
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

            let nested = ctx.map_space(0, 1, 1).into_space();
            let plain = ctx
                .set_space(0, 2)
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "S");
            let wrapped = plain.clone().set_nested(SpaceTuple::Set, nested);
            assert!(!space_kind_eq(&plain.0.kind, &wrapped.0.kind));
        });
    }

    #[test]
    fn parameter_moves_propagate_to_nested_spaces_and_preserve_order() {
        Context::with(|ctx| {
            let nested = ctx
                .map_space(2, 1, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            let outer = ctx
                .map_space(2, 2, 2)
                .into_space()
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

            assert_panics(|| {
                ctx.set_space(0, 5)
                    .into_space()
                    .move_dims(SpaceDim::Set, 3, SpaceDim::Set, 1, 2)
            });
        });
    }
    #[test]
    fn tuple_keys_ignore_only_parameters_and_dimension_metadata() {
        Context::with(|ctx| {
            let p = ctx.id("p");
            let q = ctx.id("q");
            let domain = ctx.id("D");
            let range = ctx.id("R");
            let left_nested = ctx
                .map_space(1, 1, 1)
                .into_space()
                .set_dim_id(SpaceDim::Param, 0, p.clone())
                .set_tuple_id(SpaceTuple::In, domain.clone())
                .set_tuple_id(SpaceTuple::Out, range.clone())
                .set_dim_name(SpaceDim::In, 0, "left-input");
            let right_nested = ctx
                .map_space(2, 1, 1)
                .into_space()
                .set_dim_id(SpaceDim::Param, 0, q.clone())
                .set_dim_id(SpaceDim::Param, 1, p.clone())
                .set_tuple_id(SpaceTuple::In, domain.clone())
                .set_tuple_id(SpaceTuple::Out, range)
                .set_dim_name(SpaceDim::In, 0, "right-input");
            let left = ctx
                .set_space(1, 2)
                .into_space()
                .set_dim_id(SpaceDim::Param, 0, p.clone())
                .set_nested(SpaceTuple::Set, left_nested);
            let right = ctx
                .set_space(2, 2)
                .into_space()
                .set_dim_id(SpaceDim::Param, 0, q)
                .set_dim_id(SpaceDim::Param, 1, p)
                .set_nested(SpaceTuple::Set, right_nested);
            assert!(left.tuple_key() == right.tuple_key());

            let hash = |key: &TupleKey| {
                let mut state = std::collections::hash_map::DefaultHasher::new();
                key.hash(&mut state);
                state.finish()
            };
            assert_eq!(hash(&left.tuple_key()), hash(&right.tuple_key()));

            let changed_nested = right
                .nested(SpaceTuple::Set)
                .expect("nested map")
                .clone()
                .set_tuple_id(SpaceTuple::Out, ctx.id("other-range"));
            let changed = right.clone().set_nested(SpaceTuple::Set, changed_nested);
            with_forced_tuple_key_collisions(|| {
                assert!(left.tuple_key() != changed.tuple_key());
            });

            let map = ctx
                .map_space(1, 1, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "ignored")
                .set_tuple_id(SpaceTuple::In, domain.clone())
                .set_tuple_id(SpaceTuple::Out, ctx.id("map-range"));
            let set = ctx
                .set_space(0, 1)
                .into_space()
                .set_tuple_id(SpaceTuple::Set, domain);
            assert!(map.domain_tuple_key() == set.tuple_key());
            assert_eq!(hash(&map.domain_tuple_key()), hash(&set.tuple_key()));
        });
    }

    #[test]
    fn structural_space_hash_ignores_tuple_dimension_identifiers_like_equality() {
        Context::with(|ctx| {
            let left = ctx
                .map_space(1, 1, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "param")
                .set_dim_name(SpaceDim::In, 0, "left-input")
                .set_dim_name(SpaceDim::Out, 0, "left-output");
            let right = ctx
                .map_space(1, 1, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "param")
                .set_dim_name(SpaceDim::In, 0, "right-input")
                .set_dim_name(SpaceDim::Out, 0, "right-output");
            assert_eq!(left, right);

            let hash = |space: &Space| {
                let mut state = std::collections::hash_map::DefaultHasher::new();
                space.hash(&mut state);
                state.finish()
            };
            assert_eq!(hash(&left), hash(&right));

            // Space equality and hashing depend solely on immutable tuple and dimension identity.
            #[allow(clippy::mutable_key_type)]
            let mut spaces = std::collections::HashSet::new();
            spaces.insert(left);
            assert!(spaces.contains(&right));
        });
    }

    #[test]
    fn structural_space_hash_ignores_nested_parameters_like_equality() {
        Context::with(|ctx| {
            let left = ctx
                .map_space(1, 1, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "p")
                .wrap();
            let mut right = left.clone();
            // Simulate a nested space whose parameters have not yet been synchronized
            // with its outer space. Tuple identity deliberately ignores these parameters.
            let nested = crate::cow::make_mut(&mut right.0)
                .tuple_mut(SpaceTuple::Set)
                .unwrap()
                .nested
                .as_mut()
                .unwrap();
            *nested = nested.clone().set_dim_name(SpaceDim::Param, 0, "q");
            assert_eq!(left, right);
            let hash = |space: &Space| {
                let mut state = std::collections::hash_map::DefaultHasher::new();
                space.hash(&mut state);
                state.finish()
            };
            assert_eq!(hash(&left), hash(&right));
            // Space equality and hashing depend solely on immutable tuple and dimension identity.
            #[allow(clippy::mutable_key_type)]
            let mut spaces = std::collections::HashSet::new();
            spaces.insert(left);
            assert!(spaces.contains(&right));
        });
    }

    #[test]
    fn space_helpers_match_c_fixture() {
        use std::fmt::Write;

        Context::with(|ctx| {
            let base = ctx
                .map_space(1, 1, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "p")
                .set_tuple_name(SpaceTuple::In, "D")
                .set_tuple_name(SpaceTuple::Out, "R")
                .set_dim_name(SpaceDim::In, 0, "x")
                .set_dim_name(SpaceDim::Out, 0, "y");
            let wrapped = base.clone().wrap();
            let mut drifted = wrapped.clone();
            let nested = crate::cow::make_mut(&mut drifted.0)
                .tuple_mut(SpaceTuple::Set)
                .unwrap()
                .nested
                .as_mut()
                .unwrap();
            *nested = nested.clone().set_dim_name(SpaceDim::Param, 0, "q");
            // Same order as run_space_helpers in c_structural_oracle.c.
            let spaces = [
                ctx.params_space(0),
                ctx.set_space(0, 0).into_space(),
                ctx.map_space(0, 0, 0).into_space(),
                ctx.map_space(0, 0, 0)
                    .into_space()
                    .set_tuple_name(SpaceTuple::In, "Z"),
                base.clone(),
                base.clone().insert_dims(SpaceDim::Param, 1, 1),
                base.clone().set_dim_name(SpaceDim::In, 0, "z"),
                wrapped.clone(),
                ctx.set_space(1, 2)
                    .into_space()
                    .set_dim_name(SpaceDim::Param, 0, "p")
                    .set_dim_name(SpaceDim::Set, 0, "x")
                    .set_dim_name(SpaceDim::Set, 1, "y"),
                drifted.clone(),
                ctx.params_space(2).set_dim_name(SpaceDim::Param, 0, "p"),
                ctx.params_space(2).set_dim_name(SpaceDim::Param, 1, "p"),
                base.set_tuple_name(SpaceTuple::Out, "S").wrap(),
                ctx.set_space(0, 0)
                    .into_space()
                    .set_tuple_name(SpaceTuple::Set, "Z"),
            ];

            let mut result = String::from("CMP\n");
            for left in &spaces {
                for right in &spaces {
                    result.push(match left.cmp(right) {
                        Ordering::Less => '-',
                        Ordering::Equal => '=',
                        Ordering::Greater => '+',
                    });
                }
                result.push('\n');
            }
            result.push_str("IDS\n");
            for left in &spaces {
                for right in &spaces {
                    write!(result, "{}", u8::from(left.has_equal_ids(right))).unwrap();
                }
                result.push('\n');
            }
            result.push_str("UNDERLYING\n");
            for n_div in [0, 2] {
                for (index, space) in spaces.iter().enumerate() {
                    let flattened = space.clone().underlying(n_div);
                    let dimensions = flattened.dim(SpaceDim::Set).unwrap();
                    let anonymous = ctx.set_space(0, dimensions).into_space();
                    write!(
                        result,
                        "{}{dimensions}:{}",
                        if index == 0 { "" } else { " " },
                        u8::from(flattened == anonymous && flattened.has_equal_ids(&anonymous))
                    )
                    .unwrap();
                }
                result.push('\n');
            }
            let hash = |space: &Space| {
                let mut state = std::collections::hash_map::DefaultHasher::new();
                space.hash(&mut state);
                state.finish()
            };
            writeln!(
                result,
                "HASH|{}{}",
                u8::from(wrapped == drifted),
                u8::from(hash(&wrapped) == hash(&drifted))
            )
            .unwrap();
            assert_eq!(
                result.trim_end(),
                include_str!("../tests/fixtures/space_helpers.txt").trim_end()
            );
        });
    }

    #[test]
    fn checked_space_algebra_round_trips_and_predicates() {
        Context::with(|ctx| {
            let a = SetSpace::anonymous(&ctx, 0, 2)
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "A");
            let b = SetSpace::anonymous(&ctx, 0, 3)
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "B");
            let a = SetSpace::try_from_space(a).unwrap();
            let b = SetSpace::try_from_space(b).unwrap();
            let map = MapSpace::from_domain_and_range(a.clone(), b.clone());
            assert_eq!(map.as_space().tuple_name(SpaceTuple::In), Some("A"));
            assert_eq!(map.as_space().tuple_name(SpaceTuple::Out), Some("B"));
            assert_eq!(map.clone().domain().as_space(), a.as_space());
            assert_eq!(map.clone().range().as_space(), b.as_space());

            let wrapped = map.clone().wrap();
            assert!(wrapped.is_wrapping());
            assert!(wrapped.as_space().is_product());
            let unwrapped = wrapped.clone().unwrap();
            assert_eq!(unwrapped.as_space(), map.as_space());

            // curry/uncurry
            let nested_dom = MapSpace::from_domain_and_range(a.clone(), b.clone());
            let c = SetSpace::anonymous(&ctx, 0, 1);
            let curried_src = MapSpace::from_domain_and_range(nested_dom.wrap(), c.clone());
            assert!(curried_src.can_curry());
            let curried = curried_src.clone().curry();
            assert!(curried.can_uncurry());
            let back = curried.uncurry();
            assert_eq!(back.as_space(), curried_src.as_space());

            // reverse
            let rev = map.clone().reverse();
            assert_eq!(rev.as_space().tuple_name(SpaceTuple::In), Some("B"));
            assert_eq!(rev.as_space().tuple_name(SpaceTuple::Out), Some("A"));
            assert_eq!(rev.reverse().as_space(), map.as_space());

            // product of sets
            let prod = a.clone().product(b.clone());
            assert!(prod.is_wrapping());
            assert_eq!(prod.clone().factor_domain().as_space(), a.as_space());
            assert_eq!(prod.factor_range().as_space(), b.as_space());

            // join
            let left = MapSpace::from_domain_and_range(a.clone(), b.clone());
            let right = MapSpace::from_domain_and_range(b.clone(), c.clone());
            let joined = left.join(right);
            assert_eq!(joined.as_space().tuple_name(SpaceTuple::In), Some("A"));
            assert_eq!(
                joined.clone().domain().as_space().dim(SpaceDim::Set),
                Some(2)
            );
            assert_eq!(joined.range().as_space().dim(SpaceDim::Set), Some(1));

            // map product / zip
            let left = MapSpace::from_domain_and_range(a.clone(), b.clone());
            let right = MapSpace::from_domain_and_range(
                ctx.set_space(0, 2).set_tuple_name("X"),
                ctx.set_space(0, 3).set_tuple_name("Y"),
            );
            let prod_map = left.product(right);
            assert!(prod_map.is_product());
            assert!(prod_map.can_zip());
            let zipped = prod_map.clone().zip();
            // zip is involution on products
            assert_eq!(zipped.zip().as_space(), prod_map.as_space());

            // align_params named
            let s1 = ctx
                .set_space(2, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "n")
                .set_dim_name(SpaceDim::Param, 1, "m");
            let s2 = ctx
                .set_space(2, 0)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "m")
                .set_dim_name(SpaceDim::Param, 1, "n");
            let aligned = s1.clone().align_params(&s2);
            assert_eq!(aligned.dim_name(SpaceDim::Param, 0), Some("m"));
            assert_eq!(aligned.dim_name(SpaceDim::Param, 1), Some("n"));

            // queries
            assert!(map.as_space().has_tuple_name(SpaceTuple::In));
            assert!(
                map.as_space().has_domain_tuple_id()
                    || map.as_space().has_tuple_name(SpaceTuple::In)
            );
            assert!(a.as_space().is_domain_of(map.as_space()));
            assert!(b.as_space().is_range_of(map.as_space()));
            assert!(!map.as_space().can_curry());
            assert_eq!(
                MapSpace::anonymous(&ctx, 1, 2, 3)
                    .as_space()
                    .dim(SpaceDim::In),
                Some(2)
            );
        });
    }
}
