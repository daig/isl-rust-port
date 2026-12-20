use crate::aff::parameters_match;
use crate::space::{TupleKey, normalize_range};
use crate::{Context, LimitResult, Space, SpaceDim};
use core::ops::RangeBounds;
use std::collections::{HashMap, hash_map::Entry};
use std::rc::Rc;

// Compare existing tuple-keyed entries independently of insertion order. Payloads must
// already be aligned to the same parameter space.
#[expect(
    clippy::mutable_key_type,
    reason = "tuple keys hash immutable space metadata"
)]
fn indexed_entries_equal<T>(
    left: &[T],
    left_index: &HashMap<TupleKey, usize>,
    right: &[T],
    right_index: &HashMap<TupleKey, usize>,
    mut equal: impl FnMut(&T, &T) -> bool,
) -> bool {
    left.len() == right.len()
        && left_index.iter().all(|(key, &left_position)| {
            right_index
                .get(key)
                .is_some_and(|&right_position| equal(&left[left_position], &right[right_position]))
        })
}

// Remove an entry and repair the index of the last entry moved into its slot.
#[expect(
    clippy::mutable_key_type,
    reason = "tuple keys hash immutable space metadata"
)]
fn remove_indexed_entry<T>(
    entries: &mut Vec<T>,
    index: &mut HashMap<TupleKey, usize>,
    position: usize,
    key: impl Fn(&T) -> TupleKey,
) -> T {
    let removed = entries.swap_remove(position);
    index.remove(&key(&removed));
    if let Some(moved) = entries.get(position) {
        *index.get_mut(&key(moved)).expect("missing indexed entry") = position;
    }
    removed
}

#[derive(Clone)]
struct UnionGroup<E> {
    domain_space: Space,
    entries: Vec<E>,
    index: HashMap<TupleKey, usize>,
}

#[derive(Clone)]
struct UnionMultiInner<E> {
    parameter_space: Space,
    len: usize,
    groups: Vec<UnionGroup<E>>,
    index: HashMap<TupleKey, usize>,
}

impl<E: UnionGroupEntry> UnionMultiInner<E> {
    fn remove_entry(&mut self, group_position: usize, position: usize) {
        let group = &mut self.groups[group_position];
        remove_indexed_entry(
            &mut group.entries,
            &mut group.index,
            position,
            UnionEntry::key,
        );
        self.len -= 1;
        if group.entries.is_empty() {
            remove_indexed_entry(&mut self.groups, &mut self.index, group_position, |group| {
                group.domain_space.tuple_key()
            });
        }
    }
}

struct GroupedUnionIter<'a, E> {
    groups: &'a [UnionGroup<E>],
    group: usize,
    entry: usize,
    remaining: usize,
}

impl<'a, E> GroupedUnionIter<'a, E> {
    fn new(groups: &'a [UnionGroup<E>], remaining: usize) -> Self {
        Self {
            groups,
            group: 0,
            entry: 0,
            remaining,
        }
    }
}

impl<E: Clone> Iterator for GroupedUnionIter<'_, E> {
    type Item = E;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(group) = self.groups.get(self.group) {
            if let Some(value) = group.entries.get(self.entry) {
                self.entry += 1;
                self.remaining -= 1;
                crate::cow::record_iterator_item();
                return Some(value.clone());
            }
            self.group += 1;
            self.entry = 0;
        }
        debug_assert_eq!(self.remaining, 0);
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<E: Clone> ExactSizeIterator for GroupedUnionIter<'_, E> {
    fn len(&self) -> usize {
        self.remaining
    }
}

impl<E: Clone> core::iter::FusedIterator for GroupedUnionIter<'_, E> {}

pub(crate) trait UnionEntry: Clone {
    fn ctx(&self) -> &Context;
    fn space(&self) -> &Space;
    fn key(&self) -> TupleKey {
        self.space().tuple_key()
    }
    fn is_empty(&self) -> bool;
    fn involves_nan(&self) -> bool {
        false
    }
    fn align_params_to(self, model: &Space) -> Self;
    fn drop_params(self, position: usize, count: usize) -> Self;
    fn plain_is_equal(&self, other: &Self) -> bool;
}

pub(crate) trait UnionMergeEntry: UnionEntry {
    fn merge_same_space_mut(&mut self, other: Self);
}

pub(crate) trait UnionGroupEntry: UnionEntry {
    fn domain_key(&self) -> TupleKey;
    fn domain_space(&self) -> Space;
    fn try_domains_are_disjoint(&self, other: &Self) -> LimitResult<bool>;
    fn try_merge_same_space_mut(&mut self, other: Self) -> LimitResult<()>;
}

// Use the original model so duplicate source IDs absent from it retain
// distinct appended positions, as in isl_parameter_alignment_reordering.
#[expect(
    clippy::mutable_key_type,
    reason = "tuple keys hash immutable space metadata"
)]
fn align_entries<E: UnionEntry>(
    entries: &mut Vec<E>,
    index: &mut HashMap<TupleKey, usize>,
    model: &Space,
) {
    *entries = core::mem::take(entries)
        .into_iter()
        .map(|entry| entry.align_params_to(model))
        .collect();
    *index = entries
        .iter()
        .enumerate()
        .map(|(position, entry)| (entry.key(), position))
        .collect();
}

fn aligned_parameter_space(parameter_space: &Space, model: &Space) -> Option<Space> {
    parameter_space.ctx().assert_same(model.ctx());
    (!parameters_match(parameter_space, model)).then(|| parameter_space.align_params_to(model).0)
}

#[derive(Clone)]
struct UnionSingleInner<E, M> {
    meta: M,
    parameter_space: Space,
    entries: Vec<E>,
    index: HashMap<TupleKey, usize>,
}

#[derive(Clone)]
pub(crate) struct UnionSingleCore<E, M = ()>(Rc<UnionSingleInner<E, M>>);

impl<E: UnionEntry, M: Clone + Eq> UnionSingleCore<E, M> {
    pub(crate) fn empty(meta: M, parameter_space: Space) -> Self {
        Self(crate::cow::new(UnionSingleInner {
            meta,
            parameter_space,
            entries: Vec::new(),
            index: HashMap::new(),
        }))
    }

    pub(crate) fn meta(&self) -> &M {
        &self.0.meta
    }
    pub(crate) fn ctx(&self) -> &Context {
        self.parameter_space().ctx()
    }
    pub(crate) fn parameter_space(&self) -> &Space {
        &self.0.parameter_space
    }
    pub(crate) fn len(&self) -> usize {
        self.0.entries.len()
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.0.entries.is_empty()
    }

    pub(crate) fn entries(&self) -> impl ExactSizeIterator<Item = E> + '_ {
        self.0
            .entries
            .iter()
            .cloned()
            .inspect(|_| crate::cow::record_iterator_item())
    }

    #[cfg(feature = "polynomial")]
    pub(crate) fn into_entries(self) -> Vec<E> {
        Rc::unwrap_or_clone(self.0).entries
    }

    pub(crate) fn entry_at_space(&self, space: &Space) -> Option<E> {
        self.ctx().assert_same(space.ctx());
        let position = *self.0.index.get(&space.tuple_key())?;
        Some(self.0.entries[position].clone())
    }

    #[track_caller]
    pub(crate) fn align_params_to(mut self, model: &Space) -> Self {
        self.align_params_to_mut(model);
        self
    }

    #[track_caller]
    pub(crate) fn align_params_to_mut(&mut self, model: &Space) {
        let Some(parameter_space) = aligned_parameter_space(self.parameter_space(), model) else {
            return;
        };
        let inner = crate::cow::make_mut(&mut self.0);
        align_entries(&mut inner.entries, &mut inner.index, model);
        inner.parameter_space = parameter_space;
    }

    #[cfg(feature = "polynomial")]
    #[track_caller]
    pub(crate) fn insert_separate_space(self, entry: E) -> Self {
        self.try_insert_separate_space(entry)
            .expect("cannot add union entry")
    }

    pub(crate) fn try_insert_separate_space(self, entry: E) -> LimitResult<Self> {
        self.ctx().assert_same(entry.ctx());
        self.ctx().check_tick()?;
        if entry.is_empty() {
            return Ok(self);
        }
        crate::relation::check_named_alignment(self.parameter_space(), entry.space());
        self.insert_with(entry, |_, _| {
            panic!("additional part must live on a separate domain space")
        })
    }

    pub(crate) fn insert_with<ErrType>(
        mut self,
        entry: E,
        merge: impl FnOnce(&mut E, E) -> Result<(), ErrType>,
    ) -> Result<Self, ErrType> {
        self.ctx().assert_same(entry.ctx());
        if entry.is_empty() {
            return Ok(self);
        }
        self = self.align_params_to(entry.space());
        let entry = entry.align_params_to(self.parameter_space());
        let key = entry.key();
        let inner = crate::cow::make_mut(&mut self.0);
        match inner.index.entry(key) {
            Entry::Vacant(slot) => {
                slot.insert(inner.entries.len());
                inner.entries.push(entry);
            }
            Entry::Occupied(slot) => {
                let position = *slot.get();
                merge(&mut inner.entries[position], entry)?;
                if inner.entries[position].is_empty() {
                    remove_indexed_entry(
                        &mut inner.entries,
                        &mut inner.index,
                        position,
                        UnionEntry::key,
                    );
                }
            }
        }
        Ok(self)
    }

    pub(crate) fn drop_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.parameter_space().n_param(), range);
        self.drop_param_range_mut(position, count);
        self
    }

    // Parameter deletion preserves tuple keys, but rebuild the index so its
    // key witnesses release the old parameter IDs.
    pub(crate) fn drop_param_range_mut(&mut self, position: usize, count: usize) {
        let inner = crate::cow::make_mut(&mut self.0);
        inner
            .parameter_space
            .drop_dims_mut(SpaceDim::Param, position, count);
        inner.entries = core::mem::take(&mut inner.entries)
            .into_iter()
            .map(|entry| entry.drop_params(position, count))
            .filter(|entry| !entry.is_empty())
            .collect();
        inner.index = inner
            .entries
            .iter()
            .enumerate()
            .map(|(i, entry)| (entry.key(), i))
            .collect();
    }

    pub(crate) fn reset_parameter_space(
        &mut self,
        parameters: Space,
        mut reset: impl FnMut(&mut E),
    ) {
        if parameters_match(self.parameter_space(), &parameters) {
            return;
        }
        let inner = crate::cow::make_mut(&mut self.0);
        for entry in &mut inner.entries {
            reset(entry);
        }
        inner.index = inner
            .entries
            .iter()
            .enumerate()
            .map(|(i, entry)| (entry.key(), i))
            .collect();
        inner.parameter_space = parameters;
    }

    pub(crate) fn involves_nan(&self) -> bool {
        self.0.entries.iter().any(E::involves_nan)
    }

    #[track_caller]
    pub(crate) fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if self.meta() != other.meta() {
            return false;
        }
        // C unions accept pointer aliases even when an entry contains NaN.
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.len() != other.len() {
            return false;
        }
        let left = self.clone().align_params_to(other.parameter_space());
        let right = other.clone().align_params_to(left.parameter_space());
        indexed_entries_equal(
            &left.0.entries,
            &left.0.index,
            &right.0.entries,
            &right.0.index,
            E::plain_is_equal,
        )
    }
}

impl<E: UnionMergeEntry, M: Clone + Eq> UnionSingleCore<E, M> {
    #[track_caller]
    pub(crate) fn insert_merging(self, entry: E) -> Self {
        self.insert_with(entry, |current, value| {
            current.merge_same_space_mut(value);
            LimitResult::Ok(())
        })
        .expect("cannot merge union entries")
    }
}

#[derive(Clone)]
pub(crate) struct UnionMultiCore<E>(Rc<UnionMultiInner<E>>);

impl<E: UnionGroupEntry> UnionMultiCore<E> {
    pub(crate) fn empty(parameter_space: Space) -> Self {
        Self(crate::cow::new(UnionMultiInner {
            parameter_space,
            len: 0,
            groups: Vec::new(),
            index: HashMap::new(),
        }))
    }

    pub(crate) fn ctx(&self) -> &Context {
        self.parameter_space().ctx()
    }
    pub(crate) fn parameter_space(&self) -> &Space {
        &self.0.parameter_space
    }
    pub(crate) fn len(&self) -> usize {
        self.0.len
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub(crate) fn group_count(&self) -> usize {
        self.0.groups.len()
    }

    pub(crate) fn entries(&self) -> impl ExactSizeIterator<Item = E> + '_ {
        GroupedUnionIter::new(&self.0.groups, self.len())
    }

    pub(crate) fn entry_at_space(&self, domain: &Space, space: &Space) -> Option<E> {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(space.ctx());
        let group = &self.0.groups[*self.0.index.get(&domain.tuple_key())?];
        let position = *group.index.get(&space.tuple_key())?;
        Some(group.entries[position].clone())
    }

    #[track_caller]
    pub(crate) fn align_params_to(self, model: &Space) -> Self {
        let Some(parameter_space) = aligned_parameter_space(self.parameter_space(), model) else {
            return self;
        };
        let mut inner = Rc::unwrap_or_clone(self.0);
        for group in &mut inner.groups {
            group.domain_space.align_params_to_mut(model);
            align_entries(&mut group.entries, &mut group.index, model);
        }
        inner.index = inner
            .groups
            .iter()
            .enumerate()
            .map(|(position, group)| (group.domain_space.tuple_key(), position))
            .collect();
        inner.parameter_space = parameter_space;
        Self(crate::cow::new(inner))
    }

    #[track_caller]
    pub(crate) fn insert_merging(self, value: E) -> Self {
        self.try_insert_merging(value)
            .expect("cannot add union entry")
    }

    pub(crate) fn try_insert_merging(mut self, value: E) -> LimitResult<Self> {
        self.ctx().assert_same(value.ctx());
        self.ctx().check_tick()?;
        if value.is_empty() {
            return Ok(self);
        }
        crate::relation::check_named_alignment(self.parameter_space(), value.space());
        self = self.align_params_to(value.space());
        let value = value.align_params_to(self.parameter_space());
        let domain_key = value.domain_key();
        let full_key = value.key();
        let inner = crate::cow::make_mut(&mut self.0);
        let group_position = match inner.index.entry(domain_key) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let position = inner.groups.len();
                entry.insert(position);
                inner.groups.push(UnionGroup {
                    domain_space: value.domain_space(),
                    index: HashMap::new(),
                    entries: Vec::new(),
                });
                position
            }
        };
        let group = &mut inner.groups[group_position];
        for entry in &group.entries {
            assert!(
                entry.space() == value.space() || entry.try_domains_are_disjoint(&value)?,
                "overlapping domain with another target"
            );
        }
        if let Some(&position) = group.index.get(&full_key) {
            group.entries[position].try_merge_same_space_mut(value)?;
            if group.entries[position].is_empty() {
                inner.remove_entry(group_position, position);
            }
        } else {
            group.index.insert(full_key, group.entries.len());
            group.entries.push(value);
            inner.len = inner
                .len
                .checked_add(1)
                .expect("union entry count overflow");
        }
        Ok(self)
    }

    pub(crate) fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.parameter_space().n_param(), range);
        let inner = Rc::unwrap_or_clone(self.0);
        let parameters = inner
            .parameter_space
            .drop_dims(SpaceDim::Param, position, count);
        inner
            .groups
            .into_iter()
            .flat_map(|group| group.entries)
            .map(|entry| entry.drop_params(position, count))
            .fold(Self::empty(parameters), Self::insert_merging)
    }

    #[track_caller]
    pub(crate) fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.len() != other.len() || self.group_count() != other.group_count() {
            return false;
        }
        let left = self.clone().align_params_to(other.parameter_space());
        let right = other.clone().align_params_to(left.parameter_space());
        indexed_entries_equal(
            &left.0.groups,
            &left.0.index,
            &right.0.groups,
            &right.0.index,
            |left, right| {
                indexed_entries_equal(
                    &left.entries,
                    &left.index,
                    &right.entries,
                    &right.index,
                    E::plain_is_equal,
                )
            },
        )
    }

    #[cfg(test)]
    pub(crate) fn remove_entry(&mut self, group: usize, position: usize) {
        crate::cow::make_mut(&mut self.0).remove_entry(group, position);
    }
}

macro_rules! union_methods {
    ($entry:ty) => {
        $crate::template::union::union_methods!($entry, is_empty);
    };
    ($entry:ty, $empty:ident) => {
        $crate::template::forward_methods! {
            fn ctx(&self) -> &crate::Context => self.core.ctx();

            fn parameter_space(&self) -> &crate::Space => self.core.parameter_space();

            #[allow(clippy::len_without_is_empty, reason="semantic emptiness can be interrupted")]
            fn len(&self) -> usize => self.core.len();

            fn $empty(&self) -> bool => self.core.is_empty();

            fn entries(&self) -> impl ExactSizeIterator<Item = $entry> + '_ => self.core.entries();

            /// Compare corresponding entries after aligning the parameter spaces.
            ///
            /// # Panics
            ///
            /// Panics if the operands belong to different contexts or the parameter
            /// spaces cannot be aligned by identifier.
            #[track_caller]
            fn plain_is_equal(&self, other: &Self) -> bool => self.core.plain_is_equal(&other.core);

            /// Align parameters to the model by identifier.
            ///
            /// # Panics
            ///
            /// Panics if contexts differ or parameters requiring alignment are unnamed.
            #[track_caller]
            fn align_params(self, model: &crate::Space) -> Self => Self { core: self.core.align_params_to(model) };

            /// Drop the selected parameter dimensions from each member.
            #[track_caller]
            fn drop_params(self, range: impl core::ops::RangeBounds<usize>) -> Self =>
                Self { core: self.core.drop_params(range) };
        }
    };
}
pub(crate) use union_methods;

macro_rules! impl_union_entry {
    ($entry:ty, $space:ident, $align:ident, $empty:ident; $($method:item),* $(,)?) => {
        impl $crate::template::union::UnionEntry for $entry {
            fn ctx(&self) -> &$crate::Context { self.ctx() }
            fn space(&self) -> &$crate::Space { self.$space() }
            fn is_empty(&self) -> bool { self.$empty() }
            fn align_params_to(self, model: &$crate::Space) -> Self { self.$align(model) }
            fn plain_is_equal(&self, other: &Self) -> bool { self.plain_is_equal(other) }
            $($method)*
        }
    };
    ($entry:ty, $space:ident, $align:ident, $($method:item),* $(,)?) => {
        $crate::template::union::impl_union_entry!($entry, $space, $align, is_empty; $($method),*);
    };
}
pub(crate) use impl_union_entry;
