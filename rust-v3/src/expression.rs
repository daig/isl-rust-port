use crate::aff::{domains_match, parameters_match};
use crate::space::{TupleKey, normalize_range};
use crate::{
    Aff, Context, Dyn, MapSpace, MultiAff, Set, SetSpace, Space, SpaceDim, SpaceTuple, TupleSpec,
};
use core::cell::OnceCell;
use core::fmt;
use core::marker::PhantomData;
use std::collections::HashMap;

use std::rc::Rc;

use core::ops::RangeBounds;
struct PwAffPieceCore<'id> {
    domain: Set<'id, Dyn>,
    value: Aff<'id, Dyn>,
}
impl<'id> Clone for PwAffPieceCore<'id> {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwAffInner<'id> {
    domain_space: Space<'id>,
    pieces: Vec<PwAffPieceCore<'id>>,
    disjoint: bool,
}
impl<'id> Clone for PwAffInner<'id> {
    fn clone(&self) -> Self {
        Self {
            domain_space: self.domain_space.clone(),
            pieces: self.pieces.clone(),
            disjoint: self.disjoint,
        }
    }
}

/// A scalar affine expression defined piecewise over an ordered set partition.
pub struct PwAff<'id, D = Dyn> {
    core: Rc<PwAffInner<'id>>,
    marker: PhantomData<fn() -> D>,
}

impl<'id, D> Clone for PwAff<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}
impl<'id, D> PwAff<'id, D> {
    fn transform<T>(
        mut self,
        update_space: impl FnOnce(&mut Space<'id>),
        mut update_piece: impl FnMut(&mut PwAffPieceCore<'id>),
    ) -> PwAff<'id, T> {
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.domain_space);
        for piece in &mut core.pieces {
            update_piece(piece);
        }
        PwAff {
            core: self.core,
            marker: PhantomData,
        }
    }

    fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = crate::cow::make_mut(&mut self.core);
        core.domain_space
            .insert_dims_mut(dimension, position, count);
        for piece in &mut core.pieces {
            piece.domain.insert_dims_mut(dimension, position, count);
            piece.value.insert_dims_mut(dimension, position, count);
        }
    }

    fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = crate::cow::make_mut(&mut self.core);
        core.domain_space.drop_dims_mut(dimension, position, count);
        for piece in &mut core.pieces {
            piece.domain.drop_dims_mut(dimension, position, count);
            piece.value.drop_dims_mut(dimension, position, count);
        }
    }

    fn move_dims_mut(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        let core = crate::cow::make_mut(&mut self.core);
        core.domain_space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        for piece in &mut core.pieces {
            piece.domain.move_dims_mut(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
            piece.value.move_dims_mut(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
        }
    }

    fn align_params_to_mut(&mut self, model: &Space<'id>) {
        if parameters_match(&self.core.domain_space, model) {
            return;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.domain_space.align_params_to_mut(model);
        for piece in &mut core.pieces {
            piece.domain.align_params_to_mut(model);
            piece.value.align_params_to_mut(model);
        }
    }

    fn retype<T>(self) -> PwAff<'id, T> {
        PwAff {
            core: self.core,
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec> PwAff<'id, D> {
    #[must_use]
    pub fn empty(space: SetSpace<'id, D>) -> Self {
        Self {
            core: crate::cow::new(PwAffInner {
                domain_space: space.into_space(),
                pieces: Vec::new(),
                disjoint: true,
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the affine value's runtime tuple does not match `D`.
    pub fn from_aff(value: Aff<'id, D>) -> Self {
        let checked = SetSpace::<D>::try_from_space(value.local_space().space().clone())
            .expect("affine tuple descriptor mismatch");
        let domain = Set::universe(checked);
        let space = SetSpace::<D>::try_from_space(value.local_space().space().clone())
            .expect("affine tuple descriptor mismatch");
        Self::empty(space).add_piece(domain, value).mark_disjoint()
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.domain_space.ctx()
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space<'id> {
        &self.core.domain_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.pieces.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.pieces.is_empty()
    }

    #[must_use]
    pub fn is_disjoint(&self) -> bool {
        self.core.disjoint
    }

    #[must_use]
    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<'id, D>, Aff<'id, D>)> + '_ {
        self.core.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone().retype(), piece.value.clone().retype())
        })
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set<'id, D>, value: Aff<'id, D>) -> Self {
        assert_eq!(
            self.domain_space(),
            domain.space(),
            "piece domain has a different space"
        );
        assert_eq!(
            self.domain_space(),
            value.local_space().space(),
            "piece value has a different domain"
        );
        let core = crate::cow::make_mut(&mut self.core);
        core.pieces.push(PwAffPieceCore {
            domain: domain.erase(),
            value: value.erase(),
        });
        core.disjoint = false;
        self
    }

    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).disjoint = true;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.domain_space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain is not set-shaped or the resulting dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> PwAff<'id, D::Weakened> {
        let position = self
            .domain_space()
            .dim(SpaceDim::Set)
            .expect("piecewise-affine domain must be set-shaped");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        self.transform(
            |space| space.insert_dims_mut(SpaceDim::Param, position, count),
            |piece| {
                piece
                    .domain
                    .insert_dims_mut(SpaceDim::Param, position, count);
                piece
                    .value
                    .insert_dims_mut(SpaceDim::Param, position, count);
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(self, position: usize, count: usize) -> PwAff<'id, D::Weakened> {
        self.transform(
            |space| space.insert_dims_mut(SpaceDim::Set, position, count),
            |piece| {
                piece.domain.insert_dims_mut(SpaceDim::Set, position, count);
                piece.value.insert_dims_mut(SpaceDim::Set, position, count);
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.domain_space().n_param(), range);
        self.transform(
            |space| space.drop_dims_mut(SpaceDim::Param, position, count),
            |piece| {
                piece.domain.drop_dims_mut(SpaceDim::Param, position, count);
                piece.value.drop_dims_mut(SpaceDim::Param, position, count);
            },
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain is not set-shaped or `range` is out of bounds.
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> PwAff<'id, D::Weakened> {
        let size = self
            .domain_space()
            .dim(SpaceDim::Set)
            .expect("piecewise-affine domain must be set-shaped");
        let (position, count) = normalize_range(size, range);
        self.transform(
            |space| space.drop_dims_mut(SpaceDim::Set, position, count),
            |piece| {
                piece.domain.drop_dims_mut(SpaceDim::Set, position, count);
                piece.value.drop_dims_mut(SpaceDim::Set, position, count);
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn move_params_to_domain(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> PwAff<'id, D::Weakened> {
        let (position, count) = normalize_range(self.domain_space().n_param(), source);
        self.transform(
            |space| {
                space.move_dims_mut(SpaceDim::Set, destination, SpaceDim::Param, position, count);
            },
            |piece| {
                piece.domain.move_dims_mut(
                    SpaceDim::Set,
                    destination,
                    SpaceDim::Param,
                    position,
                    count,
                );
                piece.value.move_dims_mut(
                    SpaceDim::Set,
                    destination,
                    SpaceDim::Param,
                    position,
                    count,
                );
            },
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain is not set-shaped or either source or destination is out of bounds.
    pub fn move_domain_to_params(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> PwAff<'id, D::Weakened> {
        let size = self
            .domain_space()
            .dim(SpaceDim::Set)
            .expect("piecewise-affine domain must be set-shaped");
        let (position, count) = normalize_range(size, source);
        self.transform(
            |space| {
                space.move_dims_mut(SpaceDim::Param, destination, SpaceDim::Set, position, count);
            },
            |piece| {
                piece.domain.move_dims_mut(
                    SpaceDim::Param,
                    destination,
                    SpaceDim::Set,
                    position,
                    count,
                );
                piece.value.move_dims_mut(
                    SpaceDim::Param,
                    destination,
                    SpaceDim::Set,
                    position,
                    count,
                );
            },
        )
    }

    pub(crate) fn align_params_to(mut self, model: &Space<'id>) -> Self {
        self.align_params_to_mut(model);
        self
    }

    fn union_add_same_space_mut(&mut self, other: Self) {
        assert_eq!(
            self.domain_space(),
            other.domain_space(),
            "piecewise affine domain spaces do not match"
        );
        assert!(
            self.core.pieces.iter().all(|left| {
                other
                    .core
                    .pieces
                    .iter()
                    .all(|right| left.domain.is_plainly_disjoint(&right.domain))
            }),
            "piecewise affine domains are not provably disjoint"
        );
        let other = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = crate::cow::make_mut(&mut self.core);
        core.pieces.extend(other.pieces);
        core.disjoint &= other.disjoint;
    }

    pub(crate) fn involves_nan(&self) -> bool {
        self.core.pieces.iter().any(|piece| piece.value.is_nan())
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.domain_space == other.core.domain_space
            && self.core.disjoint == other.core.disjoint
            && self.core.pieces.len() == other.core.pieces.len()
            && self
                .core
                .pieces
                .iter()
                .zip(&other.core.pieces)
                .all(|(left, right)| {
                    left.domain.plain_is_equal(&right.domain)
                        && left.value.plain_is_equal(&right.value)
                })
    }

    #[must_use]
    pub fn erase(self) -> PwAff<'id, Dyn> {
        self.retype()
    }
}

impl<D> fmt::Debug for PwAff<'_, D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwAff")
            .field("domain_space", &self.core.domain_space)
            .field("piece_count", &self.core.pieces.len())
            .field("disjoint", &self.core.disjoint)
            .finish_non_exhaustive()
    }
}

struct PwMultiAffPieceCore<'id> {
    domain: Set<'id, Dyn>,
    value: MultiAff<'id, Dyn, Dyn>,
}
impl<'id> Clone for PwMultiAffPieceCore<'id> {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwMultiAffInner<'id> {
    space: Space<'id>,
    pieces: Vec<PwMultiAffPieceCore<'id>>,
    explicit_domain: Option<Set<'id, Dyn>>,
    disjoint: bool,
}
impl<'id> Clone for PwMultiAffInner<'id> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            pieces: self.pieces.clone(),
            explicit_domain: self.explicit_domain.clone(),
            disjoint: self.disjoint,
        }
    }
}

/// A tuple-valued affine expression defined piecewise over one domain space.
pub struct PwMultiAff<'id, D = Dyn, R = Dyn> {
    core: Rc<PwMultiAffInner<'id>>,
    explicit_domain_view: OnceCell<Option<Set<'id, D>>>,
    marker: PhantomData<fn() -> R>,
}

impl<'id, D, R> Clone for PwMultiAff<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }
}
impl<'id, D, R> PwMultiAff<'id, D, R> {
    fn transform<T, U>(
        mut self,
        update_space: impl FnOnce(&mut Space<'id>),
        mut update_piece: impl FnMut(&mut PwMultiAffPieceCore<'id>),
        update_explicit_domain: impl FnOnce(&mut Option<Set<'id, Dyn>>),
    ) -> PwMultiAff<'id, T, U> {
        drop(self.explicit_domain_view.take());
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.space);
        for piece in &mut core.pieces {
            update_piece(piece);
        }
        update_explicit_domain(&mut core.explicit_domain);
        PwMultiAff {
            core: self.core,
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }

    fn retype<T, U>(self) -> PwMultiAff<'id, T, U> {
        PwMultiAff {
            core: self.core,
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> PwMultiAff<'id, D, R> {
    #[must_use]
    #[track_caller]
    pub fn empty(space: MapSpace<'id, D, R>, explicit_domain: Option<Set<'id, D>>) -> Self {
        let runtime = space.into_space();
        validate_explicit_domain(&runtime, explicit_domain.as_ref());
        let explicit_domain = explicit_domain.map(Set::erase);
        Self {
            core: crate::cow::new(PwMultiAffInner {
                space: runtime,
                pieces: Vec::new(),
                explicit_domain,
                disjoint: true,
            }),
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the value's runtime domain or range tuple does not match its type descriptor.
    pub fn from_multi_aff(value: MultiAff<'id, D, R>) -> Self {
        let space = value.space().clone();
        let domain = set_universe_for_map_domain::<D>(&space);
        let checked = MapSpace::<D, R>::try_from_space(space.clone())
            .expect("multi-affine tuple descriptor mismatch");
        let explicit_domain = (space.tuple_dim(SpaceTuple::Out) == Some(0)).then(|| domain.clone());
        Self::empty(checked, explicit_domain)
            .add_piece(domain, value)
            .mark_disjoint()
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        &self.core.space
    }

    #[must_use]
    pub fn explicit_domain(&self) -> Option<&Set<'id, D>> {
        self.explicit_domain_view
            .get_or_init(|| {
                self.core
                    .explicit_domain
                    .as_ref()
                    .map(|domain| domain.clone().retype())
            })
            .as_ref()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.pieces.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.pieces.is_empty() && self.core.explicit_domain.as_ref().is_none_or(Set::is_empty)
    }

    #[must_use]
    pub fn is_disjoint(&self) -> bool {
        self.core.disjoint
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<'id, D>, MultiAff<'id, D, R>)> + '_ {
        self.core.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone().retype(), piece.value.clone().retype())
        })
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set<'id, D>, value: MultiAff<'id, D, R>) -> Self {
        assert!(
            domains_match(self.space(), domain.space()),
            "piece domain does not match the expression domain"
        );
        assert_eq!(
            self.space(),
            value.space(),
            "piece has a different result space"
        );
        let core = crate::cow::make_mut(&mut self.core);
        core.pieces.push(PwMultiAffPieceCore {
            domain: domain.erase(),
            value: value.erase(),
        });
        core.disjoint = false;
        self
    }

    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).disjoint = true;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        self.transform(
            |space| space.drop_dims_mut(SpaceDim::Param, position, count),
            |piece| {
                piece.domain.drop_dims_mut(SpaceDim::Param, position, count);
                piece.value.drop_params_mut(position, count);
            },
            |domain| {
                if let Some(domain) = domain {
                    domain.drop_dims_mut(SpaceDim::Param, position, count);
                }
            },
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its domain tuple.
    pub fn drop_domain_dims(
        self,
        range: impl RangeBounds<usize>,
    ) -> PwMultiAff<'id, D::Weakened, R> {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("piecewise-multi-affine value must have a domain tuple");
        let (position, count) = normalize_range(size, range);
        self.transform(
            |space| space.drop_dims_mut(SpaceDim::In, position, count),
            |piece| {
                piece.domain.drop_dims_mut(SpaceDim::Set, position, count);
                piece.value.drop_domain_dims_mut(position, count);
            },
            |domain| {
                if let Some(domain) = domain {
                    domain.drop_dims_mut(SpaceDim::Set, position, count);
                }
            },
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn drop_range_dims(
        mut self,
        range: impl RangeBounds<usize>,
    ) -> PwMultiAff<'id, D, R::Weakened> {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("piecewise-multi-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        drop(self.explicit_domain_view.take());
        let core = crate::cow::make_mut(&mut self.core);
        core.space.drop_dims_mut(SpaceDim::Out, position, count);
        for piece in &mut core.pieces {
            piece.value.drop_range_dims_mut(position, count);
        }
        if size == count && core.explicit_domain.is_none() {
            core.explicit_domain = Some(union_piece_domains(&core.space, &core.pieces));
        }
        PwMultiAff {
            core: self.core,
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub(crate) fn align_params_to(self, model: &Space<'id>) -> Self {
        if parameters_match(self.space(), model) {
            return self;
        }
        self.transform(
            |space| {
                space.align_params_to_mut(model);
            },
            |piece| {
                piece.domain.align_params_to_mut(model);
                piece.value.align_params_to_mut(model);
            },
            |domain| {
                if let Some(domain) = domain {
                    domain.align_params_to_mut(model);
                }
            },
        )
    }

    fn union_add_same_space_mut(&mut self, other: Self) {
        assert_eq!(
            self.space(),
            other.space(),
            "piecewise multi-affine spaces do not match"
        );
        let domains_are_disjoint = match (
            self.core.explicit_domain.as_ref(),
            other.core.explicit_domain.as_ref(),
        ) {
            (Some(left), Some(right)) => left.is_plainly_disjoint(right),
            (Some(left), None) => other
                .core
                .pieces
                .iter()
                .all(|right| left.is_plainly_disjoint(&right.domain)),
            (None, Some(right)) => self
                .core
                .pieces
                .iter()
                .all(|left| left.domain.is_plainly_disjoint(right)),
            (None, None) => self.core.pieces.iter().all(|left| {
                other
                    .core
                    .pieces
                    .iter()
                    .all(|right| left.domain.is_plainly_disjoint(&right.domain))
            }),
        };
        assert!(
            domains_are_disjoint,
            "piecewise multi-affine domains are not provably disjoint"
        );
        let mut other = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = crate::cow::make_mut(&mut self.core);
        if let Some(other_domain) = other.explicit_domain.take() {
            match core.explicit_domain.as_mut() {
                Some(domain) => domain.append_same_space_mut(other_domain),
                None => core.explicit_domain = Some(other_domain),
            }
        }
        core.pieces.extend(other.pieces);
        core.disjoint &= other.disjoint;
        self.explicit_domain_view = OnceCell::new();
    }

    fn involves_nan(&self) -> bool {
        self.core
            .pieces
            .iter()
            .any(|piece| piece.value.involves_nan())
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.space == other.core.space
            && option_set_equal(
                self.core.explicit_domain.as_ref(),
                other.core.explicit_domain.as_ref(),
            )
            && self.core.disjoint == other.core.disjoint
            && self.core.pieces.len() == other.core.pieces.len()
            && self
                .core
                .pieces
                .iter()
                .zip(&other.core.pieces)
                .all(|(left, right)| {
                    left.domain.plain_is_equal(&right.domain)
                        && left.value.plain_is_equal(&right.value)
                })
    }

    #[must_use]
    pub fn erase(self) -> PwMultiAff<'id, Dyn, Dyn> {
        self.retype()
    }
}

impl<D, R> fmt::Debug for PwMultiAff<'_, D, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwMultiAff")
            .field("space", &self.core.space)
            .field("piece_count", &self.core.pieces.len())
            .field("has_explicit_domain", &self.core.explicit_domain.is_some())
            .field("disjoint", &self.core.disjoint)
            .finish_non_exhaustive()
    }
}

struct MultiPwAffInner<'id> {
    space: Space<'id>,
    elements: Vec<PwAff<'id, Dyn>>,
    explicit_domain: Option<Set<'id, Dyn>>,
}
impl<'id> Clone for MultiPwAffInner<'id> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            elements: self.elements.clone(),
            explicit_domain: self.explicit_domain.clone(),
        }
    }
}

/// A tuple whose elements are scalar piecewise-affine expressions.
pub struct MultiPwAff<'id, D = Dyn, R = Dyn> {
    core: Rc<MultiPwAffInner<'id>>,
    explicit_domain_view: OnceCell<Option<Set<'id, D>>>,
    marker: PhantomData<fn() -> R>,
}

impl<'id, D, R> Clone for MultiPwAff<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }
}
impl<'id, D, R> MultiPwAff<'id, D, R> {
    fn transform<T, U>(
        mut self,
        update_space: impl FnOnce(&mut Space<'id>),
        mut update_element: impl FnMut(&mut PwAff<'id, Dyn>),
        update_explicit_domain: impl FnOnce(&mut Option<Set<'id, Dyn>>),
    ) -> MultiPwAff<'id, T, U> {
        drop(self.explicit_domain_view.take());
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.space);
        for element in &mut core.elements {
            update_element(element);
        }
        update_explicit_domain(&mut core.explicit_domain);
        MultiPwAff {
            core: self.core,
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }

    fn retype<T, U>(self) -> MultiPwAff<'id, T, U> {
        MultiPwAff {
            core: self.core,
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> MultiPwAff<'id, D, R> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if element arity, tuple descriptors, or the explicit domain do not match `space`.
    pub fn new(
        space: MapSpace<'id, D, R>,
        elements: Vec<PwAff<'id, D>>,
        explicit_domain: Option<Set<'id, D>>,
    ) -> Self {
        let runtime = space.into_space();
        let arity = runtime
            .tuple_dim(SpaceTuple::Out)
            .expect("checked map space");
        assert_eq!(
            arity,
            elements.len(),
            "multi-piecewise-affine arity mismatch"
        );
        validate_explicit_domain(&runtime, explicit_domain.as_ref());
        for element in &elements {
            assert!(
                domains_match(&runtime, element.domain_space()),
                "multi-piecewise-affine element has a different domain"
            );
        }
        Self {
            core: crate::cow::new(MultiPwAffInner {
                space: runtime,
                elements: elements.into_iter().map(PwAff::erase).collect(),
                explicit_domain: explicit_domain.map(Set::erase),
            }),
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        &self.core.space
    }

    #[must_use]
    pub fn explicit_domain(&self) -> Option<&Set<'id, D>> {
        self.explicit_domain_view
            .get_or_init(|| {
                self.core
                    .explicit_domain
                    .as_ref()
                    .map(|domain| domain.clone().retype())
            })
            .as_ref()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.elements.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.elements.is_empty()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the element tuple.
    pub fn at(&self, position: usize) -> PwAff<'id, D> {
        self.core
            .elements
            .get(position)
            .cloned()
            .map(PwAff::retype)
            .expect("multi-piecewise-affine position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = PwAff<'id, D>> + '_ {
        self.core.elements.iter().cloned().map(|element| {
            crate::cow::record_iterator_item();
            element.retype()
        })
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> MultiPwAff<'id, D::Weakened, R> {
        let position = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-piecewise-affine value must have a domain tuple");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        self.transform(
            |space| space.insert_dims_mut(SpaceDim::Param, position, count),
            |element| element.insert_dims_mut(SpaceDim::Param, position, count),
            |domain| {
                if let Some(domain) = domain {
                    domain.insert_dims_mut(SpaceDim::Param, position, count);
                }
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(
        self,
        position: usize,
        count: usize,
    ) -> MultiPwAff<'id, D::Weakened, R> {
        self.transform(
            |space| space.insert_dims_mut(SpaceDim::In, position, count),
            |element| element.insert_dims_mut(SpaceDim::Set, position, count),
            |domain| {
                if let Some(domain) = domain {
                    domain.insert_dims_mut(SpaceDim::Set, position, count);
                }
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        self.transform(
            |space| space.drop_dims_mut(SpaceDim::Param, position, count),
            |element| element.drop_dims_mut(SpaceDim::Param, position, count),
            |domain| {
                if let Some(domain) = domain {
                    domain.drop_dims_mut(SpaceDim::Param, position, count);
                }
            },
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its domain tuple.
    pub fn drop_domain_dims(
        self,
        range: impl RangeBounds<usize>,
    ) -> MultiPwAff<'id, D::Weakened, R> {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-piecewise-affine value must have a domain tuple");
        let (position, count) = normalize_range(size, range);
        self.transform(
            |space| space.drop_dims_mut(SpaceDim::In, position, count),
            |element| element.drop_dims_mut(SpaceDim::Set, position, count),
            |domain| {
                if let Some(domain) = domain {
                    domain.drop_dims_mut(SpaceDim::Set, position, count);
                }
            },
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn drop_range_dims(
        mut self,
        range: impl RangeBounds<usize>,
    ) -> MultiPwAff<'id, D, R::Weakened> {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("multi-piecewise-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        drop(self.explicit_domain_view.take());
        let core = crate::cow::make_mut(&mut self.core);
        core.space.drop_dims_mut(SpaceDim::Out, position, count);
        core.elements
            .drain(position..position + count)
            .for_each(drop);
        if count != 0 && size == count {
            core.explicit_domain = Some(set_universe_for_map_domain(&core.space));
        }
        MultiPwAff {
            core: self.core,
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }

    #[must_use]
    #[track_caller]
    pub fn move_params_to_domain(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> MultiPwAff<'id, D::Weakened, R> {
        let (position, count) = normalize_range(self.space().n_param(), source);
        self.transform(
            |space| {
                space.move_dims_mut(SpaceDim::In, destination, SpaceDim::Param, position, count);
            },
            |element| {
                element.move_dims_mut(SpaceDim::Set, destination, SpaceDim::Param, position, count);
            },
            |domain| {
                if let Some(domain) = domain {
                    domain.move_dims_mut(
                        SpaceDim::Set,
                        destination,
                        SpaceDim::Param,
                        position,
                        count,
                    );
                }
            },
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or either source or destination is out of bounds.
    pub fn move_domain_to_params(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> MultiPwAff<'id, D::Weakened, R> {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-piecewise-affine value must have a domain tuple");
        let (position, count) = normalize_range(size, source);
        self.transform(
            |space| {
                space.move_dims_mut(SpaceDim::Param, destination, SpaceDim::In, position, count);
            },
            |element| {
                element.move_dims_mut(SpaceDim::Param, destination, SpaceDim::Set, position, count);
            },
            |domain| {
                if let Some(domain) = domain {
                    domain.move_dims_mut(
                        SpaceDim::Param,
                        destination,
                        SpaceDim::Set,
                        position,
                        count,
                    );
                }
            },
        )
    }

    fn involves_nan(&self) -> bool {
        self.core.elements.iter().any(PwAff::involves_nan)
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.space == other.core.space
            && option_set_equal(
                self.core.explicit_domain.as_ref(),
                other.core.explicit_domain.as_ref(),
            )
            && self.core.elements.len() == other.core.elements.len()
            && self
                .core
                .elements
                .iter()
                .zip(&other.core.elements)
                .all(|(left, right)| left.plain_is_equal(right))
    }

    #[must_use]
    pub fn erase(self) -> MultiPwAff<'id, Dyn, Dyn> {
        self.retype()
    }
}

impl<D, R> fmt::Debug for MultiPwAff<'_, D, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiPwAff")
            .field("space", &self.core.space)
            .field("element_count", &self.core.elements.len())
            .field("has_explicit_domain", &self.core.explicit_domain.is_some())
            .finish_non_exhaustive()
    }
}

struct UnionSetInner<'id> {
    parameter_space: Space<'id>,
    entries: Vec<Set<'id, Dyn>>,
    index: HashMap<TupleKey<'id>, usize>,
}

impl<'id> Clone for UnionSetInner<'id> {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
            index: self.index.clone(),
        }
    }
}

/// A heterogeneous collection with at most one set per parameter-insensitive tuple key.
pub struct UnionSet<'id, S = Dyn> {
    core: Rc<UnionSetInner<'id>>,
    marker: PhantomData<fn() -> S>,
}

impl<'id, S> Clone for UnionSet<'id, S> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}
impl<'id, S: TupleSpec> UnionSet<'id, S> {
    fn retype<T>(self) -> UnionSet<'id, T> {
        UnionSet {
            core: self.core,
            marker: PhantomData,
        }
    }
}

impl<'id, S: TupleSpec> UnionSet<'id, S> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space<'id>) -> Self {
        assert!(
            parameter_space.is_params(),
            "union set requires a parameter space"
        );
        Self {
            core: crate::cow::new(UnionSetInner {
                parameter_space,
                entries: Vec::new(),
                index: HashMap::new(),
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space<'id> {
        &self.core.parameter_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.entries.is_empty()
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = Set<'id, S>> + '_ {
        self.core.entries.iter().cloned().map(|entry| {
            crate::cow::record_iterator_item();
            entry.retype()
        })
    }

    #[must_use]
    #[track_caller]
    pub fn add_set(mut self, set: Set<'id, S>) -> Self {
        if set.is_empty() {
            return self;
        }
        let set = set.align_params_to(self.parameter_space()).erase();
        if !parameters_match(self.parameter_space(), set.space()) {
            let parameter_space = set.space().parameter_space();
            let mut inner = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
            inner.entries = inner
                .entries
                .into_iter()
                .map(|entry| entry.align_params_to(&parameter_space))
                .collect();
            inner.parameter_space = parameter_space;
            self.core = crate::cow::new(inner);
        }
        let key = set.space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.core);
        let position = match inner.index.entry(key) {
            std::collections::hash_map::Entry::Occupied(entry) => Some(*entry.get()),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let position = inner.entries.len();
                entry.insert(position);
                None
            }
        };
        if let Some(position) = position {
            inner.entries[position].append_same_space_mut(set);
        } else {
            inner.entries.push(set);
        }
        self
    }

    fn drop_param_range(self, position: usize, count: usize) -> Self {
        let inner = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        let end = position + count;
        Self {
            core: crate::cow::new(UnionSetInner {
                parameter_space: inner
                    .parameter_space
                    .drop_dims(SpaceDim::Param, position, count),
                entries: inner
                    .entries
                    .into_iter()
                    .map(|entry| entry.remove_params(position..end))
                    .collect(),
                index: inner.index,
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.parameter_space == other.core.parameter_space
            && self.core.entries.len() == other.core.entries.len()
            && self
                .core
                .entries
                .iter()
                .zip(&other.core.entries)
                .all(|(left, right)| left.plain_is_equal(right))
    }

    #[must_use]
    pub fn erase(self) -> UnionSet<'id, Dyn> {
        self.retype()
    }
}

impl<S> fmt::Debug for UnionSet<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionSet")
            .field("parameter_space", &self.core.parameter_space)
            .field("entry_count", &self.core.entries.len())
            .finish_non_exhaustive()
    }
}

struct UnionMapInner<'id> {
    parameter_space: Space<'id>,
    entries: Vec<crate::Map<'id, Dyn, Dyn>>,
    index: HashMap<TupleKey<'id>, usize>,
}

impl<'id> Clone for UnionMapInner<'id> {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
            index: self.index.clone(),
        }
    }
}

/// A heterogeneous collection with at most one map per parameter-insensitive tuple key.
pub struct UnionMap<'id, D = Dyn, R = Dyn> {
    core: Rc<UnionMapInner<'id>>,
    marker: PhantomData<fn() -> (D, R)>,
}

impl<'id, D, R> Clone for UnionMap<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}
impl<'id, D: TupleSpec, R: TupleSpec> UnionMap<'id, D, R> {
    fn retype<T, U>(self) -> UnionMap<'id, T, U> {
        UnionMap {
            core: self.core,
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> UnionMap<'id, D, R> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space<'id>) -> Self {
        assert!(
            parameter_space.is_params(),
            "union map requires a parameter space"
        );
        Self {
            core: crate::cow::new(UnionMapInner {
                parameter_space,
                entries: Vec::new(),
                index: HashMap::new(),
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space<'id> {
        &self.core.parameter_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.entries.is_empty()
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = crate::Map<'id, D, R>> + '_ {
        self.core.entries.iter().cloned().map(|entry| {
            crate::cow::record_iterator_item();
            entry.retype()
        })
    }

    #[must_use]
    #[track_caller]
    pub fn add_map(mut self, map: crate::Map<'id, D, R>) -> Self {
        if map.is_empty() {
            return self;
        }
        let map = map.align_params_to(self.parameter_space()).erase();
        if !parameters_match(self.parameter_space(), map.space()) {
            let parameter_space = map.space().parameter_space();
            let mut inner = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
            inner.entries = inner
                .entries
                .into_iter()
                .map(|entry| entry.align_params_to(&parameter_space))
                .collect();
            inner.parameter_space = parameter_space;
            self.core = crate::cow::new(inner);
        }
        let key = map.space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.core);
        let position = match inner.index.entry(key) {
            std::collections::hash_map::Entry::Occupied(entry) => Some(*entry.get()),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let position = inner.entries.len();
                entry.insert(position);
                None
            }
        };
        if let Some(position) = position {
            inner.entries[position].append_same_space_mut(map);
        } else {
            inner.entries.push(map);
        }
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.parameter_space == other.core.parameter_space
            && self.core.entries.len() == other.core.entries.len()
            && self
                .core
                .entries
                .iter()
                .zip(&other.core.entries)
                .all(|(left, right)| left.plain_is_equal(right))
    }

    #[must_use]
    pub fn erase(self) -> UnionMap<'id, Dyn, Dyn> {
        self.retype()
    }
    #[must_use]
    pub fn erase_domain(self) -> UnionMap<'id, Dyn, R> {
        self.retype()
    }

    #[must_use]
    pub fn erase_range(self) -> UnionMap<'id, D, Dyn> {
        self.retype()
    }
}

impl<D, R> fmt::Debug for UnionMap<'_, D, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionMap")
            .field("parameter_space", &self.core.parameter_space)
            .field("entry_count", &self.core.entries.len())
            .finish_non_exhaustive()
    }
}

struct UnionPwAffInner<'id, S> {
    parameter_space: Space<'id>,
    entries: Vec<PwAff<'id, S>>,
    index: HashMap<TupleKey<'id>, usize>,
}

impl<'id, S> Clone for UnionPwAffInner<'id, S> {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
            index: self.index.clone(),
        }
    }
}

/// A scalar piecewise-affine expression over heterogeneous domain spaces.
pub struct UnionPwAff<'id, S = Dyn>(Rc<UnionPwAffInner<'id, S>>);

impl<'id, S> Clone for UnionPwAff<'id, S> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id, S: TupleSpec> UnionPwAff<'id, S> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space<'id>) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self(crate::cow::new(UnionPwAffInner {
            parameter_space,
            entries: Vec::new(),
            index: HashMap::new(),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space<'id> {
        &self.0.parameter_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.entries.is_empty()
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = PwAff<'id, S>> + '_ {
        self.0.entries.iter().cloned().inspect(|_| {
            crate::cow::record_iterator_item();
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter alignment is impossible or a same-key member has a domain that is not
    /// provably disjoint from the value's domain.
    pub fn add_pw_aff(mut self, value: PwAff<'id, S>) -> Self {
        if value.is_empty() {
            return self;
        }
        let value = value.align_params_to(self.parameter_space());
        if !parameters_match(self.parameter_space(), value.domain_space()) {
            let parameter_space = value.domain_space().parameter_space();
            let mut inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
            inner.entries = inner
                .entries
                .into_iter()
                .map(|entry| entry.align_params_to(&parameter_space))
                .collect();
            inner.parameter_space = parameter_space;
            self.0 = crate::cow::new(inner);
        }
        let key = value.domain_space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.0);
        match inner.index.entry(key) {
            std::collections::hash_map::Entry::Occupied(entry) => {
                inner.entries[*entry.get()].union_add_same_space_mut(value);
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(inner.entries.len());
                inner.entries.push(value);
            }
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.parameter_space().n_param(), range);
        let end = position + count;
        let inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        Self(crate::cow::new(UnionPwAffInner {
            parameter_space: inner
                .parameter_space
                .drop_dims(SpaceDim::Param, position, count),
            entries: inner
                .entries
                .into_iter()
                .map(|entry| entry.drop_params(position..end))
                .collect(),
            index: inner.index,
        }))
    }

    fn involves_nan(&self) -> bool {
        self.0.entries.iter().any(PwAff::involves_nan)
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        self.0.parameter_space == other.0.parameter_space
            && self.0.entries.len() == other.0.entries.len()
            && self
                .0
                .entries
                .iter()
                .zip(&other.0.entries)
                .all(|(left, right)| left.plain_is_equal(right))
    }
}

impl<S> fmt::Debug for UnionPwAff<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwAff")
            .field("parameter_space", &self.0.parameter_space)
            .field("entry_count", &self.0.entries.len())
            .finish()
    }
}

struct UnionPwMultiAffGroup<'id, D, R> {
    domain_space: Space<'id>,
    entries: Vec<PwMultiAff<'id, D, R>>,
    index: HashMap<TupleKey<'id>, usize>,
}

impl<'id, D, R> Clone for UnionPwMultiAffGroup<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            domain_space: self.domain_space.clone(),
            entries: self.entries.clone(),
            index: self.index.clone(),
        }
    }
}

struct UnionPwMultiAffInner<'id, D, R> {
    parameter_space: Space<'id>,
    len: usize,
    groups: Vec<UnionPwMultiAffGroup<'id, D, R>>,
    index: HashMap<TupleKey<'id>, usize>,
}

impl<'id, D, R> Clone for UnionPwMultiAffInner<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            len: self.len,
            groups: self.groups.clone(),
            index: self.index.clone(),
        }
    }
}

struct GroupedPwMultiAffIter<'a, 'id, D, R> {
    groups: &'a [UnionPwMultiAffGroup<'id, D, R>],
    group: usize,
    entry: usize,
    remaining: usize,
}

impl<'a, 'id, D, R> GroupedPwMultiAffIter<'a, 'id, D, R> {
    fn new(groups: &'a [UnionPwMultiAffGroup<'id, D, R>], remaining: usize) -> Self {
        Self {
            groups,
            group: 0,
            entry: 0,
            remaining,
        }
    }
}

impl<'a, 'id, D, R> Iterator for GroupedPwMultiAffIter<'a, 'id, D, R> {
    type Item = PwMultiAff<'id, D, R>;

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

impl<D, R> ExactSizeIterator for GroupedPwMultiAffIter<'_, '_, D, R> {
    fn len(&self) -> usize {
        self.remaining
    }
}

impl<D, R> core::iter::FusedIterator for GroupedPwMultiAffIter<'_, '_, D, R> {}

/// Piecewise multi-affine expressions grouped first by domain and then by full expression space.
pub struct UnionPwMultiAff<'id, D = Dyn, R = Dyn>(Rc<UnionPwMultiAffInner<'id, D, R>>);

impl<'id, D, R> Clone for UnionPwMultiAff<'id, D, R> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> UnionPwMultiAff<'id, D, R> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space<'id>) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self(crate::cow::new(UnionPwMultiAffInner {
            parameter_space,
            len: 0,
            groups: Vec::new(),
            index: HashMap::new(),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space<'id> {
        &self.0.parameter_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.len == 0
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = PwMultiAff<'id, D, R>> + '_ {
        GroupedPwMultiAffIter::new(&self.0.groups, self.0.len)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter alignment is impossible, a same-space member has a domain that is not
    /// provably disjoint from the value's domain, or the entry count would overflow.
    pub fn add_pw_multi_aff(mut self, value: PwMultiAff<'id, D, R>) -> Self {
        if value.is_empty() {
            return self;
        }
        let value = value.align_params_to(self.parameter_space());
        if !parameters_match(self.parameter_space(), value.space()) {
            let parameter_space = value.space().parameter_space();
            let mut inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
            inner.groups = inner
                .groups
                .into_iter()
                .map(|mut group| {
                    group.domain_space = group.domain_space.align_params_to(&parameter_space).0;
                    group.entries = group
                        .entries
                        .into_iter()
                        .map(|entry| entry.align_params_to(&parameter_space))
                        .collect();
                    group
                })
                .collect();
            inner.parameter_space = parameter_space;
            self.0 = crate::cow::new(inner);
        }
        let domain_key = value.space().domain_tuple_key();
        let full_key = value.space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.0);
        let group_position = match inner.index.entry(domain_key) {
            std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let domain_space = map_domain_space(value.space());
                let position = inner.groups.len();
                entry.insert(position);
                inner.groups.push(UnionPwMultiAffGroup {
                    domain_space,
                    index: HashMap::new(),
                    entries: Vec::new(),
                });
                position
            }
        };
        let group = &mut inner.groups[group_position];
        let inserted = match group.index.entry(full_key) {
            std::collections::hash_map::Entry::Occupied(entry) => {
                group.entries[*entry.get()].union_add_same_space_mut(value);
                false
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(group.entries.len());
                group.entries.push(value);
                true
            }
        };
        if inserted {
            inner.len = inner
                .len
                .checked_add(1)
                .expect("union entry count overflow");
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.parameter_space().n_param(), range);
        let end = position + count;
        let inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        Self(crate::cow::new(UnionPwMultiAffInner {
            len: inner.len,
            parameter_space: inner
                .parameter_space
                .drop_dims(SpaceDim::Param, position, count),
            groups: inner
                .groups
                .into_iter()
                .map(|group| UnionPwMultiAffGroup {
                    domain_space: group
                        .domain_space
                        .drop_dims(SpaceDim::Param, position, count),
                    entries: group
                        .entries
                        .into_iter()
                        .map(|entry| entry.drop_params(position..end))
                        .collect(),
                    index: group.index,
                })
                .collect(),
            index: inner.index,
        }))
    }

    fn involves_nan(&self) -> bool {
        self.0
            .groups
            .iter()
            .flat_map(|group| &group.entries)
            .any(PwMultiAff::involves_nan)
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        self.0.parameter_space == other.0.parameter_space
            && self.0.groups.len() == other.0.groups.len()
            && self
                .0
                .groups
                .iter()
                .zip(&other.0.groups)
                .all(|(left, right)| {
                    left.domain_space == right.domain_space
                        && left.entries.len() == right.entries.len()
                        && left
                            .entries
                            .iter()
                            .zip(&right.entries)
                            .all(|(left, right)| left.plain_is_equal(right))
                })
    }
}

impl<D, R> fmt::Debug for UnionPwMultiAff<'_, D, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwMultiAff")
            .field("parameter_space", &self.0.parameter_space)
            .field("group_count", &self.0.groups.len())
            .field(
                "entry_count",
                &self
                    .0
                    .groups
                    .iter()
                    .map(|group| group.entries.len())
                    .sum::<usize>(),
            )
            .finish()
    }
}

struct MultiUnionPwAffInner<'id, D> {
    space: Space<'id>,
    elements: Vec<UnionPwAff<'id, D>>,
    explicit_domain: Option<UnionSet<'id, D>>,
}

impl<'id, D> Clone for MultiUnionPwAffInner<'id, D> {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            elements: self.elements.clone(),
            explicit_domain: self.explicit_domain.clone(),
        }
    }
}

/// A tuple whose elements are union piecewise-affine expressions.
pub struct MultiUnionPwAff<'id, D = Dyn, R = Dyn> {
    core: Rc<MultiUnionPwAffInner<'id, D>>,
    marker: PhantomData<fn() -> R>,
}

impl<'id, D, R> Clone for MultiUnionPwAff<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> MultiUnionPwAff<'id, D, R> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if element arity, range tuples, or the explicit domain do not match `space`.
    pub fn new(
        space: SetSpace<'id, R>,
        elements: Vec<UnionPwAff<'id, D>>,
        explicit_domain: Option<UnionSet<'id, D>>,
    ) -> Self {
        let runtime = space.into_space();
        let arity = runtime
            .tuple_dim(SpaceTuple::Set)
            .expect("checked result space");
        assert_eq!(arity, elements.len(), "multi-union-affine arity mismatch");
        assert_eq!(
            arity == 0,
            explicit_domain.is_some(),
            "zero-result multi-union-affine requires exactly one explicit domain witness"
        );
        for element in &elements {
            validate_union_parameters(&runtime, element.parameter_space());
        }
        if let Some(domain) = &explicit_domain {
            validate_union_parameters(&runtime, domain.parameter_space());
        }
        Self {
            core: crate::cow::new(MultiUnionPwAffInner {
                space: runtime,
                elements,
                explicit_domain,
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        &self.core.space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.elements.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.elements.is_empty()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the element tuple.
    pub fn at(&self, position: usize) -> UnionPwAff<'id, D> {
        self.core
            .elements
            .get(position)
            .cloned()
            .expect("multi-union-affine position out of bounds")
    }

    #[must_use]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = UnionPwAff<'id, D>> + '_ {
        self.core.elements.iter().cloned().inspect(|_| {
            crate::cow::record_iterator_item();
        })
    }

    #[must_use]
    pub fn explicit_domain(&self) -> Option<&UnionSet<'id, D>> {
        self.core.explicit_domain.as_ref()
    }
    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        let end = position + count;
        let core = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        MultiUnionPwAff {
            core: crate::cow::new(MultiUnionPwAffInner {
                space: core.space.drop_dims(SpaceDim::Param, position, count),
                elements: core
                    .elements
                    .into_iter()
                    .map(|element| element.drop_params(position..end))
                    .collect(),
                explicit_domain: core
                    .explicit_domain
                    .map(|domain| domain.drop_param_range(position, count)),
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `range` is outside the output tuple.
    pub fn drop_range_dims(
        self,
        range: impl RangeBounds<usize>,
    ) -> MultiUnionPwAff<'id, D, R::Weakened> {
        let size = self
            .space()
            .dim(SpaceDim::Set)
            .expect("multi-union-affine result must be set-shaped");
        let (position, count) = normalize_range(size, range);
        let core = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        let space = core.space.drop_dims(SpaceDim::Set, position, count);
        let mut elements = core.elements;
        elements.drain(position..position + count).for_each(drop);
        let explicit_domain = if count != 0 && size == count {
            Some(UnionSet::empty(space.parameter_space()))
        } else {
            core.explicit_domain
        };
        MultiUnionPwAff {
            core: crate::cow::new(MultiUnionPwAffInner {
                space,
                elements,
                explicit_domain,
            }),
            marker: PhantomData,
        }
    }
}

impl<D, R> fmt::Debug for MultiUnionPwAff<'_, D, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiUnionPwAff")
            .field("space", &self.core.space)
            .field("element_count", &self.core.elements.len())
            .field("has_explicit_domain", &self.core.explicit_domain.is_some())
            .finish()
    }
}

fn validate_explicit_domain<'id, D: TupleSpec>(
    space: &Space<'id>,
    explicit_domain: Option<&Set<'id, D>>,
) {
    let zero_result = space.tuple_dim(SpaceTuple::Out) == Some(0);
    assert_eq!(
        zero_result,
        explicit_domain.is_some(),
        "zero-result expression requires exactly one explicit domain witness"
    );
    if let Some(domain) = explicit_domain {
        assert!(
            domains_match(space, domain.space()),
            "explicit domain does not match the expression domain"
        );
    }
}

fn option_set_equal<'id, D: TupleSpec>(
    left: Option<&Set<'id, D>>,
    right: Option<&Set<'id, D>>,
) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => left.plain_is_equal(right),
        _ => false,
    }
}

fn validate_union_parameters<'id>(parameter_space: &Space<'id>, entry_space: &Space<'id>) {
    assert!(
        parameters_match(parameter_space, entry_space),
        "union entry has a different parameter space"
    );
}

#[cfg(test)]
fn set_tuple_key_matches<'id>(left: &Space<'id>, right: &Space<'id>) -> bool {
    left.is_set()
        && right.is_set()
        && crate::aff::tuples_match(left, SpaceTuple::Set, right, SpaceTuple::Set)
}

#[cfg(test)]
fn map_tuple_key_matches<'id>(left: &Space<'id>, right: &Space<'id>) -> bool {
    left.is_map()
        && right.is_map()
        && crate::aff::tuples_match(left, SpaceTuple::In, right, SpaceTuple::In)
        && crate::aff::tuples_match(left, SpaceTuple::Out, right, SpaceTuple::Out)
}

fn set_universe_for_map_domain<'id, D: TupleSpec>(space: &Space<'id>) -> Set<'id, D> {
    let domain = map_domain_space(space);
    Set::universe(
        SetSpace::<D>::try_from_space(domain).expect("map domain tuple descriptor mismatch"),
    )
}

fn union_piece_domains<'id>(
    space: &Space<'id>,
    pieces: &[PwMultiAffPieceCore<'id>],
) -> Set<'id, Dyn> {
    let domain_space = SetSpace::<Dyn>::try_from_space(map_domain_space(space))
        .expect("map domain tuple descriptor mismatch");
    pieces
        .iter()
        .fold(Set::empty(domain_space), |domain, piece| {
            domain.append_same_space(piece.domain.clone())
        })
}

fn map_domain_space<'id>(space: &Space<'id>) -> Space<'id> {
    assert!(space.is_map(), "expected a map space");
    let mut domain = space.ctx().set_space(
        space.n_param(),
        space.tuple_dim(SpaceTuple::In).expect("map input tuple"),
    );
    for position in 0..space.n_param() {
        if let Some(id) = space.dim_id(crate::SpaceDim::Param, position) {
            domain = domain.set_dim_id(crate::SpaceDim::Param, position, id);
        }
    }
    if let Some(id) = space.tuple_id(SpaceTuple::In) {
        domain = domain.set_tuple_id(SpaceTuple::Set, id);
    }
    let arity = space.tuple_dim(SpaceTuple::In).expect("map input tuple");
    for position in 0..arity {
        if let Some(id) = space.dim_id(crate::SpaceDim::In, position) {
            domain = domain.set_dim_id(crate::SpaceDim::Set, position, id);
        }
    }
    if let Some(nested) = space.nested(SpaceTuple::In) {
        domain = domain.set_nested(SpaceTuple::Set, nested.clone());
    }
    domain
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cow::{
        iterator_items, outer_allocations, reset_iterator_items, reset_outer_allocations,
    };
    use crate::space::{reset_tuple_key_costs, tuple_key_costs, with_forced_tuple_key_collisions};
    use crate::{BasicSet, Constraint, LocalSpace};

    fn set_space(space: Space) -> SetSpace<Dyn> {
        SetSpace::try_from_space(space).expect("set-shaped space")
    }

    fn singleton_set<'id>(ctx: &Context<'id>, space: Space<'id>, value: i64) -> Set<'id, Dyn> {
        let local = LocalSpace::from_space(space);
        let equality = Constraint::equality(local.clone(), ctx.int_vec([-value, 1]));
        Set::from_basic_set(BasicSet::from_local_space(local).add_constraint(equality))
    }

    #[test]
    fn domain_and_tuple_validators_reject_each_independent_mismatch() {
        Context::with(|ctx| {
            let set_runtime = ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "S");
            let same_set_runtime = set_runtime.clone();
            let other_set_runtime = ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "other");
            let map_space = ctx
                .map_space(0, 1, 1)
                .set_tuple_name(SpaceTuple::In, "D")
                .set_tuple_name(SpaceTuple::Out, "R");
            assert!(set_tuple_key_matches(&set_runtime, &same_set_runtime));
            assert!(!set_tuple_key_matches(&map_space, &set_runtime));
            assert!(!set_tuple_key_matches(&set_runtime, &other_set_runtime));
            assert!(map_tuple_key_matches(&map_space, &map_space));
            assert!(!map_tuple_key_matches(&set_runtime, &map_space));
            assert!(!map_tuple_key_matches(
                &map_space,
                &map_space
                    .clone()
                    .set_tuple_name(SpaceTuple::In, "other-domain")
            ));
            assert!(!map_tuple_key_matches(
                &map_space,
                &map_space
                    .clone()
                    .set_tuple_name(SpaceTuple::Out, "other-range")
            ));

            let domain = Set::universe(set_space(ctx.set_space(0, 1)));
            let other_domain = Set::empty(set_space(ctx.set_space(0, 1)));
            assert!(option_set_equal(Some(&domain), Some(&domain)));
            assert!(!option_set_equal(Some(&domain), Some(&other_domain)));
            assert!(option_set_equal::<Dyn>(None, None));
            assert!(!option_set_equal(Some(&domain), None));
            assert!(!option_set_equal(None, Some(&domain)));

            let zero_result = ctx.map_space(0, 1, 0);
            validate_explicit_domain(&zero_result, Some(&domain));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    validate_explicit_domain::<Dyn>(&zero_result, None);
                }))
                .is_err()
            );
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    validate_explicit_domain(
                        &zero_result,
                        Some(&Set::universe(set_space(ctx.set_space(0, 2)))),
                    );
                }))
                .is_err()
            );
            let one_result = ctx.map_space(0, 1, 1);
            validate_explicit_domain::<Dyn>(&one_result, None);
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    validate_explicit_domain(&one_result, Some(&domain));
                }))
                .is_err()
            );

            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    validate_union_parameters(&ctx.params_space(0), &ctx.set_space(1, 1));
                }))
                .is_err()
            );
        });
    }

    #[test]
    fn multi_union_range_drop_uses_the_normalized_half_open_range() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(0);
            let elements = (0..4)
                .map(|_| UnionPwAff::empty(parameters.clone()))
                .collect();
            let value =
                MultiUnionPwAff::<Dyn, Dyn>::new(set_space(ctx.set_space(0, 4)), elements, None);
            let dropped = value.drop_range_dims(1..3);
            assert_eq!(dropped.len(), 2);
            assert_eq!(dropped.space().tuple_dim(SpaceTuple::Set), Some(2));

            let local = LocalSpace::from_space(ctx.set_space(0, 1));
            let affines = (0..4)
                .map(|constant| {
                    Aff::<Dyn>::from_coefficients(local.clone(), 1_i64, ctx.int_vec([constant, 0]))
                })
                .collect();
            let multi = MultiAff::<Dyn, Dyn>::new(
                MapSpace::try_from_space(ctx.map_space(0, 1, 4)).expect("map-shaped space"),
                affines,
            );
            let piecewise = PwMultiAff::from_multi_aff(multi);
            let dropped = piecewise.clone().drop_range_dims(1..3);
            assert!(dropped.explicit_domain().is_none());
            assert_eq!(dropped.space().tuple_dim(SpaceTuple::Out), Some(2));
            let (_, value) = dropped.pieces().next().expect("remaining piece");
            assert_eq!(value.len(), 2);
            assert_eq!(
                value
                    .at(1)
                    .coefficients()
                    .expect("finite affine")
                    .get(0)
                    .to_i64(),
                Some(3)
            );
            assert!(piecewise.drop_range_dims(..).explicit_domain().is_some());
        });
    }
    #[test]
    fn owned_expression_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let local = LocalSpace::from_space(ctx.set_space(0, 1));
            let make_aff = |constant| {
                Aff::<Dyn>::from_coefficients(local.clone(), 1_i64, ctx.int_vec([constant, 0]))
            };
            let domain_space = set_space(ctx.set_space(0, 1));
            let domain = Set::universe(domain_space.clone());
            let piecewise = PwAff::empty(domain_space.clone())
                .add_piece(domain.clone(), make_aff(0))
                .add_piece(domain.clone(), make_aff(1))
                .add_piece(domain.clone(), make_aff(2));

            reset_iterator_items();
            let mut pieces = piecewise.pieces();
            assert_eq!(iterator_items(), 0);
            assert_eq!(pieces.len(), 3);
            let (_, first_value) = pieces.next().expect("first affine piece");
            assert_eq!(
                first_value
                    .coefficients()
                    .expect("finite affine")
                    .get(0)
                    .to_i64(),
                Some(0)
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(pieces.count(), 2);
            assert_eq!(iterator_items(), 3);

            let one_result =
                MapSpace::<Dyn, Dyn>::try_from_space(ctx.map_space(0, 1, 1)).expect("map space");
            let multi_value = MultiAff::new(one_result.clone(), vec![make_aff(0)]);
            let piecewise_multi = PwMultiAff::empty(one_result, None)
                .add_piece(domain.clone(), multi_value.clone())
                .add_piece(domain.clone(), multi_value.clone())
                .add_piece(domain.clone(), multi_value);

            reset_iterator_items();
            let mut multi_pieces = piecewise_multi.pieces();
            assert_eq!(iterator_items(), 0);
            assert_eq!(multi_pieces.len(), 3);
            assert_eq!(multi_pieces.next().expect("first multi piece").1.len(), 1);
            assert_eq!(iterator_items(), 1);
            assert_eq!(multi_pieces.count(), 2);
            assert_eq!(iterator_items(), 3);

            let multi_piecewise = MultiPwAff::new(
                MapSpace::<Dyn, Dyn>::try_from_space(ctx.map_space(0, 1, 3)).expect("map space"),
                vec![piecewise.clone(), piecewise.clone(), piecewise],
                None,
            );
            reset_iterator_items();
            let mut elements = multi_piecewise.iter();
            assert_eq!(iterator_items(), 0);
            assert_eq!(elements.len(), 3);
            assert_eq!(elements.next().expect("first piecewise element").len(), 3);
            assert_eq!(iterator_items(), 1);
            assert_eq!(elements.count(), 2);
            assert_eq!(iterator_items(), 3);
        });
    }

    #[test]
    fn owned_union_expression_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let make_set = |name| {
                Set::universe(set_space(
                    ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, name),
                ))
            };
            let union_set = ["A", "B", "C"].into_iter().fold(
                UnionSet::<Dyn>::empty(ctx.params_space(0)),
                |union, name| union.add_set(make_set(name)),
            );
            reset_iterator_items();
            let mut sets = union_set.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(sets.len(), 3);
            assert_eq!(sets.next().expect("first union set").n_basic_set(), 1);
            assert_eq!(iterator_items(), 1);
            assert_eq!(sets.count(), 2);
            assert_eq!(iterator_items(), 3);

            let make_map = |domain_name, range_name| {
                crate::Map::<Dyn, Dyn>::universe(
                    MapSpace::<Dyn, Dyn>::try_from_space(
                        ctx.map_space(0, 1, 1)
                            .set_tuple_name(SpaceTuple::In, domain_name)
                            .set_tuple_name(SpaceTuple::Out, range_name),
                    )
                    .expect("map space"),
                )
            };
            let union_map = [("A", "X"), ("A", "Y"), ("B", "Z")].into_iter().fold(
                UnionMap::<Dyn, Dyn>::empty(ctx.params_space(0)),
                |union, (domain_name, range_name)| union.add_map(make_map(domain_name, range_name)),
            );
            reset_iterator_items();
            let mut maps = union_map.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(maps.len(), 3);
            assert_eq!(maps.next().expect("first union map").n_basic_map(), 1);
            assert_eq!(iterator_items(), 1);
            assert_eq!(maps.count(), 2);
            assert_eq!(iterator_items(), 3);

            let make_pw_aff = |name| {
                PwAff::from_aff(Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(
                    ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, name),
                )))
            };
            let union_pw_aff = ["A", "B", "C"].into_iter().fold(
                UnionPwAff::<Dyn>::empty(ctx.params_space(0)),
                |union, name| union.add_pw_aff(make_pw_aff(name)),
            );
            reset_iterator_items();
            let mut pw_affs = union_pw_aff.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(pw_affs.len(), 3);
            assert_eq!(pw_affs.next().expect("first union affine").len(), 1);
            assert_eq!(iterator_items(), 1);
            assert_eq!(pw_affs.count(), 2);
            assert_eq!(iterator_items(), 3);
        });
    }

    #[test]
    fn owned_grouped_expression_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let make_pw_aff = |name| {
                PwAff::from_aff(Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(
                    ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, name),
                )))
            };
            let union_pw_aff = ["A", "B", "C"].into_iter().fold(
                UnionPwAff::<Dyn>::empty(ctx.params_space(0)),
                |union, name| union.add_pw_aff(make_pw_aff(name)),
            );
            let make_pw_multi_aff = |domain_name, range_name| {
                let space = MapSpace::<Dyn, Dyn>::try_from_space(
                    ctx.map_space(0, 1, 1)
                        .set_tuple_name(SpaceTuple::In, domain_name)
                        .set_tuple_name(SpaceTuple::Out, range_name),
                )
                .expect("map space");
                let affine = Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(
                    ctx.set_space(0, 1)
                        .set_tuple_name(SpaceTuple::Set, domain_name),
                ));
                PwMultiAff::from_multi_aff(MultiAff::new(space, vec![affine]))
            };
            let union_pw_multi_aff = [("A", "X"), ("A", "Y"), ("B", "Z")].into_iter().fold(
                UnionPwMultiAff::<Dyn, Dyn>::empty(ctx.params_space(0)),
                |union, (domain_name, range_name)| {
                    union.add_pw_multi_aff(make_pw_multi_aff(domain_name, range_name))
                },
            );
            reset_iterator_items();
            let mut pw_multi_affs = union_pw_multi_aff.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(pw_multi_affs.len(), 3);
            assert_eq!(
                pw_multi_affs
                    .next()
                    .expect("first union multi-affine")
                    .len(),
                1
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(pw_multi_affs.count(), 2);
            assert_eq!(iterator_items(), 3);

            let multi_union = MultiUnionPwAff::<Dyn, Dyn>::new(
                set_space(ctx.set_space(0, 3)),
                vec![union_pw_aff.clone(), union_pw_aff.clone(), union_pw_aff],
                None,
            );
            reset_iterator_items();
            let mut union_elements = multi_union.iter();
            assert_eq!(iterator_items(), 0);
            assert_eq!(union_elements.len(), 3);
            assert_eq!(
                union_elements
                    .next()
                    .expect("first multi-union element")
                    .len(),
                3
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(union_elements.count(), 2);
            assert_eq!(iterator_items(), 3);
        });
    }

    #[test]
    fn semantic_union_hash_indexes_have_linear_probe_costs() {
        Context::with(|ctx| {
            const COUNT: usize = 256;

            let sets = (0..COUNT)
                .map(|position| {
                    let space = ctx
                        .set_space(0, 1)
                        .set_tuple_id(SpaceTuple::Set, ctx.id(format!("set-{position}")));
                    Set::universe(set_space(space))
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union_set = sets.into_iter().fold(
                UnionSet::<Dyn>::empty(ctx.params_space(0)),
                UnionSet::add_set,
            );
            assert_eq!(union_set.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "union-set lookup cost was hashes={hashes}, equalities={equalities}"
            );

            let maps = (0..COUNT)
                .map(|position| {
                    let space = ctx
                        .map_space(0, 1, 1)
                        .set_tuple_id(SpaceTuple::In, ctx.id(format!("map-in-{position}")))
                        .set_tuple_id(SpaceTuple::Out, ctx.id("map-out"));
                    crate::Map::universe(
                        MapSpace::<Dyn, Dyn>::try_from_space(space).expect("map space"),
                    )
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union_map = maps.into_iter().fold(
                UnionMap::<Dyn, Dyn>::empty(ctx.params_space(0)),
                UnionMap::add_map,
            );
            assert_eq!(union_map.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "union-map lookup cost was hashes={hashes}, equalities={equalities}"
            );

            let affines = (0..COUNT)
                .map(|position| {
                    PwAff::from_aff(Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(
                        ctx.set_space(0, 1)
                            .set_tuple_id(SpaceTuple::Set, ctx.id(format!("aff-{position}"))),
                    )))
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union_aff = affines.into_iter().fold(
                UnionPwAff::<Dyn>::empty(ctx.params_space(0)),
                UnionPwAff::add_pw_aff,
            );
            assert_eq!(union_aff.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "union-pw-aff lookup cost was hashes={hashes}, equalities={equalities}"
            );

            let domain_id = ctx.id("group-domain");
            let domain_runtime = ctx
                .set_space(0, 1)
                .set_tuple_id(SpaceTuple::Set, domain_id.clone());
            let multi_affines = (0..COUNT)
                .map(|position| {
                    let map = MapSpace::<Dyn, Dyn>::try_from_space(
                        ctx.map_space(0, 1, 0)
                            .set_tuple_id(SpaceTuple::In, domain_id.clone())
                            .set_tuple_id(
                                SpaceTuple::Out,
                                ctx.id(format!("group-range-{position}")),
                            ),
                    )
                    .expect("map space");
                    PwMultiAff::empty(
                        map,
                        Some(singleton_set(
                            &ctx,
                            domain_runtime.clone(),
                            i64::try_from(position).expect("small test position"),
                        )),
                    )
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union_multi = multi_affines.into_iter().fold(
                UnionPwMultiAff::<Dyn, Dyn>::empty(ctx.params_space(0)),
                UnionPwMultiAff::add_pw_multi_aff,
            );
            assert_eq!(union_multi.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "grouped union lookup cost was hashes={hashes}, equalities={equalities}"
            );
        });
    }

    #[test]
    fn semantic_union_hash_collisions_fall_back_to_exact_tuple_equality() {
        Context::with(|ctx| {
            with_forced_tuple_key_collisions(|| {
                let set_for = |dimensions| {
                    Set::universe(set_space(
                        ctx.set_space(0, dimensions)
                            .set_tuple_id(SpaceTuple::Set, ctx.id(format!("set-{dimensions}"))),
                    ))
                };
                let set_union = UnionSet::<Dyn>::empty(ctx.params_space(0))
                    .add_set(set_for(1))
                    .add_set(set_for(2));
                assert_eq!(set_union.len(), 2);

                let map_for = |dimensions| {
                    crate::Map::universe(
                        MapSpace::<Dyn, Dyn>::try_from_space(
                            ctx.map_space(0, dimensions, 1)
                                .set_tuple_id(SpaceTuple::In, ctx.id(format!("map-{dimensions}")))
                                .set_tuple_id(SpaceTuple::Out, ctx.id("range")),
                        )
                        .expect("map space"),
                    )
                };
                let map_union = UnionMap::<Dyn, Dyn>::empty(ctx.params_space(0))
                    .add_map(map_for(1))
                    .add_map(map_for(2));
                assert_eq!(map_union.len(), 2);

                let affine_for = |dimensions| {
                    PwAff::from_aff(Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(
                        ctx.set_space(0, dimensions)
                            .set_tuple_id(SpaceTuple::Set, ctx.id(format!("aff-{dimensions}"))),
                    )))
                };
                let affine_union = UnionPwAff::<Dyn>::empty(ctx.params_space(0))
                    .add_pw_aff(affine_for(1))
                    .add_pw_aff(affine_for(2));
                assert_eq!(affine_union.len(), 2);

                let multi_for = |dimensions| {
                    let domain_id = ctx.id(format!("multi-{dimensions}"));
                    let map = MapSpace::<Dyn, Dyn>::try_from_space(
                        ctx.map_space(0, dimensions, 1)
                            .set_tuple_id(SpaceTuple::In, domain_id.clone())
                            .set_tuple_id(SpaceTuple::Out, ctx.id("multi-range")),
                    )
                    .expect("map space");
                    let affine = Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(
                        ctx.set_space(0, dimensions)
                            .set_tuple_id(SpaceTuple::Set, domain_id),
                    ));
                    PwMultiAff::from_multi_aff(MultiAff::new(map, vec![affine]))
                };
                let multi_union = UnionPwMultiAff::<Dyn, Dyn>::empty(ctx.params_space(0))
                    .add_pw_multi_aff(multi_for(1))
                    .add_pw_multi_aff(multi_for(2));
                assert_eq!(multi_union.len(), 2);
            });
        });
    }

    #[test]
    fn semantic_union_insertion_omits_empty_values_and_preserves_cow() {
        Context::with(|ctx| {
            let parameter = ctx.id("p");
            let witness = ctx
                .params_space(1)
                .set_dim_id(SpaceDim::Param, 0, parameter);
            let empty_set = Set::empty(set_space(ctx.set_space(2, 1)));
            let union = UnionSet::<Dyn>::empty(witness.clone());
            let sibling = union.clone();
            reset_outer_allocations();
            let unchanged = union.add_set(empty_set);
            assert_eq!(outer_allocations(), 0);
            assert!(unchanged.plain_is_equal(&sibling));

            let empty_aff = PwAff::<Dyn>::empty(set_space(ctx.set_space(2, 1)));
            let affine_union = UnionPwAff::<Dyn>::empty(witness);
            let affine_sibling = affine_union.clone();
            reset_outer_allocations();
            let affine_unchanged = affine_union.add_pw_aff(empty_aff);
            assert_eq!(outer_allocations(), 0);
            assert!(affine_unchanged.plain_is_equal(&affine_sibling));

            let first = Set::universe(set_space(
                ctx.set_space(0, 1)
                    .set_tuple_id(SpaceTuple::Set, ctx.id("first")),
            ));
            let second = Set::universe(set_space(
                ctx.set_space(0, 1)
                    .set_tuple_id(SpaceTuple::Set, ctx.id("second")),
            ));
            let shared = UnionSet::<Dyn>::empty(ctx.params_space(0)).add_set(first);
            let preserved = shared.clone();
            reset_outer_allocations();
            let changed = shared.add_set(second);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(preserved.len(), 1);
            assert_eq!(changed.len(), 2);

            let explicit_domain = Set::universe(set_space(ctx.set_space(0, 1)));
            let zero_result = PwMultiAff::<Dyn, Dyn>::empty(
                MapSpace::try_from_space(ctx.map_space(0, 1, 0)).expect("map space"),
                Some(explicit_domain),
            );
            assert!(!zero_result.is_empty());
            let zero_union =
                UnionPwMultiAff::empty(ctx.params_space(0)).add_pw_multi_aff(zero_result);
            assert_eq!(zero_union.len(), 1);
            assert!(
                zero_union
                    .entries()
                    .next()
                    .expect("zero-result entry")
                    .explicit_domain()
                    .is_some()
            );
        });
    }

    #[test]
    fn semantic_union_same_key_insertion_merges_disjoint_piecewise_values() {
        Context::with(|ctx| {
            let set_runtime = ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "S");
            let make_pw_aff = |point| {
                let domain = singleton_set(&ctx, set_runtime.clone(), point);
                let value = Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(set_runtime.clone()));
                PwAff::empty(set_space(set_runtime.clone()))
                    .add_piece(domain, value)
                    .mark_disjoint()
            };
            let union_aff = UnionPwAff::empty(ctx.params_space(0))
                .add_pw_aff(make_pw_aff(0))
                .add_pw_aff(make_pw_aff(1));
            assert_eq!(union_aff.len(), 1);
            let merged_aff = union_aff.entries().next().expect("merged affine entry");
            assert_eq!(merged_aff.len(), 2);
            assert!(merged_aff.is_disjoint());

            let map_runtime = ctx
                .map_space(0, 1, 1)
                .set_tuple_name(SpaceTuple::In, "D")
                .set_tuple_name(SpaceTuple::Out, "R");
            let map_space =
                MapSpace::<Dyn, Dyn>::try_from_space(map_runtime.clone()).expect("map space");
            let domain_runtime = map_domain_space(&map_runtime);
            let make_pw_multi_aff = |point| {
                let domain = singleton_set(&ctx, domain_runtime.clone(), point);
                let value = MultiAff::new(
                    map_space.clone(),
                    vec![Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(
                        domain_runtime.clone(),
                    ))],
                );
                PwMultiAff::empty(map_space.clone(), None)
                    .add_piece(domain, value)
                    .mark_disjoint()
            };
            let union_multi = UnionPwMultiAff::empty(ctx.params_space(0))
                .add_pw_multi_aff(make_pw_multi_aff(0))
                .add_pw_multi_aff(make_pw_multi_aff(1));
            assert_eq!(union_multi.len(), 1);
            let merged_multi = union_multi
                .entries()
                .next()
                .expect("merged multi-affine entry");
            assert_eq!(merged_multi.len(), 2);
            assert!(merged_multi.is_disjoint());
        });
    }

    #[test]
    fn semantic_union_parameter_alignment_reorders_affine_payloads() {
        Context::with(|ctx| {
            let p = ctx.id("p");
            let q = ctx.id("q");
            let tuple = ctx.id("S");
            let witness = ctx
                .params_space(1)
                .set_dim_id(SpaceDim::Param, 0, p.clone());
            let source_set = ctx
                .set_space(2, 1)
                .set_dim_id(SpaceDim::Param, 0, q.clone())
                .set_dim_id(SpaceDim::Param, 1, p.clone())
                .set_tuple_id(SpaceTuple::Set, tuple.clone());
            let affine = Aff::<Dyn>::from_coefficients(
                LocalSpace::from_space(source_set.clone()),
                1_i64,
                ctx.int_vec([7, 11, 13, 17]),
            );
            let union = UnionPwAff::empty(witness.clone()).add_pw_aff(PwAff::from_aff(affine));
            let aligned_piecewise = union.entries().next().expect("aligned affine entry");
            let (_, aligned) = aligned_piecewise
                .pieces()
                .next()
                .expect("aligned affine piece");
            let coefficients = aligned.coefficients().expect("finite affine");
            assert_eq!(
                (0..coefficients.len())
                    .map(|position| coefficients.get(position).to_i64().expect("small integer"))
                    .collect::<Vec<_>>(),
                vec![7, 13, 11, 17]
            );
            assert_eq!(union.parameter_space().dim_id(SpaceDim::Param, 0), Some(&p));
            assert_eq!(union.parameter_space().dim_id(SpaceDim::Param, 1), Some(&q));

            let source_map = ctx
                .map_space(2, 1, 1)
                .set_dim_id(SpaceDim::Param, 0, q)
                .set_dim_id(SpaceDim::Param, 1, p)
                .set_tuple_id(SpaceTuple::In, tuple)
                .set_tuple_id(SpaceTuple::Out, ctx.id("R"));
            let map_affine = Aff::<Dyn>::from_coefficients(
                LocalSpace::from_space(source_set),
                1_i64,
                ctx.int_vec([19, 23, 29, 31]),
            );
            let multi = MultiAff::<Dyn, Dyn>::new(
                MapSpace::<Dyn, Dyn>::try_from_space(source_map).expect("map space"),
                vec![map_affine],
            );
            let multi_union =
                UnionPwMultiAff::empty(witness).add_pw_multi_aff(PwMultiAff::from_multi_aff(multi));
            let aligned_piecewise = multi_union
                .entries()
                .next()
                .expect("aligned multi-affine entry");
            let (_, aligned_multi) = aligned_piecewise
                .pieces()
                .next()
                .expect("aligned multi-affine piece");
            let coefficients = aligned_multi.at(0).coefficients().expect("finite affine");
            assert_eq!(
                (0..coefficients.len())
                    .map(|position| coefficients.get(position).to_i64().expect("small integer"))
                    .collect::<Vec<_>>(),
                vec![19, 29, 23, 31]
            );
        });
    }
    #[test]
    fn nan_bearing_clone_identity_never_makes_affine_families_reflexive() {
        Context::with(|ctx| {
            let map_runtime = ctx.map_space(0, 1, 1);
            let map_space =
                MapSpace::<Dyn, Dyn>::try_from_space(map_runtime.clone()).expect("map space");
            let domain_runtime = map_domain_space(&map_runtime);
            let nan = Aff::<Dyn>::nan_on_domain(LocalSpace::from_space(domain_runtime));
            let piecewise = PwAff::from_aff(nan.clone());
            let multi = MultiAff::new(map_space.clone(), vec![nan]);
            let piecewise_multi = PwMultiAff::from_multi_aff(multi.clone());
            let multi_piecewise = MultiPwAff::new(map_space, vec![piecewise.clone()], None);
            let union_piecewise =
                UnionPwAff::empty(ctx.params_space(0)).add_pw_aff(piecewise.clone());
            let union_piecewise_multi = UnionPwMultiAff::empty(ctx.params_space(0))
                .add_pw_multi_aff(piecewise_multi.clone());

            assert!(!piecewise.plain_is_equal(&piecewise.clone()));
            assert!(!multi.plain_is_equal(&multi.clone()));
            assert!(!piecewise_multi.plain_is_equal(&piecewise_multi.clone()));
            assert!(!multi_piecewise.plain_is_equal(&multi_piecewise.clone()));
            assert!(!union_piecewise.plain_is_equal(&union_piecewise.clone()));
            assert!(!union_piecewise_multi.plain_is_equal(&union_piecewise_multi.clone()));
        });
    }
}
