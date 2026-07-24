use crate::aff::{domains_match, parameters_match, tuples_match};
use crate::space::normalize_range;
use crate::{
    Aff, Context, Dyn, MapSpace, MultiAff, Set, SetDim, SetSpace, Space, SpaceDim, SpaceTuple,
    TupleSpec,
};
use core::cell::OnceCell;
use core::fmt;
use core::marker::PhantomData;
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

struct PwAffPiece<'id, D> {
    domain: Set<'id, D>,
    value: Aff<'id, D>,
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
    views: OnceCell<Vec<PwAffPiece<'id, D>>>,
}

impl<'id, D> Clone for PwAff<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<'id, D> PwAff<'id, D> {
    fn transform<T>(
        self,
        update_space: impl FnOnce(Space<'id>) -> Space<'id>,
        mut update_piece: impl FnMut(PwAffPieceCore<'id>) -> PwAffPieceCore<'id>,
    ) -> PwAff<'id, T> {
        let core = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        PwAff {
            core: crate::cow::new(PwAffInner {
                domain_space: update_space(core.domain_space),
                pieces: core.pieces.into_iter().map(&mut update_piece).collect(),
                disjoint: core.disjoint,
            }),
            views: OnceCell::new(),
        }
    }

    fn retype<T>(self) -> PwAff<'id, T> {
        PwAff {
            core: self.core,
            views: OnceCell::new(),
        }
    }
}

impl<'id, D: TupleSpec> PwAff<'id, D> {
    fn views(&self) -> &[PwAffPiece<'id, D>] {
        self.views
            .get_or_init(|| {
                self.core
                    .pieces
                    .iter()
                    .map(|piece| PwAffPiece {
                        domain: piece.domain.clone().retype(),
                        value: piece.value.clone().retype(),
                    })
                    .collect()
            })
            .as_slice()
    }
    #[must_use]
    pub fn empty(space: SetSpace<'id, D>) -> Self {
        Self {
            core: crate::cow::new(PwAffInner {
                domain_space: space.into_space(),
                pieces: Vec::new(),
                disjoint: true,
            }),
            views: OnceCell::new(),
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the piece list.
    pub fn piece(&self, position: usize) -> (&Set<'id, D>, &Aff<'id, D>) {
        let piece = self
            .views()
            .get(position)
            .expect("piecewise-affine position out of bounds");
        (&piece.domain, &piece.value)
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (&Set<'id, D>, &Aff<'id, D>)> {
        self.views()
            .iter()
            .map(|piece| (&piece.domain, &piece.value))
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
        self.views = OnceCell::new();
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
            |space| space.insert_dims(SpaceDim::Param, position, count),
            |piece| PwAffPieceCore {
                domain: piece.domain.insert_params(position, count),
                value: piece.value.insert_params(position, count),
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(self, position: usize, count: usize) -> PwAff<'id, D::Weakened> {
        self.transform(
            |space| space.insert_dims(SpaceDim::Set, position, count),
            |piece| PwAffPieceCore {
                domain: piece.domain.insert_set_dims(position, count),
                value: piece.value.insert_domain_dims(position, count),
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.domain_space().n_param(), range);
        let end = position + count;
        self.transform(
            |space| space.drop_dims(SpaceDim::Param, position, count),
            |piece| PwAffPieceCore {
                domain: piece.domain.remove_params(position..end),
                value: piece.value.drop_params(position..end),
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
        let end = position + count;
        self.transform(
            |space| space.drop_dims(SpaceDim::Set, position, count),
            |piece| PwAffPieceCore {
                domain: piece.domain.remove_set_dims(position..end),
                value: piece.value.drop_domain_dims(position..end),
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
        let end = position + count;
        self.transform(
            |space| space.move_dims(SpaceDim::Set, destination, SpaceDim::Param, position, count),
            |piece| PwAffPieceCore {
                domain: piece.domain.move_dims(
                    (SetDim::Set, destination),
                    (SetDim::Param, position),
                    count,
                ),
                value: piece
                    .value
                    .move_params_to_domain(destination, position..end),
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
        let end = position + count;
        self.transform(
            |space| space.move_dims(SpaceDim::Param, destination, SpaceDim::Set, position, count),
            |piece| PwAffPieceCore {
                domain: piece.domain.move_dims(
                    (SetDim::Param, destination),
                    (SetDim::Set, position),
                    count,
                ),
                value: piece
                    .value
                    .move_domain_to_params(destination, position..end),
            },
        )
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.domain_space() == other.domain_space()
            && self.is_disjoint() == other.is_disjoint()
            && self.len() == other.len()
            && self.pieces().zip(other.pieces()).all(
                |((left_domain, left_value), (right_domain, right_value))| {
                    left_domain.plain_is_equal(right_domain)
                        && left_value.plain_is_equal(right_value)
                },
            )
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

struct PwMultiAffPiece<'id, D, R> {
    domain: Set<'id, D>,
    value: MultiAff<'id, D, R>,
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
    views: OnceCell<Vec<PwMultiAffPiece<'id, D, R>>>,
    explicit_domain_view: OnceCell<Option<Set<'id, D>>>,
}

impl<'id, D, R> Clone for PwMultiAff<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
            explicit_domain_view: OnceCell::new(),
        }
    }
}
impl<'id, D, R> PwMultiAff<'id, D, R> {
    fn transform<T, U>(
        self,
        update_space: impl FnOnce(Space<'id>) -> Space<'id>,
        mut update_piece: impl FnMut(PwMultiAffPieceCore<'id>) -> PwMultiAffPieceCore<'id>,
        update_explicit_domain: impl FnOnce(Option<Set<'id, Dyn>>) -> Option<Set<'id, Dyn>>,
    ) -> PwMultiAff<'id, T, U> {
        let core = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        PwMultiAff {
            core: crate::cow::new(PwMultiAffInner {
                space: update_space(core.space),
                pieces: core.pieces.into_iter().map(&mut update_piece).collect(),
                explicit_domain: update_explicit_domain(core.explicit_domain),
                disjoint: core.disjoint,
            }),
            views: OnceCell::new(),
            explicit_domain_view: OnceCell::new(),
        }
    }

    fn retype<T, U>(self) -> PwMultiAff<'id, T, U> {
        PwMultiAff {
            core: self.core,
            views: OnceCell::new(),
            explicit_domain_view: OnceCell::new(),
        }
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> PwMultiAff<'id, D, R> {
    fn views(&self) -> &[PwMultiAffPiece<'id, D, R>] {
        self.views
            .get_or_init(|| {
                self.core
                    .pieces
                    .iter()
                    .map(|piece| PwMultiAffPiece {
                        domain: piece.domain.clone().retype(),
                        value: piece.value.clone().retype(),
                    })
                    .collect()
            })
            .as_slice()
    }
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
            views: OnceCell::new(),
            explicit_domain_view: OnceCell::new(),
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
        self.core.pieces.is_empty()
    }

    #[must_use]
    pub fn is_disjoint(&self) -> bool {
        self.core.disjoint
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the piece list.
    pub fn piece(&self, position: usize) -> (&Set<'id, D>, &MultiAff<'id, D, R>) {
        let piece = self
            .views()
            .get(position)
            .expect("piecewise-multi-affine position out of bounds");
        (&piece.domain, &piece.value)
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (&Set<'id, D>, &MultiAff<'id, D, R>)> {
        self.views()
            .iter()
            .map(|piece| (&piece.domain, &piece.value))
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
        self.views = OnceCell::new();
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
        let end = position + count;
        self.transform(
            |space| space.drop_dims(SpaceDim::Param, position, count),
            |piece| PwMultiAffPieceCore {
                domain: piece.domain.remove_params(position..end),
                value: piece.value.drop_params(position..end),
            },
            |domain| domain.map(|domain| domain.remove_params(position..end)),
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
        let end = position + count;
        self.transform(
            |space| space.drop_dims(SpaceDim::In, position, count),
            |piece| PwMultiAffPieceCore {
                domain: piece.domain.remove_set_dims(position..end),
                value: piece.value.drop_domain_dims(position..end),
            },
            |domain| domain.map(|domain| domain.remove_set_dims(position..end)),
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn drop_range_dims(
        self,
        range: impl RangeBounds<usize>,
    ) -> PwMultiAff<'id, D, R::Weakened> {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("piecewise-multi-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        let end = position + count;
        let core = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        let space = core.space.drop_dims(SpaceDim::Out, position, count);
        let pieces = core
            .pieces
            .into_iter()
            .map(|piece| PwMultiAffPieceCore {
                domain: piece.domain,
                value: piece.value.drop_range_dims(position..end),
            })
            .collect::<Vec<_>>();
        let explicit_domain = if size == count {
            core.explicit_domain
                .or_else(|| Some(union_piece_domains(&space, &pieces)))
        } else {
            core.explicit_domain
        };
        PwMultiAff {
            core: crate::cow::new(PwMultiAffInner {
                space,
                pieces,
                explicit_domain,
                disjoint: core.disjoint,
            }),
            views: OnceCell::new(),
            explicit_domain_view: OnceCell::new(),
        }
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.space() == other.space()
            && option_set_equal(self.explicit_domain(), other.explicit_domain())
            && self.is_disjoint() == other.is_disjoint()
            && self.len() == other.len()
            && self.pieces().zip(other.pieces()).all(
                |((left_domain, left_value), (right_domain, right_value))| {
                    left_domain.plain_is_equal(right_domain)
                        && left_value.plain_is_equal(right_value)
                },
            )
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
    views: OnceCell<Vec<PwAff<'id, D>>>,
    explicit_domain_view: OnceCell<Option<Set<'id, D>>>,
    marker: PhantomData<fn() -> R>,
}

impl<'id, D, R> Clone for MultiPwAff<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }
}
impl<'id, D, R> MultiPwAff<'id, D, R> {
    fn transform<T, U>(
        self,
        update_space: impl FnOnce(Space<'id>) -> Space<'id>,
        mut update_element: impl FnMut(PwAff<'id, Dyn>) -> PwAff<'id, Dyn>,
        update_explicit_domain: impl FnOnce(Option<Set<'id, Dyn>>) -> Option<Set<'id, Dyn>>,
    ) -> MultiPwAff<'id, T, U> {
        let core = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        MultiPwAff {
            core: crate::cow::new(MultiPwAffInner {
                space: update_space(core.space),
                elements: core.elements.into_iter().map(&mut update_element).collect(),
                explicit_domain: update_explicit_domain(core.explicit_domain),
            }),
            views: OnceCell::new(),
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }

    fn retype<T, U>(self) -> MultiPwAff<'id, T, U> {
        MultiPwAff {
            core: self.core,
            views: OnceCell::new(),
            explicit_domain_view: OnceCell::new(),
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec, R: TupleSpec> MultiPwAff<'id, D, R> {
    fn views(&self) -> &[PwAff<'id, D>] {
        self.views
            .get_or_init(|| {
                self.core
                    .elements
                    .iter()
                    .map(|element| element.clone().retype())
                    .collect()
            })
            .as_slice()
    }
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
            views: OnceCell::new(),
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
    pub fn at(&self, position: usize) -> &PwAff<'id, D> {
        self.views()
            .get(position)
            .expect("multi-piecewise-affine position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &PwAff<'id, D>> {
        self.views().iter()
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
            |space| space.insert_dims(SpaceDim::Param, position, count),
            |element| element.insert_params(position, count),
            |domain| domain.map(|domain| domain.insert_params(position, count)),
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
            |space| space.insert_dims(SpaceDim::In, position, count),
            |element| element.insert_domain_dims(position, count),
            |domain| domain.map(|domain| domain.insert_set_dims(position, count)),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        let end = position + count;
        self.transform(
            |space| space.drop_dims(SpaceDim::Param, position, count),
            |element| element.drop_params(position..end),
            |domain| domain.map(|domain| domain.remove_params(position..end)),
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
        let end = position + count;
        self.transform(
            |space| space.drop_dims(SpaceDim::In, position, count),
            |element| element.drop_domain_dims(position..end),
            |domain| domain.map(|domain| domain.remove_set_dims(position..end)),
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn drop_range_dims(
        self,
        range: impl RangeBounds<usize>,
    ) -> MultiPwAff<'id, D, R::Weakened> {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("multi-piecewise-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        let core = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        let space = core.space.drop_dims(SpaceDim::Out, position, count);
        let mut elements = core.elements;
        elements.drain(position..position + count).for_each(drop);
        let explicit_domain = if count != 0 && size == count {
            Some(set_universe_for_map_domain(&space))
        } else {
            core.explicit_domain
        };
        MultiPwAff {
            core: crate::cow::new(MultiPwAffInner {
                space,
                elements,
                explicit_domain,
            }),
            views: OnceCell::new(),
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
        let end = position + count;
        self.transform(
            |space| space.move_dims(SpaceDim::In, destination, SpaceDim::Param, position, count),
            |element| element.move_params_to_domain(destination, position..end),
            |domain| {
                domain.map(|domain| {
                    domain.move_dims((SetDim::Set, destination), (SetDim::Param, position), count)
                })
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
        let end = position + count;
        self.transform(
            |space| space.move_dims(SpaceDim::Param, destination, SpaceDim::In, position, count),
            |element| element.move_domain_to_params(destination, position..end),
            |domain| {
                domain.map(|domain| {
                    domain.move_dims((SetDim::Param, destination), (SetDim::Set, position), count)
                })
            },
        )
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.space() == other.space()
            && option_set_equal(self.explicit_domain(), other.explicit_domain())
            && self.len() == other.len()
            && self
                .iter()
                .zip(other.iter())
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
}

impl<'id> Clone for UnionSetInner<'id> {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
        }
    }
}

/// A heterogeneous collection with at most one set per parameter-insensitive tuple key.
pub struct UnionSet<'id, S = Dyn> {
    core: Rc<UnionSetInner<'id>>,
    views: OnceCell<Vec<Set<'id, S>>>,
}

impl<'id, S> Clone for UnionSet<'id, S> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<'id, S: TupleSpec> UnionSet<'id, S> {
    fn views(&self) -> &[Set<'id, S>] {
        self.views
            .get_or_init(|| {
                self.core
                    .entries
                    .iter()
                    .map(|entry| entry.clone().retype())
                    .collect()
            })
            .as_slice()
    }

    fn retype<T>(self) -> UnionSet<'id, T> {
        UnionSet {
            core: self.core,
            views: OnceCell::new(),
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
            }),
            views: OnceCell::new(),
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the union.
    pub fn entry(&self, position: usize) -> &Set<'id, S> {
        self.views()
            .get(position)
            .expect("union-set entry out of bounds")
    }

    pub fn entries(&self) -> impl ExactSizeIterator<Item = &Set<'id, S>> {
        self.views().iter()
    }

    #[must_use]
    #[track_caller]
    pub fn add_set(self, set: Set<'id, S>) -> Self {
        let set = set.align_params_to(self.parameter_space()).erase();
        let parameter_space = set.space().parameter_space();
        let mut entries = self
            .core
            .entries
            .iter()
            .cloned()
            .map(|entry| entry.align_params_to(&parameter_space))
            .collect::<Vec<_>>();
        if !set.is_empty() {
            if let Some(position) = entries
                .iter()
                .position(|entry| set_tuple_key_matches(entry.space(), set.space()))
            {
                let existing = entries.remove(position);
                entries.insert(position, existing.append_same_space(set));
            } else {
                entries.push(set);
            }
        }
        Self {
            core: crate::cow::new(UnionSetInner {
                parameter_space,
                entries,
            }),
            views: OnceCell::new(),
        }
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
            }),
            views: OnceCell::new(),
        }
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.parameter_space() == other.parameter_space()
            && self.len() == other.len()
            && self
                .entries()
                .zip(other.entries())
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
}

impl<'id> Clone for UnionMapInner<'id> {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
        }
    }
}

/// A heterogeneous collection with at most one map per parameter-insensitive tuple key.
pub struct UnionMap<'id, D = Dyn, R = Dyn> {
    core: Rc<UnionMapInner<'id>>,
    views: OnceCell<Vec<crate::Map<'id, D, R>>>,
}

impl<'id, D, R> Clone for UnionMap<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<'id, D: TupleSpec, R: TupleSpec> UnionMap<'id, D, R> {
    fn views(&self) -> &[crate::Map<'id, D, R>] {
        self.views
            .get_or_init(|| {
                self.core
                    .entries
                    .iter()
                    .map(|entry| entry.clone().retype())
                    .collect()
            })
            .as_slice()
    }

    fn retype<T, U>(self) -> UnionMap<'id, T, U> {
        UnionMap {
            core: self.core,
            views: OnceCell::new(),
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
            }),
            views: OnceCell::new(),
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the union.
    pub fn entry(&self, position: usize) -> &crate::Map<'id, D, R> {
        self.views()
            .get(position)
            .expect("union-map entry out of bounds")
    }

    pub fn entries(&self) -> impl ExactSizeIterator<Item = &crate::Map<'id, D, R>> {
        self.views().iter()
    }

    #[must_use]
    #[track_caller]
    pub fn add_map(self, map: crate::Map<'id, D, R>) -> Self {
        let map = map.align_params_to(self.parameter_space()).erase();
        let parameter_space = map.space().parameter_space();
        let mut entries = self
            .core
            .entries
            .iter()
            .cloned()
            .map(|entry| entry.align_params_to(&parameter_space))
            .collect::<Vec<_>>();
        if !map.is_empty() {
            if let Some(position) = entries
                .iter()
                .position(|entry| map_tuple_key_matches(entry.space(), map.space()))
            {
                let existing = entries.remove(position);
                entries.insert(position, existing.append_same_space(map));
            } else {
                entries.push(map);
            }
        }
        Self {
            core: crate::cow::new(UnionMapInner {
                parameter_space,
                entries,
            }),
            views: OnceCell::new(),
        }
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.parameter_space() == other.parameter_space()
            && self.len() == other.len()
            && self
                .entries()
                .zip(other.entries())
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
}

impl<'id, S> Clone for UnionPwAffInner<'id, S> {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the union.
    pub fn entry(&self, position: usize) -> &PwAff<'id, S> {
        self.0
            .entries
            .get(position)
            .expect("union-piecewise-affine entry out of bounds")
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = &PwAff<'id, S>> {
        self.0.entries.iter()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter spaces differ or the union already contains the value's tuple key.
    pub fn add_pw_aff(mut self, value: PwAff<'id, S>) -> Self {
        validate_union_parameters(self.parameter_space(), value.domain_space());
        assert!(
            !self
                .0
                .entries
                .iter()
                .any(|entry| set_tuple_key_matches(entry.domain_space(), value.domain_space())),
            "union piecewise affine already contains this domain tuple key"
        );
        crate::cow::make_mut(&mut self.0).entries.push(value);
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
        }))
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.parameter_space() == other.parameter_space()
            && self.len() == other.len()
            && self
                .entries()
                .zip(other.entries())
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
}

impl<'id, D, R> Clone for UnionPwMultiAffGroup<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            domain_space: self.domain_space.clone(),
            entries: self.entries.clone(),
        }
    }
}

struct UnionPwMultiAffInner<'id, D, R> {
    parameter_space: Space<'id>,
    groups: Vec<UnionPwMultiAffGroup<'id, D, R>>,
}

impl<'id, D, R> Clone for UnionPwMultiAffInner<'id, D, R> {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            groups: self.groups.clone(),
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
    fn new(groups: &'a [UnionPwMultiAffGroup<'id, D, R>]) -> Self {
        let remaining = groups.iter().fold(0_usize, |total, group| {
            total
                .checked_add(group.entries.len())
                .expect("union entry count overflow")
        });
        Self {
            groups,
            group: 0,
            entry: 0,
            remaining,
        }
    }
}

impl<'a, 'id, D, R> Iterator for GroupedPwMultiAffIter<'a, 'id, D, R> {
    type Item = &'a PwMultiAff<'id, D, R>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(group) = self.groups.get(self.group) {
            if let Some(value) = group.entries.get(self.entry) {
                self.entry += 1;
                self.remaining -= 1;
                return Some(value);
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
            groups: Vec::new(),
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
    /// # Panics
    ///
    /// Panics if the total number of entries exceeds [`usize::MAX`].
    pub fn len(&self) -> usize {
        self.0.groups.iter().fold(0_usize, |total, group| {
            total
                .checked_add(group.entries.len())
                .expect("union entry count overflow")
        })
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.groups.is_empty()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the union.
    pub fn entry(&self, mut position: usize) -> &PwMultiAff<'id, D, R> {
        for group in &self.0.groups {
            if position < group.entries.len() {
                return &group.entries[position];
            }
            position -= group.entries.len();
        }
        panic!("union-piecewise-multi-affine entry out of bounds")
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = &PwMultiAff<'id, D, R>> {
        GroupedPwMultiAffIter::new(&self.0.groups)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter spaces differ or a grouped entry has an incompatible domain tuple.
    pub fn add_pw_multi_aff(mut self, value: PwMultiAff<'id, D, R>) -> Self {
        validate_union_parameters(self.parameter_space(), value.space());
        let domain_space = map_domain_space(value.space());
        let group = self
            .0
            .groups
            .iter()
            .position(|group| set_tuple_key_matches(&group.domain_space, &domain_space));
        if let Some(group) = group {
            assert!(
                !self.0.groups[group]
                    .entries
                    .iter()
                    .any(|entry| map_tuple_key_matches(entry.space(), value.space())),
                "union piecewise multi-affine already contains this full expression space"
            );
            crate::cow::make_mut(&mut self.0).groups[group]
                .entries
                .push(value);
        } else {
            crate::cow::make_mut(&mut self.0)
                .groups
                .push(UnionPwMultiAffGroup {
                    domain_space,
                    entries: vec![value],
                });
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
                })
                .collect(),
        }))
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.parameter_space() == other.parameter_space()
            && self.len() == other.len()
            && self
                .entries()
                .zip(other.entries())
                .all(|(left, right)| left.plain_is_equal(right))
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
    pub fn at(&self, position: usize) -> &UnionPwAff<'id, D> {
        self.core
            .elements
            .get(position)
            .expect("multi-union-affine position out of bounds")
    }

    #[must_use]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &UnionPwAff<'id, D>> {
        self.core.elements.iter()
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

fn set_tuple_key_matches<'id>(left: &Space<'id>, right: &Space<'id>) -> bool {
    left.is_set() && right.is_set() && tuples_match(left, SpaceTuple::Set, right, SpaceTuple::Set)
}

fn map_tuple_key_matches<'id>(left: &Space<'id>, right: &Space<'id>) -> bool {
    left.is_map()
        && right.is_map()
        && tuples_match(left, SpaceTuple::In, right, SpaceTuple::In)
        && tuples_match(left, SpaceTuple::Out, right, SpaceTuple::Out)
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
    use crate::LocalSpace;

    fn set_space(space: Space) -> SetSpace<Dyn> {
        SetSpace::try_from_space(space).expect("set-shaped space")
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
            let (_, value) = dropped.piece(0);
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
}
