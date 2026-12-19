use crate::aff::{
    domains_match, ensure_expression_domain_tuple, expression_domain_space, multi_result_dim,
    multi_result_tuple, parameters_match, scalar_expression_space,
};
use crate::space::{TupleKey, normalize_range};
use crate::{Aff, Context, MapSpace, MultiAff, Set, SetSpace, Space, SpaceDim, SpaceTuple};
use core::fmt;
use std::collections::HashMap;

use std::rc::Rc;

use core::ops::RangeBounds;
/// Group pieces with plainly equal base expressions and compare the unions of
/// their domains. This implements the structural portion of C's sort/merge
/// normalization, without requiring an ordering on base expression objects.
pub(crate) fn pieces_plain_is_equal<'a, T: 'a>(
    left: impl Iterator<Item = (&'a Set, &'a T)>,
    right: impl Iterator<Item = (&'a Set, &'a T)>,
    value_equal: impl Fn(&T, &T) -> bool,
) -> bool {
    fn group<'a, T: 'a>(
        pieces: impl Iterator<Item = (&'a Set, &'a T)>,
        equal: &impl Fn(&T, &T) -> bool,
    ) -> Vec<(&'a T, Vec<&'a Set>)> {
        let mut groups: Vec<(&T, Vec<&Set>)> = Vec::new();
        for (domain, value) in pieces {
            if let Some((_, domains)) = groups.iter_mut().find(|(other, _)| equal(value, other)) {
                domains.push(domain);
            } else {
                groups.push((value, vec![domain]));
            }
        }
        groups
    }
    let left = group(left, &value_equal);
    let right = group(right, &value_equal);
    left.len() == right.len()
        && left.iter().all(|(value, domains)| {
            right.iter().any(|(other, other_domains)| {
                value_equal(value, other) && Set::plain_union_is_equal(domains, other_domains)
            })
        })
}

pub(crate) fn domains_are_disjoint<'a>(domains: impl Iterator<Item = &'a Set> + Clone) -> bool {
    let others = domains.clone();
    domains.enumerate().all(|(position, left)| {
        others
            .clone()
            .skip(position + 1)
            .all(|right| left.is_plainly_disjoint(right))
    })
}

struct PwAffPieceCore {
    domain: Set,
    value: Aff,
}
impl Clone for PwAffPieceCore {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwAffInner {
    space: Space,
    // Retain the domain witness for the borrowed domain_space API.
    domain_space: Space,
    pieces: Vec<PwAffPieceCore>,
}
impl Clone for PwAffInner {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            domain_space: self.domain_space.clone(),
            pieces: self.pieces.clone(),
        }
    }
}

/// A scalar affine expression defined piecewise over an ordered set partition.
#[derive(Clone)]
pub struct PwAff {
    core: Rc<PwAffInner>,
}

impl PwAff {
    fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = crate::cow::make_mut(&mut self.core);
        let full_dimension = if dimension == SpaceDim::Set {
            ensure_expression_domain_tuple(&mut core.space);
            SpaceDim::In
        } else {
            dimension
        };
        core.space.insert_dims_mut(full_dimension, position, count);
        core.domain_space
            .insert_dims_mut(dimension, position, count);
        for piece in &mut core.pieces {
            piece.domain.insert_dims_mut(dimension, position, count);
            piece.value.insert_dims_mut(dimension, position, count);
        }
    }

    fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = crate::cow::make_mut(&mut self.core);
        let full_dimension = if dimension == SpaceDim::Set {
            ensure_expression_domain_tuple(&mut core.space);
            SpaceDim::In
        } else {
            dimension
        };
        core.space.drop_dims_mut(full_dimension, position, count);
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
        ensure_expression_domain_tuple(&mut core.space);
        let full_dimension = |dim| {
            if dim == SpaceDim::Set {
                SpaceDim::In
            } else {
                dim
            }
        };
        core.space.move_dims_mut(
            full_dimension(destination),
            destination_position,
            full_dimension(source),
            source_position,
            count,
        );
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

    fn align_params_to_mut(&mut self, model: &Space) {
        self.ctx().assert_same(model.ctx());
        if parameters_match(&self.core.domain_space, model) {
            return;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        core.domain_space.align_params_to_mut(model);
        for piece in &mut core.pieces {
            piece.domain.align_params_to_mut(model);
            piece.value.align_params_to_mut(model);
        }
    }

    #[must_use]
    pub fn empty(space: SetSpace) -> Self {
        let domain_space = space.into_space();
        let space = scalar_expression_space(domain_space.clone());
        Self::empty_with_domain(space, domain_space)
    }

    /// Create an empty scalar expression on its full one-output space.
    ///
    /// # Panics
    ///
    /// Panics if the space does not have exactly one output dimension.
    #[must_use]
    #[track_caller]
    pub fn empty_in_space(space: Space) -> Self {
        assert_eq!(
            space.tuple_dim(multi_result_tuple(&space)),
            Some(1),
            "scalar expression requires one output"
        );
        let domain_space = expression_domain_space(&space);
        Self::empty_with_domain(space, domain_space)
    }

    fn empty_with_domain(space: Space, domain_space: Space) -> Self {
        Self {
            core: crate::cow::new(PwAffInner {
                space,
                domain_space,
                pieces: Vec::new(),
            }),
        }
    }

    #[must_use]
    pub fn from_aff(value: Aff) -> Self {
        let checked = SetSpace::try_from_space(value.local_space().space().clone())
            .expect("affine domain must be set-shaped");
        let domain = Set::universe(checked);
        let space = SetSpace::try_from_space(value.local_space().space().clone())
            .expect("affine domain must be set-shaped");
        Self::empty(space).add_piece(domain, value)
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.domain_space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        &self.core.space
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_id<'name>(mut self, id: impl crate::IntoIdArg<'name>) -> Self {
        let tuple = multi_result_tuple(self.space());
        let space = self.space().clone().set_tuple_id(tuple, id);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space {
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
    /// Whether all pairs of piece domains are provably disjoint by the
    /// currently available structural relation checks.
    pub fn is_disjoint(&self) -> bool {
        domains_are_disjoint(self.core.pieces.iter().map(|piece| &piece.domain))
    }

    #[must_use]
    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, Aff)> + '_ {
        self.core.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone(), piece.value.clone())
        })
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set, value: Aff) -> Self {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(value.ctx());
        if domain.is_empty() {
            return self;
        }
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
        crate::cow::make_mut(&mut self.core)
            .pieces
            .push(PwAffPieceCore { domain, value });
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
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self
            .domain_space()
            .dim(SpaceDim::Set)
            .expect("piecewise-affine domain must be set-shaped");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(mut self, position: usize, count: usize) -> Self {
        self.insert_dims_mut(SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(mut self, position: usize, count: usize) -> Self {
        self.insert_dims_mut(SpaceDim::Set, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.domain_space().n_param(), range);
        self.drop_dims_mut(SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain is not set-shaped or `range` is out of bounds.
    pub fn drop_domain_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .domain_space()
            .dim(SpaceDim::Set)
            .expect("piecewise-affine domain");
        let (position, count) = normalize_range(size, range);
        self.drop_dims_mut(SpaceDim::Set, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn move_params_to_domain(
        mut self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let (position, count) = normalize_range(self.domain_space().n_param(), source);
        self.move_dims_mut(SpaceDim::Set, destination, SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain is not set-shaped or either source or destination is out of bounds.
    pub fn move_domain_to_params(
        mut self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let size = self
            .domain_space()
            .dim(SpaceDim::Set)
            .expect("piecewise-affine domain");
        let (position, count) = normalize_range(size, source);
        self.move_dims_mut(SpaceDim::Param, destination, SpaceDim::Set, position, count);
        self
    }

    pub(crate) fn align_params_to(mut self, model: &Space) -> Self {
        self.align_params_to_mut(model);
        self
    }

    pub(crate) fn involves_nan(&self) -> bool {
        self.core.pieces.iter().any(|piece| piece.value.is_nan())
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.space() == other.space()
            && pieces_plain_is_equal(
                self.core
                    .pieces
                    .iter()
                    .map(|piece| (&piece.domain, &piece.value)),
                other
                    .core
                    .pieces
                    .iter()
                    .map(|piece| (&piece.domain, &piece.value)),
                Aff::plain_is_equal,
            )
    }
}

impl fmt::Debug for PwAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwAff")
            .field("space", &self.core.space)
            .field("piece_count", &self.core.pieces.len())
            .finish_non_exhaustive()
    }
}

struct PwMultiAffPieceCore {
    domain: Set,
    value: MultiAff,
}
impl Clone for PwMultiAffPieceCore {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwMultiAffInner {
    space: Space,
    pieces: Vec<PwMultiAffPieceCore>,
}
impl Clone for PwMultiAffInner {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            pieces: self.pieces.clone(),
        }
    }
}

/// A tuple-valued affine expression defined piecewise over one domain space.
#[derive(Clone)]
pub struct PwMultiAff {
    core: Rc<PwMultiAffInner>,
}

impl PwMultiAff {
    fn transform(
        mut self,
        update_space: impl FnOnce(&mut Space),
        mut update_piece: impl FnMut(&mut PwMultiAffPieceCore),
    ) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.space);
        for piece in &mut core.pieces {
            update_piece(piece);
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn empty(space: MapSpace, explicit_domain: Option<Set>) -> Self {
        Self::empty_in_space(space.into_space(), explicit_domain)
    }

    /// Construct an empty piecewise expression on its full space.
    /// For compatibility, a supplied zero-output domain is represented by an
    /// ordinary piece whose multi-affine value has zero coordinates.
    ///
    /// # Panics
    ///
    /// Panics if a supplied domain does not match the domain space or the
    /// expression has nonzero output arity.
    #[must_use]
    #[track_caller]
    pub fn empty_in_space(space: Space, explicit_domain: Option<Set>) -> Self {
        if let Some(domain) = &explicit_domain {
            space.ctx().assert_same(domain.ctx());
        }
        let result = Self {
            core: crate::cow::new(PwMultiAffInner {
                space,
                pieces: Vec::new(),
            }),
        };
        if let Some(domain) = explicit_domain {
            assert_eq!(
                result.space().tuple_dim(multi_result_tuple(result.space())),
                Some(0),
                "nonzero result cannot carry a zero-output domain"
            );
            assert!(
                domains_match(result.space(), domain.space()),
                "zero-output domain does not match the expression domain"
            );
            let value = MultiAff::new_in_space(result.space().clone(), Vec::new());
            result.add_piece(domain, value)
        } else {
            result
        }
    }

    #[must_use]
    pub fn from_multi_aff(value: MultiAff) -> Self {
        let space = value.space().clone();
        let domain = set_universe_for_expression_domain(&space);
        Self::empty_in_space(space, None).add_piece(domain, value)
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        &self.core.space
    }

    /// The union of the domains of all pieces, including zero-output pieces.
    #[must_use]
    pub fn domain(&self) -> Set {
        union_piece_domains(self.space(), &self.core.pieces)
    }

    /// Compatibility accessor for zero-output expressions. The set is computed
    /// from the pieces and is returned as an owned handle.
    #[must_use]
    pub fn explicit_domain(&self) -> Option<Set> {
        (self.space().tuple_dim(multi_result_tuple(self.space())) == Some(0)).then(|| self.domain())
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
    /// Whether all pairs of piece domains are provably disjoint.
    pub fn is_disjoint(&self) -> bool {
        domains_are_disjoint(self.core.pieces.iter().map(|piece| &piece.domain))
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, MultiAff)> + '_ {
        self.core.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone(), piece.value.clone())
        })
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set, value: MultiAff) -> Self {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(value.ctx());
        if domain.is_empty() {
            return self;
        }
        assert!(
            domains_match(self.space(), domain.space()),
            "piece domain does not match the expression domain"
        );
        assert_eq!(
            self.space(),
            value.space(),
            "piece has a different result space"
        );
        crate::cow::make_mut(&mut self.core)
            .pieces
            .push(PwMultiAffPieceCore { domain, value });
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
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `range` is outside its domain tuple.
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).unwrap_or(0);
        let (position, count) = normalize_range(size, range);
        self.transform(
            |space| {
                ensure_expression_domain_tuple(space);
                space.drop_dims_mut(SpaceDim::In, position, count);
            },
            |piece| {
                piece.domain.drop_dims_mut(SpaceDim::Set, position, count);
                piece.value.drop_domain_dims_mut(position, count);
            },
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `range` is outside its range tuple.
    pub fn drop_range_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(multi_result_dim(self.space()))
            .expect("piecewise-multi-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        let core = crate::cow::make_mut(&mut self.core);
        let dimension = multi_result_dim(&core.space);
        core.space.drop_dims_mut(dimension, position, count);
        for piece in &mut core.pieces {
            piece.value.drop_range_dims_mut(position, count);
        }
        self
    }

    #[must_use]
    pub(crate) fn align_params_to(self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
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
        )
    }

    // The substrate currently proves disjointness using contradictory equalities.
    // More general domain separation requires set algebra.
    fn domains_are_plainly_disjoint(&self, other: &Self) -> bool {
        self.core.pieces.iter().all(|left| {
            other
                .core
                .pieces
                .iter()
                .all(|right| left.domain.is_plainly_disjoint(&right.domain))
        })
    }

    fn union_add_same_space_mut(&mut self, other: Self) {
        self.ctx().assert_same(other.ctx());
        assert_eq!(
            self.space(),
            other.space(),
            "piecewise multi-affine spaces do not match"
        );
        assert!(
            self.domains_are_plainly_disjoint(&other),
            "piecewise multi-affine domains are not provably disjoint"
        );
        let other = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = crate::cow::make_mut(&mut self.core);
        core.pieces.extend(other.pieces);
    }

    fn involves_nan(&self) -> bool {
        self.core
            .pieces
            .iter()
            .any(|piece| piece.value.involves_nan())
    }

    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.space() == other.space()
            && pieces_plain_is_equal(
                self.core
                    .pieces
                    .iter()
                    .map(|piece| (&piece.domain, &piece.value)),
                other
                    .core
                    .pieces
                    .iter()
                    .map(|piece| (&piece.domain, &piece.value)),
                MultiAff::plain_is_equal,
            )
    }
}

impl fmt::Debug for PwMultiAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwMultiAff")
            .field("space", &self.core.space)
            .field("piece_count", &self.core.pieces.len())
            .finish_non_exhaustive()
    }
}

struct MultiPwAffInner {
    space: Space,
    elements: Vec<PwAff>,
    explicit_domain: Option<Set>,
}
impl Clone for MultiPwAffInner {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            elements: self.elements.clone(),
            explicit_domain: self.explicit_domain.clone(),
        }
    }
}

/// A tuple whose elements are scalar piecewise-affine expressions.
#[derive(Clone)]
pub struct MultiPwAff {
    core: Rc<MultiPwAffInner>,
}

impl MultiPwAff {
    fn transform(
        mut self,
        update_space: impl FnOnce(&mut Space),
        mut update_element: impl FnMut(&mut PwAff),
        update_explicit_domain: impl FnOnce(&mut Option<Set>),
    ) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.space);
        for element in &mut core.elements {
            update_element(element);
        }
        update_explicit_domain(&mut core.explicit_domain);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if element arity or the explicit domain do not match `space`.
    pub fn new(space: MapSpace, elements: Vec<PwAff>, explicit_domain: Option<Set>) -> Self {
        Self::new_in_space(space.into_space(), elements, explicit_domain)
    }

    /// Construct a tuple of piecewise expressions on a map or set-shaped result space.
    ///
    /// # Panics
    ///
    /// Panics if the element count differs from the result arity, any element
    /// has an incompatible domain, or the explicit domain does not match the space.
    #[must_use]
    #[track_caller]
    pub fn new_in_space(
        runtime: Space,
        elements: Vec<PwAff>,
        explicit_domain: Option<Set>,
    ) -> Self {
        for element in &elements {
            runtime.ctx().assert_same(element.ctx());
        }
        if let Some(domain) = &explicit_domain {
            runtime.ctx().assert_same(domain.ctx());
        }
        let arity = runtime
            .tuple_dim(multi_result_tuple(&runtime))
            .expect("expression result space");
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
                elements,
                explicit_domain,
            }),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        &self.core.space
    }

    #[must_use]
    pub fn explicit_domain(&self) -> Option<&Set> {
        self.core.explicit_domain.as_ref()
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
    pub fn at(&self, position: usize) -> PwAff {
        self.core
            .elements
            .get(position)
            .cloned()
            .expect("multi-piecewise-affine position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = PwAff> + '_ {
        self.core.elements.iter().cloned().map(|element| {
            crate::cow::record_iterator_item();
            element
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
    /// Panics if the resulting dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self.space().dim(SpaceDim::In).unwrap_or(0);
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
    pub fn insert_domain_dims(self, position: usize, count: usize) -> Self {
        self.transform(
            |space| {
                ensure_expression_domain_tuple(space);
                space.insert_dims_mut(SpaceDim::In, position, count);
            },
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
    /// Panics if `range` is outside its domain tuple.
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).unwrap_or(0);
        let (position, count) = normalize_range(size, range);
        self.transform(
            |space| {
                ensure_expression_domain_tuple(space);
                space.drop_dims_mut(SpaceDim::In, position, count);
            },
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
    /// Panics if `range` is outside its range tuple.
    pub fn drop_range_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(multi_result_dim(self.space()))
            .expect("multi-piecewise-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        let core = crate::cow::make_mut(&mut self.core);
        let dimension = multi_result_dim(&core.space);
        core.space.drop_dims_mut(dimension, position, count);
        core.elements
            .drain(position..position + count)
            .for_each(drop);
        if count != 0 && size == count {
            core.explicit_domain = Some(set_universe_for_expression_domain(&core.space));
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn move_params_to_domain(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), source);
        self.transform(
            |space| {
                ensure_expression_domain_tuple(space);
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
    /// Panics if either source or destination is out of bounds.
    pub fn move_domain_to_params(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let size = self.space().dim(SpaceDim::In).unwrap_or(0);
        let (position, count) = normalize_range(size, source);
        self.transform(
            |space| {
                ensure_expression_domain_tuple(space);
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
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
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
}

impl fmt::Debug for MultiPwAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiPwAff")
            .field("space", &self.core.space)
            .field("element_count", &self.core.elements.len())
            .field("has_explicit_domain", &self.core.explicit_domain.is_some())
            .finish_non_exhaustive()
    }
}

// Compare existing tuple-keyed entries independently of insertion order. Payloads must
// already be aligned to the same parameter space.
#[expect(
    clippy::mutable_key_type,
    reason = "tuple keys hash immutable space metadata"
)]
pub(crate) fn indexed_entries_equal<T>(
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
pub(crate) fn remove_indexed_entry<T>(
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

struct UnionSetInner {
    parameter_space: Space,
    entries: Vec<Set>,
    index: HashMap<TupleKey, usize>,
}

impl Clone for UnionSetInner {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
            index: self.index.clone(),
        }
    }
}

/// A heterogeneous collection with at most one set per parameter-insensitive tuple key.
#[derive(Clone)]
pub struct UnionSet {
    core: Rc<UnionSetInner>,
}

impl UnionSet {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space) -> Self {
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
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space {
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
    pub fn entries(&self) -> impl ExactSizeIterator<Item = Set> + '_ {
        self.core.entries.iter().cloned().map(|entry| {
            crate::cow::record_iterator_item();
            entry
        })
    }

    fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.parameter_space(), model) {
            return self;
        }
        let parameter_space = self.parameter_space().align_params_to(model).0;
        let mut inner = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        // Use the original model so duplicate source IDs absent from it retain
        // distinct appended positions, as in isl_parameter_alignment_reordering.
        inner.entries = inner
            .entries
            .into_iter()
            .map(|entry| entry.align_params_to(model))
            .collect();
        inner.index = inner
            .entries
            .iter()
            .enumerate()
            .map(|(position, entry)| (entry.space().tuple_key(), position))
            .collect();
        inner.parameter_space = parameter_space;
        self.core = crate::cow::new(inner);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_set(mut self, set: Set) -> Self {
        self.ctx().assert_same(set.ctx());
        if set.is_empty() {
            return self;
        }
        self = self.align_params_to(set.space());
        let set = set.align_params_to(self.parameter_space());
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
        let parameters = inner
            .parameter_space
            .drop_dims(SpaceDim::Param, position, count);
        inner
            .entries
            .into_iter()
            .fold(Self::empty(parameters), |union, entry| {
                union.add_set(entry.remove_params(position..end))
            })
    }

    /// Compare corresponding entries after aligning the parameter spaces.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts or the parameter
    /// spaces cannot be aligned by identifier.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        if self.len() != other.len() {
            return false;
        }
        let left = self.clone().align_params_to(other.parameter_space());
        let right = other.clone().align_params_to(left.parameter_space());
        indexed_entries_equal(
            &left.core.entries,
            &left.core.index,
            &right.core.entries,
            &right.core.index,
            Set::plain_is_equal,
        )
    }
}

impl fmt::Debug for UnionSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionSet")
            .field("parameter_space", &self.core.parameter_space)
            .field("entry_count", &self.core.entries.len())
            .finish_non_exhaustive()
    }
}

struct UnionMapInner {
    parameter_space: Space,
    entries: Vec<crate::Map>,
    index: HashMap<TupleKey, usize>,
}

impl Clone for UnionMapInner {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
            index: self.index.clone(),
        }
    }
}

/// A heterogeneous collection with at most one map per parameter-insensitive tuple key.
#[derive(Clone)]
pub struct UnionMap {
    core: Rc<UnionMapInner>,
}

impl UnionMap {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space) -> Self {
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
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space {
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
    pub fn entries(&self) -> impl ExactSizeIterator<Item = crate::Map> + '_ {
        self.core.entries.iter().cloned().map(|entry| {
            crate::cow::record_iterator_item();
            entry
        })
    }

    fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.parameter_space(), model) {
            return self;
        }
        let parameter_space = self.parameter_space().align_params_to(model).0;
        let mut inner = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        inner.entries = inner
            .entries
            .into_iter()
            .map(|entry| entry.align_params_to(model))
            .collect();
        inner.index = inner
            .entries
            .iter()
            .enumerate()
            .map(|(position, entry)| (entry.space().tuple_key(), position))
            .collect();
        inner.parameter_space = parameter_space;
        self.core = crate::cow::new(inner);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_map(mut self, map: crate::Map) -> Self {
        self.ctx().assert_same(map.ctx());
        if map.is_empty() {
            return self;
        }
        self = self.align_params_to(map.space());
        let map = map.align_params_to(self.parameter_space());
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

    /// Compare corresponding entries after aligning the parameter spaces.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts or the parameter
    /// spaces cannot be aligned by identifier.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        if self.len() != other.len() {
            return false;
        }
        let left = self.clone().align_params_to(other.parameter_space());
        let right = other.clone().align_params_to(left.parameter_space());
        indexed_entries_equal(
            &left.core.entries,
            &left.core.index,
            &right.core.entries,
            &right.core.index,
            crate::Map::plain_is_equal,
        )
    }
}

impl fmt::Debug for UnionMap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionMap")
            .field("parameter_space", &self.core.parameter_space)
            .field("entry_count", &self.core.entries.len())
            .finish_non_exhaustive()
    }
}

struct UnionPwAffInner {
    parameter_space: Space,
    entries: Vec<PwAff>,
    index: HashMap<TupleKey, usize>,
}

impl Clone for UnionPwAffInner {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            entries: self.entries.clone(),
            index: self.index.clone(),
        }
    }
}

/// A scalar piecewise-affine expression over heterogeneous domain spaces.
#[derive(Clone)]
pub struct UnionPwAff(Rc<UnionPwAffInner>);

impl UnionPwAff {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self(crate::cow::new(UnionPwAffInner {
            parameter_space,
            entries: Vec::new(),
            index: HashMap::new(),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space {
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
    pub fn entries(&self) -> impl ExactSizeIterator<Item = PwAff> + '_ {
        self.0.entries.iter().cloned().inspect(|_| {
            crate::cow::record_iterator_item();
        })
    }

    fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.parameter_space(), model) {
            return self;
        }
        let parameter_space = self.parameter_space().align_params_to(model).0;
        let mut inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        inner.entries = inner
            .entries
            .into_iter()
            .map(|entry| entry.align_params_to(model))
            .collect();
        inner.index = inner
            .entries
            .iter()
            .enumerate()
            .map(|(position, entry)| (entry.domain_space().tuple_key(), position))
            .collect();
        inner.parameter_space = parameter_space;
        self.0 = crate::cow::new(inner);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter alignment is impossible or the union already contains an
    /// entry on the same domain space.
    pub fn add_pw_aff(mut self, value: PwAff) -> Self {
        self.ctx().assert_same(value.ctx());
        if value.is_empty() {
            return self;
        }
        self = self.align_params_to(value.domain_space());
        let value = value.align_params_to(self.parameter_space());
        let key = value.domain_space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.0);
        match inner.index.entry(key) {
            std::collections::hash_map::Entry::Occupied(_) => {
                panic!("additional part must live on a separate domain space");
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
        let parameters = inner
            .parameter_space
            .drop_dims(SpaceDim::Param, position, count);
        inner
            .entries
            .into_iter()
            .fold(Self::empty(parameters), |union, entry| {
                union.add_pw_aff(entry.drop_params(position..end))
            })
    }

    /// Compare corresponding entries after aligning the parameter spaces.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts or the parameter
    /// spaces cannot be aligned by identifier.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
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
            PwAff::plain_is_equal,
        )
    }
}

impl fmt::Debug for UnionPwAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwAff")
            .field("parameter_space", &self.0.parameter_space)
            .field("entry_count", &self.0.entries.len())
            .finish()
    }
}

struct UnionPwMultiAffGroup {
    domain_space: Space,
    entries: Vec<PwMultiAff>,
    index: HashMap<TupleKey, usize>,
}

impl Clone for UnionPwMultiAffGroup {
    fn clone(&self) -> Self {
        Self {
            domain_space: self.domain_space.clone(),
            entries: self.entries.clone(),
            index: self.index.clone(),
        }
    }
}

struct UnionPwMultiAffInner {
    parameter_space: Space,
    len: usize,
    groups: Vec<UnionPwMultiAffGroup>,
    index: HashMap<TupleKey, usize>,
}

impl UnionPwMultiAffInner {
    fn remove_entry(&mut self, group_position: usize, position: usize) {
        let group = &mut self.groups[group_position];
        remove_indexed_entry(&mut group.entries, &mut group.index, position, |entry| {
            entry.space().tuple_key()
        });
        self.len -= 1;
        if group.entries.is_empty() {
            remove_indexed_entry(&mut self.groups, &mut self.index, group_position, |group| {
                group.domain_space.tuple_key()
            });
        }
    }
}

impl Clone for UnionPwMultiAffInner {
    fn clone(&self) -> Self {
        Self {
            parameter_space: self.parameter_space.clone(),
            len: self.len,
            groups: self.groups.clone(),
            index: self.index.clone(),
        }
    }
}

struct GroupedPwMultiAffIter<'a> {
    groups: &'a [UnionPwMultiAffGroup],
    group: usize,
    entry: usize,
    remaining: usize,
}

impl<'a> GroupedPwMultiAffIter<'a> {
    fn new(groups: &'a [UnionPwMultiAffGroup], remaining: usize) -> Self {
        Self {
            groups,
            group: 0,
            entry: 0,
            remaining,
        }
    }
}

impl Iterator for GroupedPwMultiAffIter<'_> {
    type Item = PwMultiAff;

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

impl ExactSizeIterator for GroupedPwMultiAffIter<'_> {
    fn len(&self) -> usize {
        self.remaining
    }
}

impl core::iter::FusedIterator for GroupedPwMultiAffIter<'_> {}

/// Piecewise multi-affine expressions grouped first by domain and then by full expression space.
#[derive(Clone)]
pub struct UnionPwMultiAff(Rc<UnionPwMultiAffInner>);

impl UnionPwMultiAff {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self(crate::cow::new(UnionPwMultiAffInner {
            parameter_space,
            len: 0,
            groups: Vec::new(),
            index: HashMap::new(),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space {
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
    pub fn entries(&self) -> impl ExactSizeIterator<Item = PwMultiAff> + '_ {
        GroupedPwMultiAffIter::new(&self.0.groups, self.0.len)
    }

    fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.parameter_space(), model) {
            return self;
        }
        let parameter_space = self.parameter_space().align_params_to(model).0;
        let mut inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        for group in &mut inner.groups {
            group.domain_space = group.domain_space.align_params_to(model).0;
            group.entries = core::mem::take(&mut group.entries)
                .into_iter()
                .map(|entry| entry.align_params_to(model))
                .collect();
            group.index = group
                .entries
                .iter()
                .enumerate()
                .map(|(position, entry)| (entry.space().tuple_key(), position))
                .collect();
        }
        inner.index = inner
            .groups
            .iter()
            .enumerate()
            .map(|(position, group)| (group.domain_space.tuple_key(), position))
            .collect();
        inner.parameter_space = parameter_space;
        self.0 = crate::cow::new(inner);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter alignment is impossible, another member on the same domain space has
    /// a domain that is not provably disjoint, or the entry count would overflow.
    pub fn add_pw_multi_aff(mut self, value: PwMultiAff) -> Self {
        self.ctx().assert_same(value.ctx());
        if value.is_empty() {
            return self;
        }
        self = self.align_params_to(value.space());
        let value = value.align_params_to(self.parameter_space());
        let domain_key = if value.space().is_map() {
            value.space().domain_tuple_key()
        } else {
            expression_domain_space(value.space()).tuple_key()
        };
        let full_key = value.space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.0);
        let group_position = match inner.index.entry(domain_key) {
            std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let domain_space = expression_domain_space(value.space());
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
        // C checks the incoming domain against entries with another target space.
        // The same-target merge below independently requires disjoint domains.
        for entry in &group.entries {
            assert!(
                entry.space() == value.space() || entry.domains_are_plainly_disjoint(&value),
                "piecewise multi-affine domain is not provably disjoint from another target"
            );
        }
        if let Some(&position) = group.index.get(&full_key) {
            group.entries[position].union_add_same_space_mut(value);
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
        self
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.parameter_space().n_param(), range);
        let end = position + count;
        let inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        let parameters = inner
            .parameter_space
            .drop_dims(SpaceDim::Param, position, count);
        inner
            .groups
            .into_iter()
            .flat_map(|group| group.entries)
            .fold(Self::empty(parameters), |union, entry| {
                union.add_pw_multi_aff(entry.drop_params(position..end))
            })
    }

    /// Compare corresponding entries after aligning the parameter spaces.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts or the parameter
    /// spaces cannot be aligned by identifier.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.len() != other.len() || self.0.groups.len() != other.0.groups.len() {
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
                    PwMultiAff::plain_is_equal,
                )
            },
        )
    }
}

impl fmt::Debug for UnionPwMultiAff {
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

struct MultiUnionPwAffInner {
    space: Space,
    elements: Vec<UnionPwAff>,
    explicit_domain: Option<UnionSet>,
}

impl Clone for MultiUnionPwAffInner {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            elements: self.elements.clone(),
            explicit_domain: self.explicit_domain.clone(),
        }
    }
}

/// A tuple whose elements are union piecewise-affine expressions.
#[derive(Clone)]
pub struct MultiUnionPwAff {
    core: Rc<MultiUnionPwAffInner>,
}

impl MultiUnionPwAff {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if element arity or the explicit domain do not match `space`.
    pub fn new(
        space: SetSpace,
        elements: Vec<UnionPwAff>,
        explicit_domain: Option<UnionSet>,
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
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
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
    pub fn at(&self, position: usize) -> UnionPwAff {
        self.core
            .elements
            .get(position)
            .cloned()
            .expect("multi-union-affine position out of bounds")
    }

    #[must_use]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = UnionPwAff> + '_ {
        self.core.elements.iter().cloned().inspect(|_| {
            crate::cow::record_iterator_item();
        })
    }

    #[must_use]
    pub fn explicit_domain(&self) -> Option<&UnionSet> {
        self.core.explicit_domain.as_ref()
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        let end = position + count;
        let core = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        Self {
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
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `range` is outside the output tuple.
    pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self {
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
            let parameters = space.clone().params();
            let domain = Set::universe(
                SetSpace::try_from_space(parameters.clone()).expect("parameter set space"),
            );
            Some(UnionSet::empty(parameters).add_set(domain))
        } else {
            core.explicit_domain
        };
        Self {
            core: crate::cow::new(MultiUnionPwAffInner {
                space,
                elements,
                explicit_domain,
            }),
        }
    }
}

impl fmt::Debug for MultiUnionPwAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiUnionPwAff")
            .field("space", &self.core.space)
            .field("element_count", &self.core.elements.len())
            .field("has_explicit_domain", &self.core.explicit_domain.is_some())
            .finish()
    }
}

fn validate_explicit_domain(space: &Space, explicit_domain: Option<&Set>) {
    if let Some(domain) = explicit_domain {
        space.ctx().assert_same(domain.ctx());
    }
    let zero_result = space.tuple_dim(multi_result_tuple(space)) == Some(0);
    match (zero_result, explicit_domain) {
        (true, Some(domain)) => assert!(
            domains_match(space, domain.space()),
            "explicit domain does not match the expression domain"
        ),
        (true, None) => panic!("zero-dimensional result requires an explicit domain"),
        (false, Some(_)) => panic!("nonzero result must not carry an explicit domain"),
        (false, None) => {}
    }
}

fn option_set_equal(left: Option<&Set>, right: Option<&Set>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => left.plain_is_equal(right),
        _ => false,
    }
}

fn set_universe_for_expression_domain(space: &Space) -> Set {
    let domain_space =
        SetSpace::try_from_space(expression_domain_space(space)).expect("map domain set space");
    Set::universe(domain_space)
}

fn validate_union_parameters(parameter_space: &Space, entry_space: &Space) {
    parameter_space.ctx().assert_same(entry_space.ctx());
    assert!(
        parameters_match(parameter_space, entry_space),
        "union entry has a different parameter space"
    );
}

#[cfg(test)]
fn set_tuple_key_matches(left: &Space, right: &Space) -> bool {
    left.is_set()
        && right.is_set()
        && crate::aff::tuples_match(left, SpaceTuple::Set, right, SpaceTuple::Set)
}

#[cfg(test)]
fn map_tuple_key_matches(left: &Space, right: &Space) -> bool {
    left.is_map()
        && right.is_map()
        && crate::aff::tuples_match(left, SpaceTuple::In, right, SpaceTuple::In)
        && crate::aff::tuples_match(left, SpaceTuple::Out, right, SpaceTuple::Out)
}

fn union_piece_domains(space: &Space, pieces: &[PwMultiAffPieceCore]) -> Set {
    let domain_space =
        SetSpace::try_from_space(expression_domain_space(space)).expect("map domain set space");
    pieces
        .iter()
        .fold(Set::empty(domain_space), |domain, piece| {
            domain.append_same_space(piece.domain.clone())
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cow::{
        iterator_items, outer_allocations, reset_iterator_items, reset_outer_allocations,
    };
    use crate::space::{reset_tuple_key_costs, tuple_key_costs, with_forced_tuple_key_collisions};
    use crate::test_support::assert_panics;
    use crate::{BasicSet, Constraint, LocalSpace};

    fn set_space(space: Space) -> SetSpace {
        SetSpace::try_from_space(space).expect("set-shaped space")
    }

    fn singleton_set(ctx: &Context, space: Space, value: i64) -> Set {
        let local = LocalSpace::from(space);
        let equality = Constraint::equality(local.clone(), ctx.int_vec([-value, 1]));
        Set::from_basic_set(BasicSet::from_local_space(local).add_constraint(equality))
    }

    #[test]
    fn piecewise_affine_normalization_matches_c_fixture() {
        let fixture = include_str!("../tests/fixtures/piecewise_semantics.txt");
        Context::with(|ctx| {
            let runtime = ctx.set_space(0, 1);
            let domain_space = set_space(runtime.clone());
            let p0 = singleton_set(&ctx, runtime.clone(), 0);
            let p2 = singleton_set(&ctx, runtime.clone(), 2);
            let merged = p0.clone().append_same_space(p2.clone());
            let local = LocalSpace::from(runtime);
            let value = Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([3, 0]));
            let split = PwAff::empty(domain_space.clone())
                .add_piece(p0.clone(), value.clone())
                .add_piece(p2.clone(), value.clone());
            let reverse = PwAff::empty(domain_space.clone())
                .add_piece(p2.clone(), value.clone())
                .add_piece(p0.clone(), value.clone());
            let combined =
                PwAff::empty(domain_space.clone()).add_piece(merged.clone(), value.clone());
            let named = combined.clone().set_range_tuple_id(ctx.id("R"));
            let distinct = PwAff::empty(domain_space.clone())
                .add_piece(p0.clone(), value.clone())
                .add_piece(p2.clone(), Aff::zero_on_domain(local.clone()));
            let distinct_reversed = PwAff::empty(domain_space.clone())
                .add_piece(p2.clone(), Aff::zero_on_domain(local.clone()))
                .add_piece(p0.clone(), value.clone());
            assert!(distinct.plain_is_equal(&distinct_reversed));
            assert!(!distinct.plain_is_equal(&split));
            let skipped = PwAff::empty(domain_space.clone())
                .add_piece(Set::empty(domain_space.clone()), value.clone());
            let zero = PwAff::from_aff(Aff::zero_on_domain(local));
            assert!(split.is_disjoint());
            assert_eq!(split.len(), 2);
            assert_eq!(combined.len(), 1);
            assert_eq!(
                format!(
                    "AFF|{},{},{},{},{}",
                    u8::from(split.plain_is_equal(&reverse)),
                    u8::from(split.plain_is_equal(&combined)),
                    u8::from(combined.plain_is_equal(&named)),
                    skipped.len(),
                    zero.len()
                ),
                fixture.lines().next().unwrap(),
            );

            let map_space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).unwrap();
            let multi = MultiAff::new(map_space.clone(), vec![value]);
            let split = PwMultiAff::empty(map_space.clone(), None)
                .add_piece(p0.clone(), multi.clone())
                .add_piece(p2.clone(), multi.clone());
            let reverse = PwMultiAff::empty(map_space.clone(), None)
                .add_piece(p2, multi.clone())
                .add_piece(p0, multi.clone());
            let combined =
                PwMultiAff::empty(map_space.clone(), None).add_piece(merged.clone(), multi.clone());
            let skipped =
                PwMultiAff::empty(map_space, None).add_piece(Set::empty(domain_space), multi);
            let zero = split.clone().drop_range_dims(..);
            let explicit = PwMultiAff::empty_in_space(zero.space().clone(), Some(merged.clone()));
            assert_eq!(explicit.pieces().len(), 1);
            assert!(explicit.plain_is_equal(&zero));
            assert!(split.is_disjoint());
            assert_eq!(
                zero.pieces()
                    .map(|(_, value)| value.len())
                    .collect::<Vec<_>>(),
                [0, 0]
            );
            assert_eq!(
                format!(
                    "MULTI|{},{},{},{},{}",
                    u8::from(split.plain_is_equal(&reverse)),
                    u8::from(split.plain_is_equal(&combined)),
                    skipped.len(),
                    zero.len(),
                    u8::from(Set::plain_union_is_equal(&[&zero.domain()], &[&merged]))
                ),
                fixture.lines().nth(1).unwrap(),
            );
        });
    }

    #[test]
    fn parameter_domain_expression_surgery_keeps_full_space_and_values_consistent() {
        Context::with(|ctx| {
            let params = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
            let result_space = SetSpace::set_from_params(params.clone())
                .into_space()
                .insert_dims(SpaceDim::Set, 0, 1)
                .set_tuple_name(SpaceTuple::Set, "R");
            let affine =
                Aff::from_coefficients(LocalSpace::from(params), 1_i64, ctx.int_vec([0, 1]));
            let piece = PwAff::from_aff(affine.clone()).set_range_tuple_id(ctx.id("R"));
            let moved = piece.clone().move_params_to_domain(0, ..);
            assert!(moved.space().is_map());
            assert_eq!(moved.space().n_param(), 0);
            assert_eq!(moved.space().tuple_dim(SpaceTuple::In), Some(1));
            assert_eq!(moved.space().tuple_name(SpaceTuple::Out), Some("R"));
            let (domain, value) = moved.pieces().next().unwrap();
            assert_eq!(domain.space(), moved.domain_space());
            assert_eq!(value.local_space().space(), moved.domain_space());

            let multi = MultiAff::new_in_space(result_space.clone(), vec![affine]);
            let enlarged = multi.clone().add_domain_dims(1);
            assert_eq!(enlarged.space().tuple_dim(SpaceTuple::In), Some(1));
            assert!(domains_match(
                enlarged.space(),
                enlarged.at(0).local_space().space()
            ));

            let piecewise = PwMultiAff::from_multi_aff(multi);
            let changed = piecewise.drop_domain_dims(..);
            let (domain, value) = changed.pieces().next().unwrap();
            assert!(changed.space().is_map());
            assert_eq!(changed.space(), value.space());
            assert!(domains_match(changed.space(), domain.space()));

            let elements = MultiPwAff::new_in_space(result_space, vec![piece], None)
                .move_params_to_domain(0, ..);
            assert!(elements.space().is_map());
            assert_eq!(elements.space().n_param(), 0);
            assert_eq!(elements.space().tuple_dim(SpaceTuple::In), Some(1));
            assert!(domains_match(
                elements.space(),
                elements.at(0).domain_space()
            ));
        });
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
            assert!(option_set_equal(None, None));
            assert!(!option_set_equal(Some(&domain), None));
            assert!(!option_set_equal(None, Some(&domain)));

            let zero_result = ctx.map_space(0, 1, 0);
            validate_explicit_domain(&zero_result, Some(&domain));
            assert_panics(|| {
                validate_explicit_domain(&zero_result, None);
            });
            assert_panics(|| {
                validate_explicit_domain(
                    &zero_result,
                    Some(&Set::universe(set_space(ctx.set_space(0, 2)))),
                );
            });
            let one_result = ctx.map_space(0, 1, 1);
            validate_explicit_domain(&one_result, None);
            assert_panics(|| {
                validate_explicit_domain(&one_result, Some(&domain));
            });

            assert_panics(|| {
                validate_union_parameters(&ctx.params_space(0), &ctx.set_space(1, 1));
            });
        });
    }

    #[test]
    fn multi_union_range_drop_uses_the_normalized_half_open_range() {
        Context::with(|ctx| {
            let parameters = ctx.params_space(0);
            let elements = (0..4)
                .map(|_| UnionPwAff::empty(parameters.clone()))
                .collect();
            let value = MultiUnionPwAff::new(set_space(ctx.set_space(0, 4)), elements, None);
            let dropped = value.drop_range_dims(1..3);
            assert_eq!(dropped.len(), 2);
            assert_eq!(dropped.space().tuple_dim(SpaceTuple::Set), Some(2));

            let local = LocalSpace::from(ctx.set_space(0, 1));
            let affines = (0..4)
                .map(|constant| {
                    Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([constant, 0]))
                })
                .collect();
            let multi = MultiAff::new(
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
                    .element(0)
                    .to_i64(),
                Some(3)
            );
            assert!(piecewise.drop_range_dims(..).explicit_domain().is_some());
        });
    }
    #[test]
    fn owned_expression_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let make_aff =
                |constant| Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([constant, 0]));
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
                    .element(0)
                    .to_i64(),
                Some(0)
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(pieces.count(), 2);
            assert_eq!(iterator_items(), 3);

            let one_result = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map space");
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
                MapSpace::try_from_space(ctx.map_space(0, 1, 3)).expect("map space"),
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
            let union_set = ["A", "B", "C"]
                .into_iter()
                .fold(UnionSet::empty(ctx.params_space(0)), |union, name| {
                    union.add_set(make_set(name))
                });
            reset_iterator_items();
            let mut sets = union_set.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(sets.len(), 3);
            assert_eq!(sets.next().expect("first union set").n_basic_set(), 1);
            assert_eq!(iterator_items(), 1);
            assert_eq!(sets.count(), 2);
            assert_eq!(iterator_items(), 3);

            let make_map = |domain_name, range_name| {
                crate::Map::universe(
                    MapSpace::try_from_space(
                        ctx.map_space(0, 1, 1)
                            .set_tuple_name(SpaceTuple::In, domain_name)
                            .set_tuple_name(SpaceTuple::Out, range_name),
                    )
                    .expect("map space"),
                )
            };
            let union_map = [("A", "X"), ("A", "Y"), ("B", "Z")].into_iter().fold(
                UnionMap::empty(ctx.params_space(0)),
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
                PwAff::from_aff(Aff::zero_on_domain(LocalSpace::from(
                    ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, name),
                )))
            };
            let union_pw_aff = ["A", "B", "C"]
                .into_iter()
                .fold(UnionPwAff::empty(ctx.params_space(0)), |union, name| {
                    union.add_pw_aff(make_pw_aff(name))
                });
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
                PwAff::from_aff(Aff::zero_on_domain(LocalSpace::from(
                    ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, name),
                )))
            };
            let union_pw_aff = ["A", "B", "C"]
                .into_iter()
                .fold(UnionPwAff::empty(ctx.params_space(0)), |union, name| {
                    union.add_pw_aff(make_pw_aff(name))
                });
            let make_pw_multi_aff = |domain_name, range_name, point| {
                let space = MapSpace::try_from_space(
                    ctx.map_space(0, 1, 1)
                        .set_tuple_name(SpaceTuple::In, domain_name)
                        .set_tuple_name(SpaceTuple::Out, range_name),
                )
                .expect("map space");
                let domain_space = expression_domain_space(space.as_space());
                let affine = Aff::zero_on_domain(LocalSpace::from(domain_space.clone()));
                let domain = singleton_set(&ctx, domain_space, point);
                PwMultiAff::empty(space.clone(), None)
                    .add_piece(domain, MultiAff::new(space, vec![affine]))
            };
            let union_pw_multi_aff = [("A", "X", 0), ("A", "Y", 1), ("B", "Z", 0)]
                .into_iter()
                .fold(
                    UnionPwMultiAff::empty(ctx.params_space(0)),
                    |union, (domain_name, range_name, point)| {
                        union.add_pw_multi_aff(make_pw_multi_aff(domain_name, range_name, point))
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

            let multi_union = MultiUnionPwAff::new(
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
            let union_set = sets
                .into_iter()
                .fold(UnionSet::empty(ctx.params_space(0)), UnionSet::add_set);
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
                    crate::Map::universe(MapSpace::try_from_space(space).expect("map space"))
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union_map = maps
                .into_iter()
                .fold(UnionMap::empty(ctx.params_space(0)), UnionMap::add_map);
            assert_eq!(union_map.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "union-map lookup cost was hashes={hashes}, equalities={equalities}"
            );

            let affines = (0..COUNT)
                .map(|position| {
                    PwAff::from_aff(Aff::zero_on_domain(LocalSpace::from(
                        ctx.set_space(0, 1)
                            .set_tuple_id(SpaceTuple::Set, ctx.id(format!("aff-{position}"))),
                    )))
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union_aff = affines.into_iter().fold(
                UnionPwAff::empty(ctx.params_space(0)),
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
                    let map = MapSpace::try_from_space(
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
                UnionPwMultiAff::empty(ctx.params_space(0)),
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
                let set_union = UnionSet::empty(ctx.params_space(0))
                    .add_set(set_for(1))
                    .add_set(set_for(2));
                assert_eq!(set_union.len(), 2);

                let map_for = |dimensions| {
                    crate::Map::universe(
                        MapSpace::try_from_space(
                            ctx.map_space(0, dimensions, 1)
                                .set_tuple_id(SpaceTuple::In, ctx.id(format!("map-{dimensions}")))
                                .set_tuple_id(SpaceTuple::Out, ctx.id("range")),
                        )
                        .expect("map space"),
                    )
                };
                let map_union = UnionMap::empty(ctx.params_space(0))
                    .add_map(map_for(1))
                    .add_map(map_for(2));
                assert_eq!(map_union.len(), 2);

                let affine_for = |dimensions| {
                    PwAff::from_aff(Aff::zero_on_domain(LocalSpace::from(
                        ctx.set_space(0, dimensions)
                            .set_tuple_id(SpaceTuple::Set, ctx.id(format!("aff-{dimensions}"))),
                    )))
                };
                let affine_union = UnionPwAff::empty(ctx.params_space(0))
                    .add_pw_aff(affine_for(1))
                    .add_pw_aff(affine_for(2));
                assert_eq!(affine_union.len(), 2);

                let multi_for = |dimensions| {
                    let domain_id = ctx.id(format!("multi-{dimensions}"));
                    let map = MapSpace::try_from_space(
                        ctx.map_space(0, dimensions, 1)
                            .set_tuple_id(SpaceTuple::In, domain_id.clone())
                            .set_tuple_id(SpaceTuple::Out, ctx.id("multi-range")),
                    )
                    .expect("map space");
                    let affine = Aff::zero_on_domain(LocalSpace::from(
                        ctx.set_space(0, dimensions)
                            .set_tuple_id(SpaceTuple::Set, domain_id),
                    ));
                    PwMultiAff::from_multi_aff(MultiAff::new(map, vec![affine]))
                };
                let multi_union = UnionPwMultiAff::empty(ctx.params_space(0))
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
            let union = UnionSet::empty(witness.clone());
            let sibling = union.clone();
            reset_outer_allocations();
            let unchanged = union.add_set(empty_set);
            assert_eq!(outer_allocations(), 0);
            assert!(unchanged.plain_is_equal(&sibling));

            let empty_aff = PwAff::empty(set_space(ctx.set_space(2, 1)));
            let affine_union = UnionPwAff::empty(witness);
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
            let shared = UnionSet::empty(ctx.params_space(0)).add_set(first);
            let preserved = shared.clone();
            reset_outer_allocations();
            let changed = shared.add_set(second);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(preserved.len(), 1);
            assert_eq!(changed.len(), 2);

            let explicit_domain = Set::universe(set_space(ctx.set_space(0, 1)));
            let zero_result = PwMultiAff::empty(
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
    fn union_drop_params_releases_dropped_ids_from_indexes() {
        Context::with(|ctx| {
            let dropped = ctx.id("unused");
            let params = || {
                ctx.params_space(1)
                    .set_dim_id(SpaceDim::Param, 0, dropped.clone())
            };
            let set = || {
                ctx.set_space(1, 1)
                    .set_dim_id(SpaceDim::Param, 0, dropped.clone())
            };
            let map = || {
                ctx.map_space(1, 1, 1)
                    .set_dim_id(SpaceDim::Param, 0, dropped.clone())
            };
            let sets = UnionSet::empty(params())
                .add_set(Set::universe(set_space(set())))
                .drop_param_range(0, 1);
            let affines = UnionPwAff::empty(params())
                .add_pw_aff(PwAff::from_aff(Aff::zero_on_domain(
                    LocalSpace::from(set()),
                )))
                .drop_params(..);
            let multi_affines = UnionPwMultiAff::empty(params())
                .add_pw_multi_aff(PwMultiAff::from_multi_aff(MultiAff::new(
                    MapSpace::try_from_space(map()).unwrap(),
                    vec![Aff::zero_on_domain(LocalSpace::from(set()))],
                )))
                .drop_params(..);
            assert_eq!(
                Rc::strong_count(&dropped.0),
                1,
                "a stale key retained the dropped parameter"
            );
            assert!(
                sets.plain_is_equal(
                    &UnionSet::empty(ctx.params_space(0))
                        .add_set(Set::universe(set_space(ctx.set_space(0, 1))))
                )
            );
            assert!(
                affines.plain_is_equal(&UnionPwAff::empty(ctx.params_space(0)).add_pw_aff(
                    PwAff::from_aff(Aff::zero_on_domain(LocalSpace::from(ctx.set_space(0, 1))))
                ))
            );
            assert!(multi_affines.plain_is_equal(
                &UnionPwMultiAff::empty(ctx.params_space(0)).add_pw_multi_aff(
                    PwMultiAff::from_multi_aff(MultiAff::new(
                        MapSpace::try_from_space(ctx.map_space(0, 1, 1)).unwrap(),
                        vec![Aff::zero_on_domain(LocalSpace::from(ctx.set_space(0, 1)))]
                    ))
                )
            ));
        });
    }

    #[test]
    fn grouped_union_removal_repairs_entry_and_group_indexes() {
        Context::with(|ctx| {
            let multi_for = |domain, range, point| {
                let space = ctx
                    .map_space(0, 1, 0)
                    .set_tuple_name(SpaceTuple::In, domain)
                    .set_tuple_name(SpaceTuple::Out, range);
                let set = singleton_set(&ctx, expression_domain_space(&space), point);
                PwMultiAff::empty(MapSpace::try_from_space(space).unwrap(), Some(set))
            };
            let union = UnionPwMultiAff::empty(ctx.params_space(0))
                .add_pw_multi_aff(multi_for("A", "X", 0))
                .add_pw_multi_aff(multi_for("A", "Y", 1))
                .add_pw_multi_aff(multi_for("B", "Z", 0));
            let mut changed = union.clone();
            let inner = Rc::make_mut(&mut changed.0);
            inner.remove_entry(0, 0);
            assert_eq!(inner.len, 2);
            assert_eq!(inner.groups[0].entries.len(), 1);
            assert_eq!(
                inner.groups[0].index[&multi_for("A", "Y", 1).space().tuple_key()],
                0
            );
            inner.remove_entry(0, 0);
            assert_eq!(inner.len, 1);
            assert_eq!(inner.groups.len(), 1);
            assert_eq!(
                inner.index[&multi_for("B", "Z", 0).space().domain_tuple_key()],
                0
            );
            assert_eq!(union.len(), 3);
            let changed = changed.add_pw_multi_aff(multi_for("A", "X", 0));
            assert_eq!(changed.len(), 2);
            assert!(
                changed.plain_is_equal(
                    &UnionPwMultiAff::empty(ctx.params_space(0))
                        .add_pw_multi_aff(multi_for("A", "X", 0))
                        .add_pw_multi_aff(multi_for("B", "Z", 0))
                )
            );
        });
    }

    #[test]
    fn union_equality_ignores_entry_order_and_aligns_parameters() {
        Context::with(|ctx| {
            let parameters = |names: [&str; 2]| {
                ctx.params_space(2)
                    .set_dim_name(SpaceDim::Param, 0, names[0])
                    .set_dim_name(SpaceDim::Param, 1, names[1])
            };
            let left_params = parameters(["p", "q"]);
            let right_params = parameters(["q", "p"]);
            let set_for = |names: [&str; 2], name: &str| {
                Set::universe(set_space(
                    ctx.set_space(2, 1)
                        .set_dim_name(SpaceDim::Param, 0, names[0])
                        .set_dim_name(SpaceDim::Param, 1, names[1])
                        .set_tuple_name(SpaceTuple::Set, name),
                ))
            };
            let left = UnionSet::empty(left_params.clone())
                .add_set(set_for(["p", "q"], "A"))
                .add_set(set_for(["p", "q"], "B"));
            let right = UnionSet::empty(right_params.clone())
                .add_set(set_for(["q", "p"], "B"))
                .add_set(set_for(["q", "p"], "A"));
            assert!(left.plain_is_equal(&right));
            assert!(right.plain_is_equal(&left));
            assert_eq!(left.parameter_space(), &left_params);
            assert_eq!(right.parameter_space(), &right_params);
            assert!(
                !left.plain_is_equal(
                    &UnionSet::empty(right_params.clone())
                        .add_set(set_for(["q", "p"], "A"))
                        .add_set(set_for(["q", "p"], "C"))
                )
            );
        });
    }

    #[test]
    fn union_multi_rejects_overlapping_domains_with_different_ranges() {
        Context::with(|ctx| {
            let multi_for = |name| {
                let space = MapSpace::try_from_space(
                    ctx.map_space(0, 1, 1).set_tuple_name(SpaceTuple::Out, name),
                )
                .unwrap();
                PwMultiAff::from_multi_aff(MultiAff::new(
                    space,
                    vec![Aff::zero_on_domain(LocalSpace::from(ctx.set_space(0, 1)))],
                ))
            };
            let union =
                UnionPwMultiAff::empty(ctx.params_space(0)).add_pw_multi_aff(multi_for("X"));
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                union.clone().add_pw_multi_aff(multi_for("Y"))
            }));
            assert!(result.is_err());
            assert_eq!(union.len(), 1);
        });
    }

    #[test]
    fn semantic_union_same_key_insertion_uses_family_policy() {
        Context::with(|ctx| {
            let set_runtime = ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "S");
            let make_pw_aff = |point| {
                let domain = singleton_set(&ctx, set_runtime.clone(), point);
                let value = Aff::zero_on_domain(LocalSpace::from(set_runtime.clone()));
                PwAff::empty(set_space(set_runtime.clone())).add_piece(domain, value)
            };
            let union_aff = UnionPwAff::empty(ctx.params_space(0)).add_pw_aff(make_pw_aff(0));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    union_aff.clone().add_pw_aff(make_pw_aff(1))
                }))
                .is_err()
            );
            assert_eq!(union_aff.len(), 1);

            let map_runtime = ctx
                .map_space(0, 1, 1)
                .set_tuple_name(SpaceTuple::In, "D")
                .set_tuple_name(SpaceTuple::Out, "R");
            let map_space = MapSpace::try_from_space(map_runtime.clone()).expect("map space");
            let domain_runtime = expression_domain_space(&map_runtime);
            let make_pw_multi_aff = |point| {
                let domain = singleton_set(&ctx, domain_runtime.clone(), point);
                let value = MultiAff::new(
                    map_space.clone(),
                    vec![Aff::zero_on_domain(LocalSpace::from(
                        domain_runtime.clone(),
                    ))],
                );
                PwMultiAff::empty(map_space.clone(), None).add_piece(domain, value)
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
            let affine = Aff::from_coefficients(
                LocalSpace::from(source_set.clone()),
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
                    .map(|position| coefficients
                        .element(position)
                        .to_i64()
                        .expect("small integer"))
                    .collect::<Vec<_>>(),
                vec![7, 11, 13, 17]
            );
            assert_eq!(union.parameter_space().dim_id(SpaceDim::Param, 0), Some(&q));
            assert_eq!(union.parameter_space().dim_id(SpaceDim::Param, 1), Some(&p));

            let source_map = ctx
                .map_space(2, 1, 1)
                .set_dim_id(SpaceDim::Param, 0, q)
                .set_dim_id(SpaceDim::Param, 1, p)
                .set_tuple_id(SpaceTuple::In, tuple)
                .set_tuple_id(SpaceTuple::Out, ctx.id("R"));
            let map_affine = Aff::from_coefficients(
                LocalSpace::from(source_set),
                1_i64,
                ctx.int_vec([19, 23, 29, 31]),
            );
            let multi = MultiAff::new(
                MapSpace::try_from_space(source_map).expect("map space"),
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
                    .map(|position| coefficients
                        .element(position)
                        .to_i64()
                        .expect("small integer"))
                    .collect::<Vec<_>>(),
                vec![19, 23, 29, 31]
            );
        });
    }
    #[test]
    fn nan_bearing_union_alias_equality_matches_c() {
        Context::with(|ctx| {
            let map_runtime = ctx.map_space(0, 1, 1);
            let map_space = MapSpace::try_from_space(map_runtime.clone()).expect("map space");
            let domain_runtime = expression_domain_space(&map_runtime);
            let nan = Aff::nan_on_domain(LocalSpace::from(domain_runtime));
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
            assert!(union_piecewise.plain_is_equal(&union_piecewise.clone()));
            assert!(union_piecewise_multi.plain_is_equal(&union_piecewise_multi.clone()));
            assert!(
                !union_piecewise
                    .plain_is_equal(&UnionPwAff::empty(ctx.params_space(0)).add_pw_aff(piecewise))
            );
            assert!(!union_piecewise_multi.plain_is_equal(
                &UnionPwMultiAff::empty(ctx.params_space(0)).add_pw_multi_aff(piecewise_multi)
            ));
        });
    }
}
