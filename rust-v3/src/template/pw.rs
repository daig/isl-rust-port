use crate::aff::{
    ensure_expression_domain_tuple, expression_domain_space, multi_result_tuple, parameters_match,
};
use crate::space::normalize_range;
use crate::{Context, IslError, IslResult, Set, SetSpace, Space, SpaceDim};
use core::ops::RangeBounds;
use std::rc::Rc;

/// Group pieces with plainly equal base expressions and compare the unions of
/// their domains. This implements the structural portion of C's sort/merge
/// normalization, without requiring an ordering on base expression objects.
fn pieces_plain_is_equal<'a, T: 'a>(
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

fn domains_are_disjoint<'a>(domains: impl Iterator<Item = &'a Set> + Clone) -> IslResult<bool> {
    let others = domains.clone();
    for (position, left) in domains.enumerate() {
        for right in others.clone().skip(position + 1) {
            left.ctx().check_tick()?;
            if !left.is_plainly_disjoint(right) && !left.try_is_disjoint_from(right)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub(crate) trait PwValue: Clone {
    fn ctx(&self) -> &Context;
    fn is_default_omitted(&self) -> bool {
        false
    }
    fn align_params_to_mut(&mut self, model: &Space);
    fn involves_nan(&self) -> bool;
    fn plain_is_equal(&self, other: &Self) -> bool;
    fn reset_result_space(&mut self, _: &Space) {}
    fn validate_piece(&self, space: &Space, domain_space: Option<&Space>, domain: &Set);
}

pub(crate) trait PwDimValue: PwValue {
    fn insert_domain_or_param_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize);
    fn drop_domain_or_param_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize);
    fn move_domain_and_param_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    );
}

pub(crate) trait PwMeta<V>: Clone + Eq {
    fn domain_space(&self) -> Option<&Space> {
        None
    }
    fn domain_space_mut(&mut self) -> Option<&mut Space> {
        None
    }
    fn validate_value(&self, _: &V) {}
    fn same_kind(&self, _: &Self) -> bool {
        true
    }
}

impl<V> PwMeta<V> for () {}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ScalarPwMeta {
    pub(crate) domain_space: Space,
}

impl<V> PwMeta<V> for ScalarPwMeta {
    fn domain_space(&self) -> Option<&Space> {
        Some(&self.domain_space)
    }
    fn domain_space_mut(&mut self) -> Option<&mut Space> {
        Some(&mut self.domain_space)
    }
}

#[cfg(feature = "polynomial")]
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct FoldPwMeta {
    pub(crate) kind: crate::FoldKind,
    pub(crate) domain_space: Space,
}

#[cfg(feature = "polynomial")]
impl PwMeta<crate::QPolynomialFold> for FoldPwMeta {
    fn domain_space(&self) -> Option<&Space> {
        Some(&self.domain_space)
    }
    fn domain_space_mut(&mut self) -> Option<&mut Space> {
        Some(&mut self.domain_space)
    }
    fn validate_value(&self, value: &crate::QPolynomialFold) {
        assert_eq!(self.kind, value.kind(), "fold-kind mismatch");
    }
    fn same_kind(&self, other: &Self) -> bool {
        self.kind == other.kind
    }
}

#[derive(Clone)]
pub(crate) struct PwPiece<V> {
    pub(crate) domain: Set,
    pub(crate) value: V,
}

#[derive(Clone)]
struct PwInner<V, M> {
    space: Space,
    meta: M,
    pieces: Vec<PwPiece<V>>,
}

#[derive(Clone)]
pub(crate) struct PwCore<V, M = ()>(Rc<PwInner<V, M>>);

impl<V: PwValue, M: PwMeta<V>> PwCore<V, M> {
    pub(crate) fn empty(space: Space, meta: M) -> Self {
        Self(crate::cow::new(PwInner {
            space,
            meta,
            pieces: Vec::new(),
        }))
    }

    pub(crate) fn ctx(&self) -> &Context {
        self.space().ctx()
    }
    pub(crate) fn space(&self) -> &Space {
        &self.0.space
    }
    pub(crate) fn meta(&self) -> &M {
        &self.0.meta
    }
    pub(crate) fn len(&self) -> usize {
        self.0.pieces.len()
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.0.pieces.is_empty()
    }

    pub(crate) fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, V)> + '_ {
        self.0.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone(), piece.value.clone())
        })
    }

    pub(crate) fn into_pieces(self) -> Vec<PwPiece<V>> {
        Rc::unwrap_or_clone(self.0).pieces
    }

    pub(crate) fn try_is_disjoint(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        domains_are_disjoint(self.0.pieces.iter().map(|piece| &piece.domain))
    }

    pub(crate) fn domain(&self) -> Set {
        let space = self
            .meta()
            .domain_space()
            .cloned()
            .unwrap_or_else(|| expression_domain_space(self.space()));
        let domain = SetSpace::try_from_space(space).expect("map domain set space");
        self.0
            .pieces
            .iter()
            .fold(Set::empty(domain), |domain, piece| {
                domain.append_same_space(piece.domain.clone())
            })
    }

    #[track_caller]
    pub(crate) fn set_range_tuple_id<'name>(mut self, id: impl crate::IntoIdArg<'name>) -> Self {
        let space = self
            .space()
            .clone()
            .set_tuple_id(multi_result_tuple(self.space()), id);
        let inner = crate::cow::make_mut(&mut self.0);
        for piece in &mut inner.pieces {
            piece.value.reset_result_space(&space);
        }
        inner.space = space;
        self
    }

    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set, value: V) -> Self {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(value.ctx());
        if domain.plain_is_empty() || value.is_default_omitted() {
            return self;
        }
        self.meta().validate_value(&value);
        value.validate_piece(self.space(), self.meta().domain_space(), &domain);
        crate::cow::make_mut(&mut self.0)
            .pieces
            .push(PwPiece { domain, value });
        self
    }

    #[track_caller]
    pub(crate) fn align_params_to(mut self, model: &Space) -> Self {
        self.align_params_to_mut(model);
        self
    }

    #[track_caller]
    pub(crate) fn align_params_to_mut(&mut self, model: &Space) {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.space(), model) {
            return;
        }
        self.transform_domain(
            |space| {
                space.align_params_to_mut(model);
            },
            |domain| {
                domain.align_params_to_mut(model);
            },
            |domain, value| {
                domain.align_params_to_mut(model);
                value.align_params_to_mut(model);
            },
        );
    }

    pub(crate) fn try_domains_are_disjoint(&self, other: &Self) -> IslResult<bool> {
        self.ctx().assert_same(other.ctx());
        for left in &self.0.pieces {
            for right in &other.0.pieces {
                self.ctx().check_tick()?;
                if !left.domain.is_plainly_disjoint(&right.domain)
                    && !left.domain.try_is_disjoint_from(&right.domain)?
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    pub(crate) fn try_union_add_same_space_mut(&mut self, other: Self) -> IslResult<()> {
        self.ctx().assert_same(other.ctx());
        if self.space() != other.space() {
            return Err(IslError::Invalid(
                "piecewise expression spaces differ".into(),
            ));
        }
        if !self.try_domains_are_disjoint(&other)? {
            return Err(IslError::Invalid(
                "piecewise expression domains overlap".into(),
            ));
        }
        let other = Rc::unwrap_or_clone(other.0);
        crate::cow::make_mut(&mut self.0)
            .pieces
            .extend(other.pieces);
        Ok(())
    }

    pub(crate) fn involves_nan(&self) -> bool {
        self.0.pieces.iter().any(|piece| piece.value.involves_nan())
    }

    #[track_caller]
    pub(crate) fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        // A shared piecewise allocation still compares unequal if it contains NaN.
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        Rc::ptr_eq(&self.0, &other.0)
            || (self.meta().same_kind(other.meta())
                && self.space() == other.space()
                && pieces_plain_is_equal(
                    self.0
                        .pieces
                        .iter()
                        .map(|piece| (&piece.domain, &piece.value)),
                    other
                        .0
                        .pieces
                        .iter()
                        .map(|piece| (&piece.domain, &piece.value)),
                    V::plain_is_equal,
                ))
    }

    fn transform_domain(
        &mut self,
        update_space: impl FnOnce(&mut Space),
        update_meta: impl FnOnce(&mut Space),
        mut update_piece: impl FnMut(&mut Set, &mut V),
    ) {
        let inner = crate::cow::make_mut(&mut self.0);
        update_space(&mut inner.space);
        if let Some(domain_space) = inner.meta.domain_space_mut() {
            update_meta(domain_space);
        }
        for piece in &mut inner.pieces {
            update_piece(&mut piece.domain, &mut piece.value);
        }
    }

    pub(crate) fn transform_range(
        &mut self,
        update_space: impl FnOnce(&mut Space),
        mut update_value: impl FnMut(&mut V),
    ) {
        let inner = crate::cow::make_mut(&mut self.0);
        update_space(&mut inner.space);
        for piece in &mut inner.pieces {
            update_value(&mut piece.value);
        }
    }

    pub(crate) fn drop_dims_with(
        &mut self,
        dim: SpaceDim,
        position: usize,
        count: usize,
        mut drop_value: impl FnMut(&mut V, SpaceDim, usize, usize),
    ) {
        self.transform_domain(
            |space| {
                let dim = expression_dim(space, dim);
                space.drop_dims_mut(dim, position, count);
            },
            |space| space.drop_dims_mut(dim, position, count),
            |domain, value| {
                domain.drop_dims_mut(dim, position, count);
                drop_value(value, dim, position, count);
            },
        );
    }
}

// Local domain dimensions address the input tuple of the full expression.
pub(crate) fn expression_dim(space: &mut Space, dim: SpaceDim) -> SpaceDim {
    if dim == SpaceDim::Set {
        ensure_expression_domain_tuple(space);
        SpaceDim::In
    } else {
        dim
    }
}

impl<V: PwValue> PwCore<V, ScalarPwMeta> {
    pub(crate) fn reset_scalar_domain_space(
        &mut self,
        domain: &Space,
        reset_value: impl Fn(&mut V, &Space),
    ) {
        let space = self.space().clone().replace_expression_domain(domain);
        let inner = crate::cow::make_mut(&mut self.0);
        inner.space = space;
        inner.meta.domain_space = domain.clone();
        for piece in &mut inner.pieces {
            piece.domain.reset_equal_dim_space(domain.clone());
            reset_value(&mut piece.value, domain);
        }
    }
}

impl<V: PwDimValue, M: PwMeta<V>> PwCore<V, M> {
    pub(crate) fn insert_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        self.transform_domain(
            |space| {
                let dim = expression_dim(space, dim);
                space.insert_dims_mut(dim, position, count);
            },
            |space| space.insert_dims_mut(dim, position, count),
            |domain, value| {
                domain.insert_dims_mut(dim, position, count);
                value.insert_domain_or_param_dims_mut(dim, position, count);
            },
        );
    }

    pub(crate) fn drop_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        self.drop_dims_with(dim, position, count, V::drop_domain_or_param_dims_mut);
    }

    pub(crate) fn move_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    ) {
        self.transform_domain(
            |space| {
                let dst = expression_dim(space, dst);
                let src = expression_dim(space, src);
                space.move_dims_mut(dst, dst_pos, src, src_pos, count);
            },
            |space| space.move_dims_mut(dst, dst_pos, src, src_pos, count),
            |domain, value| {
                domain.move_dims_mut(dst, dst_pos, src, src_pos, count);
                value.move_domain_and_param_dims_mut(dst, dst_pos, src, src_pos, count);
            },
        );
    }

    pub(crate) fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    pub(crate) fn add_domain_dims(self, count: usize) -> Self {
        let position = self.meta().domain_space().map_or_else(
            || self.space().dim(SpaceDim::In).unwrap_or(0),
            |domain| {
                domain
                    .dim(SpaceDim::Set)
                    .expect("piecewise-affine domain must be set-shaped")
            },
        );
        self.insert_domain_dims(position, count)
    }

    pub(crate) fn insert_params(mut self, position: usize, count: usize) -> Self {
        self.insert_dims_mut(SpaceDim::Param, position, count);
        self
    }

    pub(crate) fn insert_domain_dims(mut self, position: usize, count: usize) -> Self {
        self.insert_dims_mut(SpaceDim::Set, position, count);
        self
    }

    pub(crate) fn drop_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        self.drop_dims_mut(SpaceDim::Param, position, count);
        self
    }

    fn domain_dim(&self) -> usize {
        self.meta().domain_space().map_or_else(
            || self.space().dim(SpaceDim::In).unwrap_or(0),
            |domain| domain.dim(SpaceDim::Set).expect("piecewise-affine domain"),
        )
    }

    pub(crate) fn drop_domain_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.domain_dim(), range);
        self.drop_dims_mut(SpaceDim::Set, position, count);
        self
    }

    pub(crate) fn move_params_to_domain(
        mut self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), source);
        self.move_dims_mut(SpaceDim::Set, destination, SpaceDim::Param, position, count);
        self
    }

    pub(crate) fn move_domain_to_params(
        mut self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let (position, count) = normalize_range(self.domain_dim(), source);
        self.move_dims_mut(SpaceDim::Param, destination, SpaceDim::Set, position, count);
        self
    }
}

macro_rules! pw_methods {
    () => {
        $crate::template::forward_methods! {
            fn ctx(&self) -> &crate::Context => self.core.ctx();

            fn space(&self) -> &crate::Space => self.core.space();

            fn len(&self) -> usize => self.core.len();

            fn is_empty(&self) -> bool => self.core.is_empty();

            /// Whether all pairs of piece domains are disjoint.
            ///
            /// # Panics
            ///
            /// Panics if the check fails or the context interrupts it.
            fn is_disjoint(&self) -> bool => self.try_is_disjoint().expect("piecewise disjointness check failed");

            /// Test whether all pairs of piece domains are disjoint.
            ///
            /// # Errors
            ///
            /// Returns an error if the check fails or the context interrupts it.
            fn try_is_disjoint(&self) -> crate::IslResult<bool> => self.core.try_is_disjoint();

            /// # Panics
            ///
            /// Panics if the operands belong to different contexts.
            #[track_caller]
            fn plain_is_equal(&self, other: &Self) -> bool => self.core.plain_is_equal(&other.core);

            /// The union of the domains of all pieces.
            fn domain(&self) -> crate::Set => self.core.domain();

            /// Align parameters to the model by identifier.
            ///
            /// # Panics
            ///
            /// Panics if contexts differ or parameters requiring alignment are unnamed.
            #[track_caller]
            fn align_params(self, model: &crate::Space) -> Self => Self { core: self.core.align_params_to(model) };
        }
    };
}
pub(crate) use pw_methods;

macro_rules! scalar_pw_methods {
    () => {
        $crate::template::forward_methods! {
            fn domain_space(&self) -> &Space => &self.core.meta().domain_space;

            #[track_caller]
            fn set_range_tuple_id<'name>(self, id: impl crate::IntoIdArg<'name>) -> Self =>
                Self { core: self.core.set_range_tuple_id(id) };
        }
    };
}
pub(crate) use scalar_pw_methods;

macro_rules! pw_dim_methods {
    () => {
        $crate::template::forward_methods! {
            #[track_caller]
            fn add_params(self, count: usize) -> Self => Self { core: self.core.add_params(count) };

            #[track_caller]
            /// # Panics
            ///
            /// Panics if the domain is not set-shaped or the resulting dimension count overflows.
            fn add_domain_dims(self, count: usize) -> Self => Self { core: self.core.add_domain_dims(count) };

            #[track_caller]
            fn insert_params(self, position: usize, count: usize) -> Self =>
                Self { core: self.core.insert_params(position, count) };

            #[track_caller]
            fn insert_domain_dims(self, position: usize, count: usize) -> Self =>
                Self { core: self.core.insert_domain_dims(position, count) };

            #[track_caller]
            fn drop_params(self, range: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.drop_params(range) };

            #[track_caller]
            /// # Panics
            ///
            /// Panics if the domain is not set-shaped or `range` is out of bounds.
            fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.drop_domain_dims(range) };

            #[track_caller]
            fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.move_params_to_domain(destination, source) };

            #[track_caller]
            /// # Panics
            ///
            /// Panics if the domain is not set-shaped or either source or destination is out of bounds.
            fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.move_domain_to_params(destination, source) };
        }
    };
}
pub(crate) use pw_dim_methods;

// Adapt the scalar and tuple values' inherent operations to piece storage.
macro_rules! impl_pw_value {
    ($value:ty, $nan:ident, $($method:item),* $(,)?) => {
        impl $crate::template::pw::PwValue for $value {
            fn ctx(&self) -> &$crate::Context { self.ctx() }
            fn align_params_to_mut(&mut self, model: &$crate::Space) { self.align_params_to_mut(model); }
            fn involves_nan(&self) -> bool { self.$nan() }
            fn plain_is_equal(&self, other: &Self) -> bool { self.plain_is_equal(other) }
            $($method)*
        }
    };
}
pub(crate) use impl_pw_value;
