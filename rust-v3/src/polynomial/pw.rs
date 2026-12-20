use super::{dim_offset, dim_size, normalize_range, set_space, space_dim};
use crate::aff::{
    expression_domain_space, multi_result_tuple, parameters_match, scalar_expression_space,
};
use crate::int::Int;
use crate::math::seq;
use crate::relation::check_named_alignment;
use crate::storage::IntVec;
use crate::template::pw::{
    PwCore, PwMeta, PwValue, ScalarPwMeta, impl_pw_value, pw_dim_methods, pw_methods,
    scalar_pw_methods,
};
use crate::template::union::{UnionSingleCore, impl_union_entry, union_methods};
use crate::{
    BasicSet, Constraint, Id, IntoName, IntoVal, LimitResult, LocalSpace, LpResult, Point, PwAff,
    QPolynomial, Set, SetDim, SetSpace, Space, SpaceDim, UnionSet, Val,
};
use core::{fmt, ops::RangeBounds};

pub(super) fn with_expression_domain(full: Space, domain: &Space) -> Space {
    full.ctx().assert_same(domain.ctx());
    if full.is_map() && domain.is_params() {
        let mut range = crate::MapSpace::try_from_space(full)
            .expect("map expression")
            .range()
            .into_space();
        range.replace_param_ids(domain);
        range
    } else if full.is_set() && domain.is_proper_set() {
        full.into_range_map_raw().replace_expression_domain(domain)
    } else {
        full.replace_expression_domain(domain)
    }
}

macro_rules! coalesce_pieces {
    ($value:ty) => {
        /// Merge equal pieces and coalesce their domains.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        #[track_caller]
        pub fn coalesce(self) -> LimitResult<Self> {
            let mut core = PwCore::empty(self.space().clone(), self.core.meta().clone());
            core.ctx().check_tick()?;
            let mut groups: Vec<(Set, $value)> = Vec::new();
            for piece in self.core.into_pieces() {
                core.ctx().check_tick()?;
                let mut matched = None;
                for (k, (_, value)) in groups.iter().enumerate() {
                    core.ctx().check_tick()?;
                    if value.plain_is_equal(&piece.value) {
                        matched = Some(k);
                        break;
                    }
                }
                if let Some(k) = matched {
                    groups[k].0 = groups[k].0.clone().union(piece.domain)?;
                } else {
                    groups.push((piece.domain, piece.value));
                }
            }
            for (domain, value) in groups {
                core = core.add_piece(domain.coalesce()?, value);
            }
            Ok(Self { core })
        }
    };
}

macro_rules! coalesce_union_pieces {
    ($empty:expr, $insert:ident) => {
        /// Coalesce the pieces of every polynomial in the union.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        #[track_caller]
        pub fn coalesce(self) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            let mut result = ($empty)(&self);
            for entry in self.entries() {
                self.ctx().check_tick()?;
                result.core = result.core.$insert(entry.coalesce()?)?;
            }
            Ok(result)
        }
    };
}

macro_rules! polynomial_union_entry {
    ($entry:ty, $value:ty) => {
        impl_union_entry!(
            $entry,
            domain_space,
            align_params,
            fn involves_nan(&self) -> bool {
                self.core.involves_nan()
            },
            fn drop_params(mut self, position: usize, count: usize) -> Self {
                self.core.drop_dims_with(
                    SpaceDim::Param,
                    position,
                    count,
                    |value, _, position, count| {
                        <$value>::drop_params_mut(value, position, count);
                    },
                );
                self
            }
        );
    };
}

pub(super) fn partition_binary<V: PwValue, M: PwMeta<V>>(
    left: PwCore<V, M>,
    right: PwCore<V, M>,
    include_remainders: bool,
    mut combine: impl FnMut(&Set, V, V) -> LimitResult<V>,
) -> LimitResult<PwCore<V, M>> {
    left.ctx().assert_same(right.ctx());
    let ctx = left.ctx().clone();
    ctx.check_tick()?;
    assert!(
        left.space() == right.space() && left.meta().same_kind(right.meta()),
        "incompatible piecewise polynomial spaces or fold kinds"
    );
    let mut result = PwCore::empty(left.space().clone(), left.meta().clone());
    let left = left.into_pieces();
    let mut right = right.into_pieces();
    for piece in left {
        ctx.check_tick()?;
        let original = piece.domain;
        let mut remaining = original.clone();
        for other in &mut right {
            ctx.check_tick()?;
            let common = original.clone().intersect(other.domain.clone())?;
            if common.plain_is_empty() {
                continue;
            }
            let value = combine(&common, piece.value.clone(), other.value.clone())?;
            result = result.add_piece(common, value);
            if include_remainders {
                remaining = remaining.subtract(other.domain.clone())?;
                other.domain = other.domain.clone().subtract(original.clone())?;
            }
        }
        if include_remainders {
            result = result.add_piece(remaining, piece.value);
        }
    }
    if include_remainders {
        for piece in right {
            ctx.check_tick()?;
            result = result.add_piece(piece.domain, piece.value);
        }
    }
    Ok(result)
}

pub(super) fn transform_pieces<V: PwValue, M: PwMeta<V>>(
    core: PwCore<V, M>,
    mut result: PwCore<V, M>,
    mut transform: impl FnMut(Set, V) -> LimitResult<(Set, V)>,
) -> LimitResult<PwCore<V, M>> {
    core.ctx().assert_same(result.ctx());
    for piece in core.into_pieces() {
        result.ctx().check_tick()?;
        let (domain, value) = transform(piece.domain, piece.value)?;
        result = result.add_piece(domain, value);
    }
    Ok(result)
}

pub(super) fn restrict_wrapped(domain: Set, restriction: Set, range: bool) -> LimitResult<Set> {
    domain.ctx().assert_same(restriction.ctx());
    let map = domain.unwrap();
    if range {
        Ok(map.intersect_range(restriction)?.wrap())
    } else {
        Ok(map.intersect_domain(restriction)?.wrap())
    }
}

macro_rules! piecewise_operations {
    ($value:ty) => {
        #[must_use]
        pub fn is_zero(&self) -> bool {
            self.is_empty()
        }

        #[must_use]
        pub fn involves_nan(&self) -> bool {
            self.core.involves_nan()
        }

        #[must_use]
        pub fn dim(&self, dim: SetDim) -> usize {
            dim_size(self.domain_space(), dim)
        }

        #[must_use]
        pub fn has_equal_space(&self, other: impl std::borrow::Borrow<Self>) -> bool {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            self.space() == other.space()
        }

        #[must_use]
        pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize> {
            self.domain_space().find_dim_by_name(space_dim(dim), name)
        }

        #[must_use]
        #[track_caller]
        pub fn involves_param_id(&self, id: &Id) -> bool {
            self.ctx().clone().structural(|| {
                self.ctx().assert_same(id.ctx());
                self.checked_involves_param_id(id)
                    .expect("piecewise parameter test failed")
            })
        }

        /// Test whether the parameter with the given identifier is used.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        #[track_caller]
        pub(crate) fn checked_involves_param_id(&self, id: &Id) -> LimitResult<bool> {
            self.ctx().assert_same(id.ctx());
            self.ctx().record_op();
            for pos in 0..self.dim(SetDim::Param) {
                self.ctx().record_op();
                if self.domain_space().dim_id(SpaceDim::Param, pos) == Some(id)
                    && self.checked_involves_dims(SetDim::Param, pos..=pos)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }

        #[must_use]
        #[track_caller]
        pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
            self.ctx().clone().structural(|| {
                self.checked_involves_dims(dim, range)
                    .expect("piecewise dimension test failed")
            })
        }

        /// Test whether the expression depends on any of the selected dimensions.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub(crate) fn checked_involves_dims(
            &self,
            dim: SetDim,
            range: impl RangeBounds<usize>,
        ) -> LimitResult<bool> {
            self.ctx().record_op();
            let (first, count) = normalize_range(self.dim(dim), range);
            for (domain, value) in self.pieces() {
                self.ctx().record_op();
                if set_involves_dims(&domain, dim, first, count)?
                    || value.checked_involves_dims(dim, first..first + count)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }

        /// Test a predicate on all the pieces.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation. Callback errors are propagated.
        #[track_caller]
        pub fn every_piece(
            &self,
            mut f: impl FnMut(Set, $value) -> LimitResult<bool>,
        ) -> LimitResult<bool> {
            self.ctx().check_tick()?;
            for (domain, value) in self.pieces() {
                self.ctx().check_tick()?;
                if !f(domain, value)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }

        /// Visit pieces with the local variables in their guards lifted into the domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation. Callback errors are propagated.
        #[track_caller]
        pub fn foreach_lifted_piece(
            &self,
            mut f: impl FnMut(Set, $value) -> LimitResult<()>,
        ) -> LimitResult<()> {
            self.ctx().check_tick()?;
            self.pieces().try_for_each(|(domain, value)| {
                self.ctx().check_tick()?;
                if domain
                    .basic_sets()
                    .all(|basic| basic.local_space().n_div() == 0)
                {
                    return f(domain, value);
                }
                for basic in domain.compute_divs()?.basic_sets() {
                    self.ctx().check_tick()?;
                    if basic.local_space().n_div() == 0 {
                        f(Set::from_basic_set(basic), value.clone())?;
                        continue;
                    }
                    let basic = basic.lift()?;
                    let space = basic.space().clone();
                    f(Set::from_basic_set(basic), value.lift_with_domain(&space)?)?;
                }
                Ok(())
            })
        }

        /// Combine expressions whose piece domains are disjoint.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn add_disjoint(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.space(), other.space());
            let mut left = self.checked_align_params(other.space())?;
            let right = other.checked_align_params(left.space())?;
            if left.domain_space() != right.domain_space()
                || !PwMeta::<$value>::same_kind(left.core.meta(), right.core.meta())
            {
                panic!("incompatible piecewise polynomial spaces or fold kinds");
            }
            left.core.try_union_add_same_space_mut(right.core)?;
            Ok(left)
        }

        /// Restrict the expression to the given domain.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_domain(self, domain: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            let (value, domain) = self.align_set(domain)?;
            if value.domain_space() != domain.space() {
                panic!("piecewise polynomial and restriction spaces differ");
            }
            value.restrict(|set| set.intersect(domain.clone()).map_err(Into::into))
        }

        /// Remove the given domain from the expression.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn subtract_domain(self, domain: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            let (value, domain) = self.align_set(domain)?;
            if value.domain_space() != domain.space() {
                panic!("piecewise polynomial and restriction spaces differ");
            }
            value.restrict(|set| set.subtract(domain.clone()).map_err(Into::into))
        }

        /// Restrict the expression to the given parameter constraints.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_params(self, params: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
            let params = params.borrow().clone();
            self.ctx().assert_same(params.ctx());
            let (value, params) = self.align_set(params)?;
            value.restrict(|domain| domain.intersect_params(params.clone()).map_err(Into::into))
        }

        /// Restrict the input tuple of the wrapped domain.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_domain_wrapped_domain(
            self,
            domain: impl std::borrow::Borrow<Set>,
        ) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            let (value, domain) = self.align_set(domain)?;
            value.restrict(|set| restrict_wrapped(set, domain.clone(), false))
        }

        /// Restrict the output tuple of the wrapped domain.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_domain_wrapped_range(
            self,
            domain: impl std::borrow::Borrow<Set>,
        ) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            let (value, domain) = self.align_set(domain)?;
            value.restrict(|set| restrict_wrapped(set, domain.clone(), true))
        }

        /// Fix a domain dimension to an integer value and simplify the expressions.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn fix_val(self, dim: SetDim, pos: usize, value: impl IntoVal) -> LimitResult<Self> {
            let value = value.into_val(self.ctx());
            self.ctx().check_tick()?;
            if pos >= self.dim(dim) || !value.is_integer() {
                panic!("invalid piecewise polynomial fix dimension or value");
            }
            self.restrict(|domain| domain.fix_val(dim, pos, &value).map_err(Into::into))
        }

        /// Align the parameters to the model by identifier.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub(crate) fn checked_align_params(self, model: &Space) -> LimitResult<Self> {
            self.ctx().assert_same(model.ctx());
            self.ctx().record_op();
            check_named_alignment(self.space(), model);
            if parameters_match(self.space(), model) {
                return Ok(self);
            }
            let (space, _) = self.space().align_params_to(model);
            let (domain_space, _) = self.domain_space().align_params_to(model);
            let mut meta = self.core.meta().clone();
            *PwMeta::<$value>::domain_space_mut(&mut meta).expect("polynomial domain") =
                domain_space;
            let result = PwCore::empty(space, meta);
            Ok(Self {
                core: transform_pieces(self.core, result, |mut domain, value| {
                    domain.align_params_to_mut(model);
                    Ok((domain, value.checked_align_params(model)?))
                })?,
            })
        }

        fn align_set(self, mut set: Set) -> LimitResult<(Self, Set)> {
            self.ctx().assert_same(set.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.space(), set.space());
            let value = self.checked_align_params(set.space())?;
            set.align_params_to_mut(value.space());
            Ok((value, set))
        }

        fn restrict(self, mut f: impl FnMut(Set) -> LimitResult<Set>) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            let mut result = PwCore::empty(self.space().clone(), self.core.meta().clone());
            for piece in self.core.into_pieces() {
                result.ctx().check_tick()?;
                let domain = f(piece.domain)?;
                if !domain.plain_is_empty() {
                    let value = piece
                        .value
                        .substitute_equalities(domain.clone().affine_hull()?)?;
                    result = result.add_piece(domain, value);
                }
            }
            Ok(Self { core: result })
        }

        /// Simplify the expression using the given context.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn gist(self, context: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
            let context = context.borrow().clone();
            self.ctx().assert_same(context.ctx());
            self.gist_internal(context, false)
        }

        /// Simplify the expression using the given parameter constraints.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn gist_params(self, context: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
            let context = context.borrow().clone();
            self.ctx().assert_same(context.ctx());
            self.gist_internal(context, true)
        }

        fn gist_internal(self, context: Set, params: bool) -> LimitResult<Self> {
            let (value, mut context) = self.align_set(context)?;
            if !params && value.domain_space() != context.space() {
                panic!("piecewise polynomial and gist spaces differ");
            }
            if value.is_empty() {
                return Ok(value);
            }
            let ctx = value.ctx().clone();
            let mut result = PwCore::empty(value.space().clone(), value.core.meta().clone());
            let mut groups: Vec<(Set, $value)> = Vec::new();
            for piece in value.core.into_pieces() {
                ctx.check_tick()?;
                let mut found = None;
                for (i, (_, other)) in groups.iter().enumerate() {
                    ctx.check_tick()?;
                    if other.plain_is_equal(&piece.value) {
                        found = Some(i);
                        break;
                    }
                }
                if let Some(i) = found {
                    groups[i].0 = groups[i].0.clone().union(piece.domain)?;
                } else {
                    groups.push((piece.domain, piece.value));
                }
            }
            if context.plain_is_universe() {
                for (domain, item) in groups {
                    ctx.check_tick()?;
                    result = result.add_piece(domain, item);
                }
                return Ok(Self { core: result });
            }
            if !params {
                context = context.compute_divs()?;
            }
            for (domain, item) in groups {
                ctx.check_tick()?;
                if domain.space() == context.space()
                    && (domain.plain_is_equal(&context) || domain.is_equal(&context)?)
                {
                    let item = item.gist(context.clone())?;
                    let universe = Set::universe(domain.set_space());
                    return Ok(Self {
                        core: PwCore::empty(result.space().clone(), result.meta().clone())
                            .add_piece(universe, item),
                    });
                }
                let intersection = if params {
                    domain.clone().intersect_params(context.clone())?
                } else {
                    domain.clone().intersect(context.clone())?
                };
                if intersection.plain_is_empty() {
                    continue;
                }
                let item = item.gist(intersection)?;
                let domain = if params {
                    domain.gist_params(context.clone())?
                } else {
                    domain.gist(context.clone())?
                };
                result = result.add_piece(domain, item);
            }
            Ok(Self { core: result })
        }

        /// Remove user data from the identifiers in the expression space.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        #[track_caller]
        pub fn reset_user(self) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            let full = self.space().clone().reset_user()?;
            let space = expression_domain_space(&full);
            let mut value = self.reset_domain_space(space)?;
            let core = PwCore::empty(full, value.core.meta().clone());
            value.core = transform_pieces(value.core, core, |domain, value| Ok((domain, value)))?;
            Ok(value)
        }

        /// Replace the domain metadata while preserving its dimension layout.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn reset_domain_space(
            self,
            space: impl std::borrow::Borrow<Space>,
        ) -> LimitResult<Self> {
            let space = space.borrow().clone();
            self.ctx().assert_same(space.ctx());
            self.ctx().check_tick()?;
            if !space.is_set()
                || space.n_param() != self.dim(SetDim::Param)
                || dim_size(&space, SetDim::Set) != self.dim(SetDim::Set)
            {
                panic!("incompatible replacement polynomial domain");
            }
            let full = with_expression_domain(self.space().clone(), &space);
            let mut meta = self.core.meta().clone();
            *PwMeta::<$value>::domain_space_mut(&mut meta).expect("polynomial domain") =
                space.clone();
            let result = PwCore::empty(full, meta);
            Ok(Self {
                core: transform_pieces(self.core, result, |mut domain, value| {
                    domain.reset_equal_dim_space(space.clone());
                    Ok((domain, value.reset_domain_space(space.clone())))
                })?,
            })
        }

        #[must_use]
        /// Set the name of the selected dimension.
        ///
        /// # Panics
        ///
        /// Panics for an invalid position or an interrupted computation.
        pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self {
            self.ctx().clone().structural(|| {
                self.checked_set_dim_name(dim, pos, name)
                    .expect("polynomial dimension naming failed")
            })
        }

        /// Set the name of the selected dimension.
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid position or an interrupted computation.
        #[track_caller]
        pub(crate) fn checked_set_dim_name<'a>(
            self,
            dim: SetDim,
            pos: usize,
            name: impl IntoName<'a>,
        ) -> LimitResult<Self> {
            self.ctx().record_op();
            if pos >= self.dim(dim) {
                panic!("polynomial dimension position out of bounds");
            }
            let space = self
                .domain_space()
                .clone()
                .set_dim_name(space_dim(dim), pos, name);
            self.reset_domain_space(space)
        }

        /// Project the expression domain onto its parameter space.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn project_domain_on_params(self) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            let space = self.domain_space().clone().params();
            let mut meta = self.core.meta().clone();
            *PwMeta::<$value>::domain_space_mut(&mut meta).expect("polynomial domain") =
                space.clone();
            let result = PwCore::empty(with_expression_domain(self.space().clone(), &space), meta);
            Ok(Self {
                core: transform_pieces(self.core, result, |domain, value| {
                    Ok((domain.params()?, value.project_domain_on_params()?))
                })?,
            })
        }

        #[must_use]
        #[track_caller]
        pub fn insert_dims(self, dim: SetDim, pos: usize, count: usize) -> Self {
            self.ctx().clone().structural(|| {
                self.checked_insert_dims(dim, pos, count)
                    .expect("piecewise dimension insertion failed")
            })
        }

        /// Insert dimensions at the given position.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub(crate) fn checked_insert_dims(
            self,
            dim: SetDim,
            pos: usize,
            count: usize,
        ) -> LimitResult<Self> {
            self.ctx().record_op();
            if pos > self.dim(dim) {
                panic!("piecewise dimension position out of bounds");
            }
            self.change_dimensions(
                |space| space.insert_dims(space_dim(dim), pos, count),
                |domain| {
                    if dim == SetDim::Param {
                        domain.insert_params(pos, count)
                    } else {
                        domain.insert_set_dims(pos, count)
                    }
                },
                |value| value.checked_insert_dims(dim, pos, count),
            )
        }

        #[must_use]
        #[track_caller]
        pub fn add_dims(self, dim: SetDim, count: usize) -> Self {
            self.ctx().clone().structural(|| {
                self.checked_add_dims(dim, count)
                    .expect("piecewise dimension insertion failed")
            })
        }

        /// Append dimensions to the selected tuple or parameter list.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub(crate) fn checked_add_dims(self, dim: SetDim, count: usize) -> LimitResult<Self> {
            let pos = self.dim(dim);
            self.checked_insert_dims(dim, pos, count)
        }

        #[must_use]
        #[track_caller]
        pub fn drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self {
            self.ctx().clone().structural(|| {
                self.checked_drop_dims(dim, range)
                    .expect("piecewise dimension drop failed")
            })
        }

        /// Drop the selected dimensions and their terms.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub(crate) fn checked_drop_dims(
            self,
            dim: SetDim,
            range: impl RangeBounds<usize>,
        ) -> LimitResult<Self> {
            self.ctx().record_op();
            let (pos, count) = normalize_range(self.dim(dim), range);
            self.change_dimensions(
                |space| space.drop_dims(space_dim(dim), pos, count),
                |domain| {
                    if dim == SetDim::Param {
                        domain.remove_params(pos..pos + count)
                    } else {
                        domain.remove_set_dims(pos..pos + count)
                    }
                },
                |value| value.checked_drop_dims(dim, pos..pos + count),
            )
        }

        #[must_use]
        #[track_caller]
        pub fn move_dims(
            self,
            dst: SetDim,
            dst_pos: usize,
            src: SetDim,
            range: impl RangeBounds<usize>,
        ) -> Self {
            self.ctx().clone().structural(|| {
                self.checked_move_dims(dst, dst_pos, src, range)
                    .expect("piecewise dimension move failed")
            })
        }

        /// Move the selected dimensions between parameters and the set tuple.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub(crate) fn checked_move_dims(
            self,
            dst: SetDim,
            dst_pos: usize,
            src: SetDim,
            range: impl RangeBounds<usize>,
        ) -> LimitResult<Self> {
            self.ctx().record_op();
            let (pos, count) = normalize_range(self.dim(src), range);
            if dst_pos > self.dim(dst) || (dst == src && count != 0 && dst_pos != pos) {
                panic!("invalid piecewise dimension move");
            }
            self.change_dimensions(
                |space| space.move_dims(space_dim(dst), dst_pos, space_dim(src), pos, count),
                |domain| domain.move_dims((dst, dst_pos), (src, pos), count),
                |value| value.checked_move_dims(dst, dst_pos, src, pos..pos + count),
            )
        }

        fn change_dimensions(
            self,
            space: impl FnOnce(Space) -> Space,
            domain: impl Fn(Set) -> Set,
            value: impl Fn($value) -> LimitResult<$value>,
        ) -> LimitResult<Self> {
            let space = space(self.domain_space().clone());
            let full = with_expression_domain(self.space().clone(), &space);
            let mut meta = self.core.meta().clone();
            *PwMeta::<$value>::domain_space_mut(&mut meta).expect("polynomial domain") =
                space.clone();
            let result = PwCore::empty(full, meta);
            Ok(Self {
                core: transform_pieces(self.core, result, |set, item| {
                    let mut set = domain(set);
                    set.reset_equal_dim_space(space.clone());
                    Ok((set, value(item)?))
                })?,
            })
        }

        /// Drop parameters that do not occur in any expression or its domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        #[track_caller]
        pub fn drop_unused_params(mut self) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            for i in (0..self.dim(SetDim::Param)).rev() {
                self.ctx().check_tick()?;
                if !self.checked_involves_dims(SetDim::Param, i..=i)? {
                    self = self.checked_drop_dims(SetDim::Param, i..=i)?;
                }
            }
            Ok(self)
        }

        /// Reinterpret a parameter domain as a zero-dimensional set domain.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn from_range(self) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            if !self.domain_space().is_params() {
                panic!("piecewise polynomial is not a parameter expression");
            }
            let space = SetSpace::set_from_params(self.domain_space().clone()).into_space();
            self.reset_domain_space(space)
        }
    };
}

macro_rules! union_polynomial_domain {
    ($entry:ty, $insert:ident, $empty:expr) => {
        /// Align the parameters to the model by identifier.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub(crate) fn checked_align_params(self, model: &Space) -> LimitResult<Self> {
            self.ctx().assert_same(model.ctx());
            self.ctx().record_op();
            check_named_alignment(self.parameter_space(), model);
            if parameters_match(self.parameter_space(), model) {
                return Ok(self);
            }
            let (space, _) = self.parameter_space().align_params_to(model);
            let mut result = Self {
                core: UnionSingleCore::empty(*self.core.meta(), space),
            };
            for entry in self.entries() {
                self.ctx().record_op();
                result.core = result
                    .core
                    .try_insert_separate_space(entry.checked_align_params(model)?)?;
            }
            Ok(result)
        }

        #[must_use]
        pub fn dim(&self, dim: SetDim) -> usize {
            dim_size(self.parameter_space(), dim)
        }

        #[must_use]
        pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize> {
            self.parameter_space()
                .find_dim_by_name(space_dim(dim), name)
        }

        #[must_use]
        pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self {
            self.ctx().clone().structural(|| {
                self.checked_set_dim_name(dim, pos, name)
                    .expect("union polynomial dimension naming failed")
            })
        }

        /// Set the name of the selected dimension.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub(crate) fn checked_set_dim_name<'a>(
            self,
            dim: SetDim,
            pos: usize,
            name: impl IntoName<'a>,
        ) -> LimitResult<Self> {
            self.ctx().record_op();
            if dim != SetDim::Param || pos >= self.dim(SetDim::Param) {
                panic!("union polynomial parameter position out of bounds");
            }
            let space = self
                .parameter_space()
                .clone()
                .set_dim_name(space_dim(dim), pos, name);
            let mut result = Self {
                core: UnionSingleCore::empty(*self.core.meta(), space.clone()),
            };
            for entry in self.entries() {
                self.ctx().record_op();
                let mut domain = entry.domain_space().clone();
                domain.replace_param_ids(&space);
                result = result.$insert(entry.reset_domain_space(domain)?)?;
            }
            Ok(result)
        }

        /// Remove user data from the identifiers in the expression space.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        #[track_caller]
        pub fn reset_user(self) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            let params = self.parameter_space().clone().reset_user()?;
            let mut result = Self {
                core: UnionSingleCore::empty(*self.core.meta(), params.clone()),
            };
            for entry in self.entries() {
                self.ctx().check_tick()?;
                let part = entry.reset_user()?;
                let mut domain = part.domain_space().clone();
                domain.replace_param_ids(&params);
                result = result.$insert(part.reset_domain_space(domain)?)?;
            }
            Ok(result)
        }

        /// Collect the domains of the entries.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        #[track_caller]
        pub fn domain(&self) -> LimitResult<UnionSet> {
            self.ctx().check_tick()?;
            let mut domain = UnionSet::empty(self.parameter_space().clone());
            for entry in self.entries() {
                self.ctx().check_tick()?;
                domain = domain.add_set(entry.domain());
            }
            Ok(domain)
        }

        /// Restrict the expression to the given domain.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_domain(
            self,
            domain: impl std::borrow::Borrow<UnionSet>,
        ) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.ctx().check_tick()?;
            if domain.is_params() {
                return self.intersect_params(domain.as_set()?);
            }
            self.match_domains(domain, false, <$entry>::intersect_domain)
        }

        /// Remove the given domain from the expression.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn subtract_domain(
            self,
            domain: impl std::borrow::Borrow<UnionSet>,
        ) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.match_domains(domain, true, <$entry>::subtract_domain)
        }

        /// Simplify the expression using the given context.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn gist(self, domain: impl std::borrow::Borrow<UnionSet>) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.ctx().check_tick()?;
            if domain.is_params() {
                return self.gist_params(domain.as_set()?);
            }
            self.match_domains(domain, false, <$entry>::gist)
        }

        /// Keep entries on the selected domain space.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_domain_space(
            self,
            space: impl std::borrow::Borrow<Space>,
        ) -> LimitResult<Self> {
            let space = space.borrow().clone();
            self.ctx().assert_same(space.ctx());
            self.filter_space(space, true)
        }

        /// Remove entries on the selected domain space.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn subtract_domain_space(
            self,
            space: impl std::borrow::Borrow<Space>,
        ) -> LimitResult<Self> {
            let space = space.borrow().clone();
            self.ctx().assert_same(space.ctx());
            self.filter_space(space, false)
        }

        fn filter_space(self, space: Space, keep: bool) -> LimitResult<Self> {
            self.ctx().assert_same(space.ctx());
            self.ctx().check_tick()?;
            if !space.is_set() {
                panic!("expected set space");
            }
            check_named_alignment(self.parameter_space(), &space);
            let value = self.checked_align_params(&space)?;
            let (space, _) = space.align_params_to(value.parameter_space());
            value.map_entries(|entry| {
                Ok(((entry.domain_space() == &space) == keep).then_some(entry))
            })
        }

        /// Restrict the input tuple of the wrapped domain.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_domain_wrapped_domain(
            self,
            domain: impl std::borrow::Borrow<UnionSet>,
        ) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.match_wrapped(domain, false)
        }

        /// Restrict the output tuple of the wrapped domain.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_domain_wrapped_range(
            self,
            domain: impl std::borrow::Borrow<UnionSet>,
        ) -> LimitResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.match_wrapped(domain, true)
        }

        fn match_wrapped(self, domain: UnionSet, range: bool) -> LimitResult<Self> {
            self.ctx().assert_same(domain.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.parameter_space(), domain.parameter_space());
            let value = self.checked_align_params(domain.parameter_space())?;
            let domain = domain.align_params(value.parameter_space());
            value.map_entries(|entry| {
                if !entry.domain_space().is_wrapping() {
                    return Ok(None);
                }
                let wrapped = set_space(entry.domain_space().clone()).unwrap();
                let target = if range {
                    wrapped.range()
                } else {
                    wrapped.domain()
                };
                let restriction = domain.extract_set(target);
                if restriction.plain_is_empty() {
                    return Ok(None);
                }
                if range {
                    entry.intersect_domain_wrapped_range(restriction).map(Some)
                } else {
                    entry.intersect_domain_wrapped_domain(restriction).map(Some)
                }
            })
        }

        fn match_domains(
            self,
            domain: UnionSet,
            keep_missing: bool,
            f: impl Fn($entry, Set) -> LimitResult<$entry>,
        ) -> LimitResult<Self> {
            self.ctx().assert_same(domain.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.parameter_space(), domain.parameter_space());
            let value = self.checked_align_params(domain.parameter_space())?;
            let domain = domain.align_params(value.parameter_space());
            value.map_entries(|entry| {
                let restriction = domain.extract_set(set_space(entry.domain_space().clone()));
                if restriction.plain_is_empty() {
                    return Ok(keep_missing.then_some(entry));
                }
                f(entry, restriction).map(Some)
            })
        }

        /// Restrict the expression to the given parameter constraints.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn intersect_params(self, params: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
            let params = params.borrow().clone();
            self.ctx().assert_same(params.ctx());
            self.with_params(params, <$entry>::intersect_params)
        }

        /// Simplify the expression using the given parameter constraints.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn gist_params(self, params: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
            let params = params.borrow().clone();
            self.ctx().assert_same(params.ctx());
            self.with_params(params, <$entry>::gist_params)
        }

        fn with_params(
            self,
            mut params: Set,
            f: impl Fn($entry, Set) -> LimitResult<$entry>,
        ) -> LimitResult<Self> {
            self.ctx().assert_same(params.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.parameter_space(), params.space());
            let value = self.checked_align_params(params.space())?;
            params.align_params_to_mut(value.parameter_space());
            value.map_entries(|entry| f(entry, params.clone()).map(Some))
        }

        fn map_entries(
            self,
            mut f: impl FnMut($entry) -> LimitResult<Option<$entry>>,
        ) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            let mut result = ($empty)(&self);
            for entry in self.entries() {
                self.ctx().check_tick()?;
                if let Some(entry) = f(entry)? {
                    result = result.$insert(entry)?;
                }
            }
            Ok(result)
        }

        /// Evaluate at the point in the expression domain.
        ///
        /// # Errors
        ///
        /// Reports cancellation or quota exhaustion.
        #[track_caller]
        pub fn eval(&self, point: &Point) -> LimitResult<Val> {
            self.ctx().assert_same(point.ctx());
            self.ctx().check_tick()?;
            if point.is_void() {
                return Ok(self.ctx().val_nan());
            }
            if let Some(entry) = self.core.entry_at_space(point.space()) {
                return entry.eval(point);
            }
            Ok(self.ctx().val(0))
        }

        /// Drop parameters that do not occur in any expression or its domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        #[track_caller]
        pub fn drop_unused_params(mut self) -> LimitResult<Self> {
            self.ctx().check_tick()?;
            for i in (0..self.parameter_space().n_param()).rev() {
                self.ctx().check_tick()?;
                let mut involved = false;
                for entry in self.entries() {
                    self.ctx().check_tick()?;
                    if entry.checked_involves_dims(SetDim::Param, i..=i)? {
                        involved = true;
                        break;
                    }
                }
                if !involved {
                    self = self.drop_params(i..=i);
                }
            }
            Ok(self)
        }
    };
}

macro_rules! union_polynomial_visitors {
    ($entry:ty, $every:ident) => {
        /// Test a predicate on each member of the union.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation. Callback errors are propagated.
        pub fn $every(&self, mut f: impl FnMut($entry) -> LimitResult<bool>) -> LimitResult<bool> {
            self.ctx().check_tick()?;
            for entry in self.entries() {
                self.ctx().check_tick()?;
                if !f(entry)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    };
}

pub(super) use {
    coalesce_pieces, coalesce_union_pieces, piecewise_operations, polynomial_union_entry,
    union_polynomial_domain, union_polynomial_visitors,
};

impl_pw_value!(
    QPolynomial,
    is_nan,
    fn is_default_omitted(&self) -> bool {
        self.is_zero()
    },
    fn validate_piece(&self, _: &Space, domain_space: Option<&Space>, domain: &Set) {
        let expected = domain_space.expect("polynomial domain space");
        assert_eq!(expected, domain.space(), "piece domain mismatch");
        assert_eq!(
            expected,
            self.local_space().space(),
            "piece value domain mismatch"
        );
    }
);

/// A quasi-polynomial defined piecewise over a set partition.
#[derive(Clone)]
pub struct PwQPolynomial {
    core: PwCore<QPolynomial, ScalarPwMeta>,
}

impl PwQPolynomial {
    coalesce_pieces!(QPolynomial);
    pw_methods!();

    scalar_pw_methods!();

    #[must_use]
    pub fn empty(space: SetSpace) -> Self {
        let domain_space = space.into_space();
        Self::empty_with_domain(scalar_expression_space(domain_space.clone()), domain_space)
    }

    /// Create a zero piecewise quasi-polynomial on the full one-output space.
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
            core: PwCore::empty(space, ScalarPwMeta { domain_space }),
        }
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, QPolynomial)> + '_ {
        self.core.pieces()
    }

    pub(super) fn into_pieces(self) -> impl Iterator<Item = (Set, QPolynomial)> {
        self.core
            .into_pieces()
            .into_iter()
            .map(|piece| (piece.domain, piece.value))
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(self, domain: Set, value: QPolynomial) -> Self {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(value.ctx());
        Self {
            core: self.core.add_piece(domain, value),
        }
    }
}

impl fmt::Debug for PwQPolynomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwQPolynomial")
            .field("space", self.space())
            .field("piece_count", &self.len())
            .finish_non_exhaustive()
    }
}

#[derive(Clone)]
pub struct UnionPwQPolynomial {
    core: UnionSingleCore<PwQPolynomial>,
}

impl UnionPwQPolynomial {
    coalesce_union_pieces!(
        |value: &Self| Self::empty(value.parameter_space().clone()),
        try_insert_separate_space
    );

    union_methods!(PwQPolynomial);

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self {
            core: UnionSingleCore::empty((), parameter_space),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter alignment is impossible or the union already contains an
    /// entry on the same domain space.
    pub fn add_piece(self, value: impl std::borrow::Borrow<PwQPolynomial>) -> Self {
        let value = value.borrow().clone();
        self.ctx().assert_same(value.ctx());
        Self {
            core: self.core.insert_separate_space(value),
        }
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }
}

impl Extend<crate::PwQPolynomial> for UnionPwQPolynomial {
    fn extend<I: IntoIterator<Item = crate::PwQPolynomial>>(&mut self, iter: I) {
        *self = iter.into_iter().fold(self.clone(), Self::add_piece);
    }
}

impl fmt::Debug for UnionPwQPolynomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwQPolynomial")
            .field("parameter_space", self.parameter_space())
            .field("entry_count", &self.len())
            .finish()
    }
}

polynomial_union_entry!(PwQPolynomial, QPolynomial);

impl PwQPolynomial {
    pw_dim_methods!();
    piecewise_operations!(QPolynomial);

    #[must_use]
    pub fn zero(space: Space) -> Self {
        Self::empty_in_space(space)
    }

    #[must_use]
    /// Construct a piecewise expression with the given guard.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn from_piece(domain: Set, qp: QPolynomial) -> Self {
        domain.ctx().clone().structural(|| {
            domain.ctx().assert_same(qp.ctx());
            Self::checked_from_piece(domain, qp).expect("piecewise polynomial construction failed")
        })
    }

    /// Construct a piecewise expression with the given guard.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub(crate) fn checked_from_piece(domain: Set, qp: QPolynomial) -> LimitResult<Self> {
        domain.ctx().assert_same(qp.ctx());
        domain.ctx().check_tick()?;
        assert!(
            domain.space() == qp.domain_space(),
            "piece and polynomial domain spaces differ"
        );
        Ok(Self::empty(domain.set_space()).add_piece(domain, qp))
    }

    #[must_use]
    #[track_caller]
    pub fn from_qpolynomial(qp: QPolynomial) -> Self {
        let space = set_space(qp.domain_space().clone());
        Self::empty(space.clone()).add_piece(Set::universe(space), qp)
    }

    #[must_use]
    /// Convert each piece of a piecewise affine expression.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn from_pw_aff(value: PwAff) -> Self {
        value.ctx().record_op();
        let mut result =
            Self::empty_with_domain(value.space().clone(), value.domain_space().clone());
        for (domain, aff) in value.into_pieces() {
            result.ctx().record_op();
            result = result.add_piece(domain, QPolynomial::from_aff(aff));
        }
        result
    }

    #[must_use]
    pub fn isa_qpolynomial(&self) -> bool {
        self.is_empty()
            || (self.len() == 1
                && self
                    .pieces()
                    .next()
                    .is_some_and(|(domain, _)| domain.plain_is_universe()))
    }

    /// Extract a single quasi-polynomial defined on the full domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the expression is not a single polynomial on the full domain.
    pub fn as_qpolynomial(self) -> LimitResult<QPolynomial> {
        self.ctx().check_tick()?;
        assert!(
            self.isa_qpolynomial(),
            "piecewise polynomial is not a single polynomial"
        );
        Ok(self.pieces().next().map_or_else(
            || QPolynomial::zero_on_domain(set_space(self.domain_space().clone())),
            |(_, qp)| qp,
        ))
    }

    #[must_use]
    pub fn to_union_pw_qpolynomial(self) -> UnionPwQPolynomial {
        UnionPwQPolynomial::from_pw_qpolynomial(self)
    }

    /// Add the expressions on their common domain and keep unmatched pieces.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn add(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.binary(other, true, |domain, left, right| {
            left.add(right)?.gist(domain.clone())
        })
    }

    /// Subtract the expressions over the union of their domains.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn sub(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.add(other.neg()?)
    }

    /// Multiply the expressions on their common domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn mul(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.binary(other, false, |_, left, right| left.mul(right))
    }

    fn binary(
        self,
        other: Self,
        include_remainders: bool,
        combine: impl FnMut(&Set, QPolynomial, QPolynomial) -> LimitResult<QPolynomial>,
    ) -> LimitResult<Self> {
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.space(), other.space());
        let left = self.checked_align_params(other.space())?;
        let right = other.checked_align_params(left.space())?;
        Ok(Self {
            core: partition_binary(left.core, right.core, include_remainders, combine)?,
        })
    }

    /// Negate the expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn neg(self) -> LimitResult<Self> {
        self.map_values(QPolynomial::neg)
    }

    /// Raise the expression to the given power.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn pow(self, exponent: u32) -> LimitResult<Self> {
        self.map_values(|qp| qp.pow(exponent))
    }

    fn map_values(
        self,
        mut f: impl FnMut(QPolynomial) -> LimitResult<QPolynomial>,
    ) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        let result = PwCore::empty(self.space().clone(), self.core.meta().clone());
        Ok(Self {
            core: transform_pieces(self.core, result, |domain, qp| Ok((domain, f(qp)?)))?,
        })
    }

    /// Multiply by a rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the factor is not rational.
    pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        assert!(value.is_finite(), "expecting rational factor");
        self.map_values(|qp| qp.scale_val(&value))
    }

    /// Divide by a nonzero rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the divisor is zero or not rational.
    pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        assert!(
            value.is_finite() && !value.is_zero(),
            "expecting nonzero rational divisor"
        );
        self.scale_val(value.inv())
    }

    /// Evaluate at the point in the expression domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the point is incompatible with the domain or the value is a list fold.
    pub fn eval(&self, point: &Point) -> LimitResult<Val> {
        self.ctx().assert_same(point.ctx());
        self.ctx().check_tick()?;
        if parameters_match(self.domain_space(), point.space()) {
            return eval_aligned_pw_qpolynomial(self, point);
        }
        check_named_alignment(self.domain_space(), point.space());
        let aligned = self.clone().checked_align_params(point.space())?;
        assert!(
            point.space().n_param() == aligned.domain_space().n_param(),
            "no value specified for some parameters"
        );
        let point = point.clone().align_params(aligned.domain_space());
        eval_aligned_pw_qpolynomial(&aligned, &point)
    }

    /// Compute the maximum over the piece domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn max(self) -> LimitResult<Val> {
        self.opt(true)
    }

    /// Compute the minimum over the piece domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn min(self) -> LimitResult<Val> {
        self.opt(false)
    }

    fn opt(self, maximize: bool) -> LimitResult<Val> {
        self.ctx().check_tick()?;
        let mut optimum = None;
        for (domain, qp) in self.pieces() {
            self.ctx().check_tick()?;
            let value = qp.try_opt_on_domain(domain, maximize)?;
            optimum = Some(update_optimum(optimum, value, maximize));
        }
        Ok(optimum.unwrap_or_else(|| self.ctx().val(0)))
    }

    /// Reverse the relation wrapped by the domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the domain is not a wrapped relation.
    pub fn domain_reverse(self) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        let space = set_space(self.domain_space().clone());
        assert!(
            space.is_wrapping(),
            "polynomial domain is not a wrapped relation"
        );
        let new_domain = space.wrapped_reverse();
        let result = Self::empty_with_domain(
            self.space()
                .clone()
                .replace_expression_domain(new_domain.as_space()),
            new_domain.into_space(),
        );
        Ok(Self {
            core: transform_pieces(self.core, result.core, |domain, qp| {
                Ok((domain.wrapped_reverse(), qp.domain_reverse()?))
            })?,
        })
    }

    /// Split the domain into nonnegative and negative parts for the selected dimensions.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn split_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        let (first, count) = normalize_range(self.dim(dim), range);
        let result = PwCore::empty(self.space().clone(), self.core.meta().clone());
        Ok(Self {
            core: transform_pieces(self.core, result, |domain, qp| {
                Ok((domain.split_dims(dim, first..first + count)?, qp))
            })?,
        })
    }

    /// Split pieces where a floor division takes at most the given number of values.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn split_periods(self, max_periods: usize) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        let mut result = Self::empty_with_domain(self.space().clone(), self.domain_space().clone());
        let max_periods = Int::from_i128(max_periods as i128);
        for (domain, qp) in self.pieces() {
            self.ctx().check_tick()?;
            result = split_periods(result, domain, qp, &max_periods)?;
        }
        Ok(result)
    }

    /// Replace floor divisions with rational expressions in the requested approximation direction.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn to_polynomial(self, sign: i32) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        if sign == 0 {
            return self.map_values(|qp| qp.drop_floors(false));
        }
        let sign = sign.signum();
        let mut result = Self::empty_with_domain(self.space().clone(), self.domain_space().clone());
        for (domain, qp) in self.pieces() {
            self.ctx().check_tick()?;
            if qp.n_div() == 0 {
                result = result.add_piece(domain, qp);
                continue;
            }
            domain.foreach_orthant(|orthant, signs| {
                let positive_divs = qp.clone().make_divs_pos(signs)?;
                let upper = positive_divs
                    .terms_of_sign(signs, sign)?
                    .drop_floors(false)?;
                let lower = positive_divs
                    .terms_of_sign(signs, -sign)?
                    .drop_floors(true)?;
                result = result.clone().add_piece(orthant, upper.add(lower)?);
                Ok(())
            })?;
        }
        Ok(result)
    }
}

pub(super) fn update_optimum(previous: Option<Val>, value: Val, maximize: bool) -> Val {
    match previous {
        None => value,
        Some(previous) => {
            if maximize {
                previous.max(value)
            } else {
                previous.min(value)
            }
        }
    }
}

fn eval_aligned_pw_qpolynomial(pw: &PwQPolynomial, point: &Point) -> LimitResult<Val> {
    assert!(
        pw.domain_space() == point.space(),
        "point and piecewise polynomial spaces differ"
    );
    if point.is_void() {
        return Ok(pw.ctx().val_nan());
    }
    for (domain, qp) in pw.pieces() {
        pw.ctx().check_tick()?;
        if domain.contains_point(point)? {
            return qp.eval(point);
        }
    }
    Ok(pw.ctx().val(0))
}

fn split_periods(
    mut result: PwQPolynomial,
    domain: Set,
    qp: QPolynomial,
    max_periods: &Int,
) -> LimitResult<PwQPolynomial> {
    let ctx = qp.ctx();
    ctx.check_tick()?;
    let width = 1 + qp.domain_space().total_dim();
    for i in 0..qp.n_div() {
        ctx.check_tick()?;
        let row = qp.local_space().divisions().row(i);
        if row[width + 1..]
            .iter()
            .any(|coefficient| !coefficient.is_zero())
        {
            continue;
        }
        let objective = IntVec::from_ints(ctx, row[1..=width].to_vec());
        let LpResult::Optimal { value: min, .. } = domain.solve_lp_rounded(false, &objective, 1)?
        else {
            continue;
        };
        let LpResult::Optimal { value: max, .. } = domain.solve_lp_rounded(true, &objective, 1)?
        else {
            continue;
        };
        let mut min = min.into_integer().div_floor(&row[0]);
        let max = max.into_integer().div_floor(&row[0]);
        if &max - &min >= *max_periods {
            continue;
        }
        while min <= max {
            ctx.check_tick()?;
            let local = LocalSpace::from(domain.space().clone());
            let mut lower = row[1..=width].to_vec();
            lower[0].submul(&min, &row[0]);
            let mut upper = lower.clone();
            seq::neg(&mut upper);
            upper[0] += &(&row[0] - &Int::one());
            let slice = BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::inequality(local.clone(), IntVec::from_ints(ctx, lower)),
                    Constraint::inequality(local, IntVec::from_ints(ctx, upper)),
                ],
            );
            let slice = domain.clone().intersect(Set::from_basic_set(slice))?;
            if !slice.plain_is_empty() {
                result = split_periods(result, slice, qp.clone().fix_div(i, &min)?, max_periods)?;
            }
            min += &Int::one();
        }
        return Ok(result);
    }
    Ok(result.add_piece(domain, qp))
}

impl UnionPwQPolynomial {
    union_polynomial_domain!(PwQPolynomial, add_pw_qpolynomial, |value: &Self| {
        Self::empty(value.parameter_space().clone())
    });
    union_polynomial_visitors!(PwQPolynomial, every_pw_qpolynomial);

    #[must_use]
    pub fn zero(space: Space) -> Self {
        Self::empty(space.params())
    }

    #[must_use]
    /// Construct the expression from a piecewise quasi-polynomial.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn from_pw_qpolynomial(value: PwQPolynomial) -> Self {
        value.ctx().clone().structural(|| {
            Self::checked_from_pw_qpolynomial(value).expect("union polynomial construction failed")
        })
    }

    /// Construct the expression from a piecewise quasi-polynomial.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub(crate) fn checked_from_pw_qpolynomial(value: PwQPolynomial) -> LimitResult<Self> {
        Self::zero(value.space().clone()).add_pw_qpolynomial(value)
    }

    /// Add a piecewise quasi-polynomial to the union.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn add_pw_qpolynomial(
        self,
        value: impl std::borrow::Borrow<PwQPolynomial>,
    ) -> LimitResult<Self> {
        let value = value.borrow().clone();
        self.ctx().assert_same(value.ctx());
        self.ctx().check_tick()?;
        if value.is_empty() {
            return Ok(self);
        }
        let result = self.checked_align_params(value.space())?;
        let value = value.checked_align_params(result.parameter_space())?;
        let core = result.core.insert_with(value, |entry, other| {
            *entry = entry.clone().add(other)?;
            LimitResult::Ok(())
        })?;
        Ok(Self { core })
    }

    /// Extract the polynomial on the requested expression space.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid scalar expression space or if the context interrupts the computation.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the operand spaces or fold kinds are incompatible.
    pub fn extract_pw_qpolynomial(&self, space: Space) -> LimitResult<PwQPolynomial> {
        self.ctx().assert_same(space.ctx());
        self.ctx().check_tick()?;
        assert!(
            space.tuple_dim(multi_result_tuple(&space)) == Some(1),
            "scalar expression requires one result coordinate"
        );
        let domain = expression_domain_space(&space);
        Ok(self
            .core
            .entry_at_space(&domain)
            .filter(|entry| entry.space().has_equal_tuples(&space))
            .unwrap_or_else(|| PwQPolynomial::empty_in_space(space)))
    }

    /// Add the expressions on their common domain and keep unmatched pieces.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn add(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.parameter_space(), other.parameter_space());
        let mut result = self.checked_align_params(other.parameter_space())?;
        for entry in other.core.into_entries() {
            result = result.add_pw_qpolynomial(entry)?;
        }
        Ok(result)
    }

    /// Subtract the expressions over the union of their domains.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn sub(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.add(other.neg()?)
    }

    /// Multiply the expressions on their common domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn mul(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.parameter_space(), other.parameter_space());
        let value = self.checked_align_params(other.parameter_space())?;
        let other = other.checked_align_params(value.parameter_space())?;
        value.map_entries(|entry| {
            other
                .core
                .entry_at_space(entry.domain_space())
                .map(|other| entry.mul(other))
                .transpose()
        })
    }

    /// Negate the expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn neg(self) -> LimitResult<Self> {
        self.map_entries(|entry| entry.neg().map(Some))
    }

    /// Multiply by a rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the factor is not rational.
    pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        assert!(value.is_finite(), "expecting rational factor");
        self.map_entries(|entry| entry.scale_val(&value).map(Some))
    }

    /// Divide by a nonzero rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the divisor is zero or not rational.
    pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        assert!(
            value.is_finite() && !value.is_zero(),
            "expecting nonzero rational divisor"
        );
        self.scale_val(value.inv())
    }

    /// Reverse the relation wrapped by the domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn domain_reverse(self) -> LimitResult<Self> {
        self.map_entries(|entry| {
            if entry.domain_space().is_wrapping() {
                entry.domain_reverse().map(Some)
            } else {
                Ok(None)
            }
        })
    }

    /// Replace floor divisions with rational expressions in the requested approximation direction.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn to_polynomial(self, sign: i32) -> LimitResult<Self> {
        self.map_entries(|entry| entry.to_polynomial(sign).map(Some))
    }
}

impl PwQPolynomial {
    fn try_morph_domain(self, morph: &crate::math::morph::Morph) -> LimitResult<Self> {
        self.ctx().assert_same(morph.dom.space().ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let mut result = Self::empty(set_space(morph.ran.space().clone()));
        for (domain, qp) in self.pieces() {
            ctx.check_tick()?;
            let domain =
                Set::from_core(morph.apply_set(domain.into_core(), &mut || ctx.check_tick())?);
            result = result.add_piece(domain, qp.try_morph_domain(morph)?);
        }
        Ok(result)
    }
}

impl BasicSet {
    /// Factor the domain and multiply the results of applying the callback to each factor.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation. Callback errors are propagated.
    #[track_caller]
    pub fn multiplicative_call(
        self,
        mut f: impl FnMut(Self) -> LimitResult<PwQPolynomial>,
    ) -> LimitResult<PwQPolynomial> {
        multiplicative(self, &mut f)
    }
}

fn multiplicative(
    domain: BasicSet,
    f: &mut impl FnMut(BasicSet) -> LimitResult<PwQPolynomial>,
) -> LimitResult<PwQPolynomial> {
    let ctx = domain.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    if domain.plain_is_empty() {
        return Ok(PwQPolynomial::empty(set_space(
            domain.space().clone().params(),
        )));
    }
    let constant = if dim_size(domain.space(), SetDim::Set) == 0 {
        Some(ctx.val(1))
    } else if !domain.is_bounded()? {
        Some(ctx.val_infty())
    } else {
        None
    };
    if let Some(value) = constant {
        let domain = domain.params()?;
        let value = QPolynomial::val_on_domain(domain.set_space(), value);
        return PwQPolynomial::checked_from_piece(Set::from_basic_set(domain), value);
    }
    if domain.n_equality() == 0 {
        return multiplicative_compressed(domain, f);
    }
    let core = domain.into_core();
    let morph = crate::math::morph::Morph::full_compression(core.clone(), ctx.gbr(), tick)?;
    let domain = BasicSet::from_core(morph.apply_basic_set(core, tick)?);
    let value = multiplicative_compressed(domain, f)?;
    let morph = morph.dom_params(tick)?.ran_params(tick)?.inverse();
    value.try_morph_domain(&morph)
}

fn multiplicative_compressed(
    domain: BasicSet,
    f: &mut impl FnMut(BasicSet) -> LimitResult<PwQPolynomial>,
) -> LimitResult<PwQPolynomial> {
    let ctx = domain.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    let core = domain.clone().into_core();
    let Some(factorizer) = crate::math::morph::factorize_basic_set(&core, tick)? else {
        return multiplicative_base(domain, f);
    };
    let mut result = PwQPolynomial::from_qpolynomial(QPolynomial::one_on_domain(set_space(
        domain.space().clone().params(),
    )));
    factorizer.every_factor_basic_set(
        |factor, _| {
            ctx.check_tick()?;
            let factor = multiplicative_base(BasicSet::from_core(factor), f)?;
            result = result.clone().mul(factor)?;
            LimitResult::Ok(true)
        },
        tick,
    )?;
    Ok(result)
}

fn multiplicative_base(
    domain: BasicSet,
    f: &mut impl FnMut(BasicSet) -> LimitResult<PwQPolynomial>,
) -> LimitResult<PwQPolynomial> {
    let ctx = domain.ctx().clone();
    let count = domain.n_equality() + domain.n_inequality();
    let domain = domain.remove_redundancies()?.detect_equalities()?;
    if domain.n_equality() != 0 || domain.n_equality() + domain.n_inequality() < count {
        return multiplicative(domain, f);
    }
    let result = f(domain)?;
    ctx.assert_same(result.ctx());
    Ok(result)
}

pub(super) fn set_involves_dims(
    domain: &Set,
    dim: SetDim,
    first: usize,
    count: usize,
) -> LimitResult<bool> {
    let start = 1 + dim_offset(domain.space(), dim) + first;
    for basic in domain.basic_sets() {
        domain.ctx().check_tick()?;
        let data = basic.relation_data();
        for rows in [&data.eq, &data.ineq] {
            for i in 0..rows.rows() {
                domain.ctx().check_tick()?;
                if rows.row(i)[start..start + count]
                    .iter()
                    .any(|value| !value.is_zero())
                {
                    return Ok(true);
                }
            }
        }
        for i in 0..data.div.rows() {
            domain.ctx().check_tick()?;
            if data.div.row(i)[start + 1..start + 1 + count]
                .iter()
                .any(|value| !value.is_zero())
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
