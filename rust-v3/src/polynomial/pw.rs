use super::{dim_offset, dim_size, invalid, normalize_range, set_space, space_dim};
use crate::aff::{
    expression_domain_space, multi_result_tuple, parameters_match, scalar_expression_space,
};
use crate::int::Int;
use crate::math::{seq, subtract::operation};
use crate::relation::check_named_alignment;
use crate::storage::IntVec;
use crate::template::pw::{
    PwCore, PwMeta, PwValue, ScalarPwMeta, impl_pw_value, pw_dim_methods, pw_methods,
    scalar_pw_methods,
};
use crate::template::union::{UnionSingleCore, impl_union_entry, union_methods};
use crate::{
    BasicSet, Constraint, Id, IntoName, IntoVal, IslResult, LocalSpace, LpResult, Point, PwAff,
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
        operation!(coalesce, try_coalesce, Self);

        /// Merge equal pieces and coalesce their domains.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        pub fn try_coalesce(self) -> IslResult<Self> {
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
                    groups[k].0 = groups[k].0.clone().try_union(piece.domain)?;
                } else {
                    groups.push((piece.domain, piece.value));
                }
            }
            for (domain, value) in groups {
                core = core.add_piece(domain.try_coalesce()?, value);
            }
            Ok(Self { core })
        }
    };
}

macro_rules! coalesce_union_pieces {
    ($empty:expr, $insert:ident) => {
        operation!(coalesce, try_coalesce, Self);

        /// Coalesce the pieces of every polynomial in the union.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        pub fn try_coalesce(self) -> IslResult<Self> {
            self.ctx().check_tick()?;
            let mut result = ($empty)(&self);
            for entry in self.entries() {
                self.ctx().check_tick()?;
                result.core = result.core.$insert(entry.try_coalesce()?)?;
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
    mut combine: impl FnMut(&Set, V, V) -> IslResult<V>,
) -> IslResult<PwCore<V, M>> {
    left.ctx().assert_same(right.ctx());
    let ctx = left.ctx().clone();
    ctx.check_tick()?;
    if left.space() != right.space() || !left.meta().same_kind(right.meta()) {
        return Err(invalid(
            "incompatible piecewise polynomial spaces or fold kinds",
        ));
    }
    let mut result = PwCore::empty(left.space().clone(), left.meta().clone());
    let left = left.into_pieces();
    let mut right = right.into_pieces();
    for piece in left {
        ctx.check_tick()?;
        let original = piece.domain;
        let mut remaining = original.clone();
        for other in &mut right {
            ctx.check_tick()?;
            let common = original.clone().try_intersect(other.domain.clone())?;
            if common.plain_is_empty() {
                continue;
            }
            let value = combine(&common, piece.value.clone(), other.value.clone())?;
            result = result.add_piece(common, value);
            if include_remainders {
                remaining = remaining.try_subtract(other.domain.clone())?;
                other.domain = other.domain.clone().try_subtract(original.clone())?;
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
    mut transform: impl FnMut(Set, V) -> IslResult<(Set, V)>,
) -> IslResult<PwCore<V, M>> {
    core.ctx().assert_same(result.ctx());
    for piece in core.into_pieces() {
        result.ctx().check_tick()?;
        let (domain, value) = transform(piece.domain, piece.value)?;
        result = result.add_piece(domain, value);
    }
    Ok(result)
}

pub(super) fn restrict_wrapped(domain: Set, restriction: Set, range: bool) -> IslResult<Set> {
    domain.ctx().assert_same(restriction.ctx());
    let map = domain.try_unwrap()?;
    if range {
        map.try_intersect_range(restriction)?.try_wrap()
    } else {
        map.try_intersect_domain(restriction)?.try_wrap()
    }
}

macro_rules! piecewise_operations {
    ($value:ty) => {
        #[must_use]
        pub fn is_zero(&self) -> bool { self.is_empty() }

        #[must_use]
        pub fn involves_nan(&self) -> bool { self.core.involves_nan() }

        #[must_use]
        pub fn dim(&self, dim: SetDim) -> usize { dim_size(self.domain_space(), dim) }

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
        pub fn involves_param_id(&self, id: &Id) -> bool {
            self.ctx().assert_same(id.ctx());
            self.try_involves_param_id(id).expect("piecewise parameter test failed")
        }

        /// Test whether the parameter with the given identifier is used.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        pub fn try_involves_param_id(&self, id: &Id) -> IslResult<bool> {
            self.ctx().assert_same(id.ctx());
            self.ctx().check_tick()?;
            for pos in 0..self.dim(SetDim::Param) {
                self.ctx().check_tick()?;
                if self.domain_space().dim_id(SpaceDim::Param, pos) == Some(id)
                    && self.try_involves_dims(SetDim::Param, pos..=pos)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }

        #[must_use]
        pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
            self.try_involves_dims(dim, range).expect("piecewise dimension test failed")
        }

        /// Test whether the expression depends on any of the selected dimensions.
        ///
        /// # Errors
        ///
        /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
        pub fn try_involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> IslResult<bool> {
            self.ctx().check_tick()?;
            let (first, count) = normalize_range(self.dim(dim), range)?;
            for (domain, value) in self.pieces() {
                self.ctx().check_tick()?;
                if set_involves_dims(&domain, dim, first, count)? || value.try_involves_dims(dim, first..first + count)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }

        pub fn every_piece(&self, mut f: impl FnMut(Set, $value) -> bool) -> bool {
            self.try_every_piece(|domain, value| Ok(f(domain, value))).expect("piecewise polynomial traversal failed")
        }

        /// Test a predicate on all the pieces.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation. Callback errors are propagated.
        pub fn try_every_piece(&self, mut f: impl FnMut(Set, $value) -> IslResult<bool>) -> IslResult<bool> {
            self.ctx().check_tick()?;
            for (domain, value) in self.pieces() {
                self.ctx().check_tick()?;
                if !f(domain, value)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }

        pub fn foreach_lifted_piece(&self, mut f: impl FnMut(Set, $value)) {
            self.try_foreach_lifted_piece(|domain, value| { f(domain, value); Ok(()) })
                .expect("piecewise polynomial lifting failed");
        }

        /// Visit pieces with the local variables in their guards lifted into the domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation. Callback errors are propagated.
        pub fn try_foreach_lifted_piece(&self, mut f: impl FnMut(Set, $value) -> IslResult<()>) -> IslResult<()> {
            self.ctx().check_tick()?;self.pieces().try_for_each(|(domain, value)| { self.ctx().check_tick()?;
                if domain.basic_sets().all(|basic| basic.local_space().n_div() == 0) {
                    return f(domain, value);
                }
                for basic in domain.try_compute_divs()?.basic_sets() {
                    self.ctx().check_tick()?;
                    if basic.local_space().n_div() == 0 {
                        f(Set::from_basic_set(basic), value.clone())?;
                        continue;
                    }
                    let basic = basic.try_lift()?;
                    let space = basic.space().clone();
                    f(Set::from_basic_set(basic), value.lift_with_domain(&space)?)?;
                }
                Ok(())
            })
        }

        operation!(add_disjoint, try_add_disjoint, Self, other: impl std::borrow::Borrow<Self>);

        /// Combine expressions whose piece domains are disjoint.
        ///
        /// # Errors
        ///
        /// Returns an error if the domains overlap or the operand spaces are incompatible or the context interrupts the computation.
        pub fn try_add_disjoint(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.space(), other.space())?;
            let mut left = self.try_align_params(other.space())?;
            let right = other.try_align_params(left.space())?;
            if left.domain_space() != right.domain_space() || !PwMeta::<$value>::same_kind(left.core.meta(), right.core.meta()) {
                return Err(invalid("incompatible piecewise polynomial spaces or fold kinds"));
            }
            left.core.try_union_add_same_space_mut(right.core)?;
            Ok(left)
        }

        operation!(intersect_domain, try_intersect_domain, Self, domain: impl std::borrow::Borrow<Set>);
        operation!(subtract_domain, try_subtract_domain, Self, domain: impl std::borrow::Borrow<Set>);
        operation!(intersect_params, try_intersect_params, Self, domain: impl std::borrow::Borrow<Set>);
        operation!(intersect_domain_wrapped_domain, try_intersect_domain_wrapped_domain, Self, domain: impl std::borrow::Borrow<Set>);
        operation!(intersect_domain_wrapped_range, try_intersect_domain_wrapped_range, Self, domain: impl std::borrow::Borrow<Set>);
        operation!(gist, try_gist, Self, context: impl std::borrow::Borrow<Set>);
        operation!(gist_params, try_gist_params, Self, context: impl std::borrow::Borrow<Set>);
        operation!(reset_domain_space, try_reset_domain_space, Self, space: impl std::borrow::Borrow<Space>);
        operation!(project_domain_on_params, try_project_domain_on_params, Self);

        /// Restrict the expression to the given domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_intersect_domain(self, domain: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            let (value, domain) = self.align_set(domain)?;
            if value.domain_space() != domain.space() {
                return Err(invalid("piecewise polynomial and restriction spaces differ"));
            }
            value.restrict(|set| set.try_intersect(domain.clone()))
        }

        /// Remove the given domain from the expression.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_subtract_domain(self, domain: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            let (value, domain) = self.align_set(domain)?;
            if value.domain_space() != domain.space() {
                return Err(invalid("piecewise polynomial and restriction spaces differ"));
            }
            value.restrict(|set| set.try_subtract(domain.clone()))
        }

        /// Restrict the expression to the given parameter constraints.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_intersect_params(self, params: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let params = params.borrow().clone();
            self.ctx().assert_same(params.ctx());
            let (value, params) = self.align_set(params)?;
            value.restrict(|domain| domain.try_intersect_params(params.clone()))
        }

        /// Restrict the input tuple of the wrapped domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_intersect_domain_wrapped_domain(self, domain: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            let (value, domain) = self.align_set(domain)?;
            value.restrict(|set| restrict_wrapped(set, domain.clone(), false))
        }

        /// Restrict the output tuple of the wrapped domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_intersect_domain_wrapped_range(self, domain: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            let (value, domain) = self.align_set(domain)?;
            value.restrict(|set| restrict_wrapped(set, domain.clone(), true))
        }

        #[must_use]
        pub fn fix_val(self, dim: SetDim, pos: usize, value: impl IntoVal) -> Self {
            let value = value.into_val(self.ctx());
            self.try_fix_val(dim, pos, value).expect("piecewise polynomial fix failed")
        }

        /// Fix a domain dimension to an integer value and simplify the expressions.
        ///
        /// # Errors
        ///
        /// Returns an error if the position or fixing value is invalid or the context interrupts the computation.
        pub fn try_fix_val(self, dim: SetDim, pos: usize, value: impl IntoVal) -> IslResult<Self> {
            let value = value.into_val(self.ctx());
            self.ctx().check_tick()?;
            if pos >= self.dim(dim) || !value.is_integer() {
                return Err(invalid("invalid piecewise polynomial fix dimension or value"));
            }
            self.restrict(|domain| domain.try_fix_val(dim, pos, &value))
        }

        /// Align the parameters to the model by identifier.
        ///
        /// # Errors
        ///
        /// Returns an error if parameter alignment requires unnamed parameters to be matched or the context interrupts the computation.
        pub fn try_align_params(self, model: &Space) -> IslResult<Self> {
            self.ctx().assert_same(model.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.space(), model)?;
            if parameters_match(self.space(), model) {
                return Ok(self);
            }
            let (space, _) = self.space().align_params_to(model);
            let (domain_space, _) = self.domain_space().align_params_to(model);
            let mut meta = self.core.meta().clone();
            *PwMeta::<$value>::domain_space_mut(&mut meta).expect("polynomial domain") = domain_space;
            let result = PwCore::empty(space, meta);
            Ok(Self { core: transform_pieces(self.core, result, |mut domain, value| {
                domain.align_params_to_mut(model);
                Ok((domain, value.try_align_params(model)?))
            })? })
        }

        fn align_set(self, mut set: Set) -> IslResult<(Self, Set)> {
            self.ctx().assert_same(set.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.space(), set.space())?;
            let value = self.try_align_params(set.space())?;
            set.align_params_to_mut(value.space());
            Ok((value, set))
        }

        fn restrict(self, mut f: impl FnMut(Set) -> IslResult<Set>) -> IslResult<Self> {
            self.ctx().check_tick()?;
            let mut result = PwCore::empty(self.space().clone(), self.core.meta().clone());
            for piece in self.core.into_pieces() {
                result.ctx().check_tick()?;
                let domain = f(piece.domain)?;
                if !domain.plain_is_empty() {
                    let value = piece.value.try_substitute_equalities(domain.clone().try_affine_hull()?)?;
                    result = result.add_piece(domain, value);
                }
            }
            Ok(Self { core: result })
        }

        /// Simplify the expression using the given context.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_gist(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let context = context.borrow().clone();
            self.ctx().assert_same(context.ctx());
            self.gist_internal(context, false)
        }

        /// Simplify the expression using the given parameter constraints.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_gist_params(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let context = context.borrow().clone();
            self.ctx().assert_same(context.ctx());
            self.gist_internal(context, true)
        }

        fn gist_internal(self, context: Set, params: bool) -> IslResult<Self> {
            let (value, mut context) = self.align_set(context)?;
            if !params && value.domain_space() != context.space() {
                return Err(invalid("piecewise polynomial and gist spaces differ"));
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
                    groups[i].0 = groups[i].0.clone().try_union(piece.domain)?;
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
                context = context.try_compute_divs()?;
            }
            for (domain, item) in groups {
                ctx.check_tick()?;
                if domain.space() == context.space()
                    && (domain.plain_is_equal(&context) || domain.try_is_equal(&context)?)
                {
                    let item = item.try_gist(context.clone())?;
                    let universe = Set::universe(domain.set_space());
                    return Ok(Self { core: PwCore::empty(result.space().clone(), result.meta().clone()).add_piece(universe, item) });
                }
                let intersection = if params {
                    domain.clone().try_intersect_params(context.clone())?
                } else {
                    domain.clone().try_intersect(context.clone())?
                };
                if intersection.plain_is_empty() {
                    continue;
                }
                let item = item.try_gist(intersection)?;
                let domain = if params { domain.try_gist_params(context.clone())? } else { domain.try_gist(context.clone())? };
                result = result.add_piece(domain, item);
            }
            Ok(Self { core: result })
        }

        operation!(reset_user, try_reset_user, Self);

        /// Remove user data from the identifiers in the expression space.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        pub fn try_reset_user(self) -> IslResult<Self> {
            self.ctx().check_tick()?;
            let full = self.space().clone().try_reset_user()?;
            let space = expression_domain_space(&full);
            let mut value = self.try_reset_domain_space(space)?;
            let core = PwCore::empty(full, value.core.meta().clone());
            value.core = transform_pieces(value.core, core, |domain, value| Ok((domain, value)))?;
            Ok(value)
        }

        /// Replace the domain metadata while preserving its dimension layout.
        ///
        /// # Errors
        ///
        /// Returns an error if the spaces are incompatible or the context interrupts the computation.
        pub fn try_reset_domain_space(self, space:impl std::borrow::Borrow<Space>) -> IslResult<Self> {
            let space = space.borrow().clone();
            self.ctx().assert_same(space.ctx());
            self.ctx().check_tick()?;
            if !space.is_set() || space.n_param() != self.dim(SetDim::Param)
                || dim_size(&space, SetDim::Set) != self.dim(SetDim::Set)
            {
                return Err(invalid("incompatible replacement polynomial domain"));
            }
            let full = with_expression_domain(self.space().clone(), &space);
            let mut meta = self.core.meta().clone();
            *PwMeta::<$value>::domain_space_mut(&mut meta).expect("polynomial domain") = space.clone();
            let result = PwCore::empty(full, meta);
            Ok(Self { core: transform_pieces(self.core, result, |mut domain, value| {
                domain.reset_equal_dim_space(space.clone());
                Ok((domain, value.reset_domain_space(space.clone())))
            })? })
        }

        #[must_use]
        /// Set the name of the selected dimension.
        ///
        /// # Panics
        ///
        /// Panics for an invalid position or an interrupted computation.
        pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self {
            self.try_set_dim_name(dim, pos, name).expect("polynomial dimension naming failed")
        }

        /// Set the name of the selected dimension.
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid position or an interrupted computation.
        pub fn try_set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> IslResult<Self> {
            self.ctx().check_tick()?;
            if pos >= self.dim(dim) {
                return Err(invalid("polynomial dimension position out of bounds"));
            }
            let space = self.domain_space().clone().set_dim_name(space_dim(dim), pos, name);
            self.try_reset_domain_space(space)
        }

        /// Project the expression domain onto its parameter space.
        ///
        /// # Errors
        ///
        /// Returns an error if the expression still depends on set dimensions or the context interrupts the computation.
        pub fn try_project_domain_on_params(self) -> IslResult<Self> {
            self.ctx().check_tick()?;
            let space = self.domain_space().clone().params();
            let mut meta = self.core.meta().clone();
            *PwMeta::<$value>::domain_space_mut(&mut meta).expect("polynomial domain") = space.clone();
            let result = PwCore::empty(with_expression_domain(self.space().clone(), &space), meta);
            Ok(Self { core: transform_pieces(self.core, result, |domain, value| {
                Ok((domain.try_params()?, value.try_project_domain_on_params()?))
            })? })
        }

        #[must_use]
        pub fn insert_dims(self, dim: SetDim, pos: usize, count: usize) -> Self {
            self.try_insert_dims(dim, pos, count).expect("piecewise dimension insertion failed")
        }

        /// Insert dimensions at the given position.
        ///
        /// # Errors
        ///
        /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
        pub fn try_insert_dims(self, dim: SetDim, pos: usize, count: usize) -> IslResult<Self> {
            self.ctx().check_tick()?;
            if pos > self.dim(dim) {
                return Err(invalid("piecewise dimension position out of bounds"));
            }
            self.change_dimensions(
                |space| space.insert_dims(space_dim(dim), pos, count),
                |domain| if dim == SetDim::Param { domain.insert_params(pos, count) } else { domain.insert_set_dims(pos, count) },
                |value| value.try_insert_dims(dim, pos, count),
            )
        }

        #[must_use]
        pub fn add_dims(self, dim: SetDim, count: usize) -> Self {
            self.try_add_dims(dim, count).expect("piecewise dimension insertion failed")
        }

        /// Append dimensions to the selected tuple or parameter list.
        ///
        /// # Errors
        ///
        /// Returns an error if the dimension insertion is invalid or the context interrupts the computation.
        pub fn try_add_dims(self, dim: SetDim, count: usize) -> IslResult<Self> {
            let pos = self.dim(dim);
            self.try_insert_dims(dim, pos, count)
        }

        #[must_use]
        pub fn drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self {
            self.try_drop_dims(dim, range).expect("piecewise dimension drop failed")
        }

        /// Drop the selected dimensions and their terms.
        ///
        /// # Errors
        ///
        /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
        pub fn try_drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> IslResult<Self> {
            self.ctx().check_tick()?;
            let (pos, count) = normalize_range(self.dim(dim), range)?;
            self.change_dimensions(
                |space| space.drop_dims(space_dim(dim), pos, count),
                |domain| if dim == SetDim::Param { domain.remove_params(pos..pos + count) } else { domain.remove_set_dims(pos..pos + count) },
                |value| value.try_drop_dims(dim, pos..pos + count),
            )
        }

        #[must_use]
        pub fn move_dims(self, dst: SetDim, dst_pos: usize, src: SetDim, range: impl RangeBounds<usize>) -> Self {
            self.try_move_dims(dst, dst_pos, src, range).expect("piecewise dimension move failed")
        }

        /// Move the selected dimensions between parameters and the set tuple.
        ///
        /// # Errors
        ///
        /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
        pub fn try_move_dims(self, dst: SetDim, dst_pos: usize, src: SetDim, range: impl RangeBounds<usize>) -> IslResult<Self> {
            self.ctx().check_tick()?;
            let (pos, count) = normalize_range(self.dim(src), range)?;
            if dst_pos > self.dim(dst) || (dst == src && count != 0 && dst_pos != pos) {
                return Err(invalid("invalid piecewise dimension move"));
            }
            self.change_dimensions(
                |space| space.move_dims(space_dim(dst), dst_pos, space_dim(src), pos, count),
                |domain| domain.move_dims((dst, dst_pos), (src, pos), count),
                |value| value.try_move_dims(dst, dst_pos, src, pos..pos + count),
            )
        }

        fn change_dimensions(
            self, space: impl FnOnce(Space) -> Space, domain: impl Fn(Set) -> Set,
            value: impl Fn($value) -> IslResult<$value>,
        ) -> IslResult<Self> {
            let space = space(self.domain_space().clone());
            let full = with_expression_domain(self.space().clone(), &space);
            let mut meta = self.core.meta().clone();
            *PwMeta::<$value>::domain_space_mut(&mut meta).expect("polynomial domain") = space.clone();
            let result = PwCore::empty(full, meta);
            Ok(Self { core: transform_pieces(self.core, result, |set, item| {
                let mut set = domain(set);
                set.reset_equal_dim_space(space.clone());
                Ok((set, value(item)?))
            })? })
        }

        operation!(drop_unused_params, try_drop_unused_params, Self);

        /// Drop parameters that do not occur in any expression or its domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        pub fn try_drop_unused_params(mut self) -> IslResult<Self> {
            self.ctx().check_tick()?;
            for i in (0..self.dim(SetDim::Param)).rev() {
                self.ctx().check_tick()?;
                if !self.try_involves_dims(SetDim::Param, i..=i)? {
                    self = self.try_drop_dims(SetDim::Param, i..=i)?;
                }
            }
            Ok(self)
        }

        operation!(from_range, try_from_range, Self);

        /// Reinterpret a parameter domain as a zero-dimensional set domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain is not a parameter space or the context interrupts the computation.
        pub fn try_from_range(self) -> IslResult<Self> {
            self.ctx().check_tick()?;
            if !self.domain_space().is_params() {
                return Err(invalid("piecewise polynomial is not a parameter expression"));
            }
            let space = SetSpace::set_from_params(self.domain_space().clone()).into_space();
            self.try_reset_domain_space(space)
        }
    };
}

macro_rules! union_polynomial_domain {
    ($entry:ty, $insert:ident, $empty:expr) => {
        /// Align the parameters to the model by identifier.
        ///
        /// # Errors
        ///
        /// Returns an error if parameter alignment requires unnamed parameters to be matched or the context interrupts the computation.
        pub fn try_align_params(self, model: &Space) -> IslResult<Self> {
            self.ctx().assert_same(model.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.parameter_space(), model)?;
            if parameters_match(self.parameter_space(), model) {
                return Ok(self);
            }
            let (space, _) = self.parameter_space().align_params_to(model);
            let mut result = Self { core: UnionSingleCore::empty(*self.core.meta(), space) };
            for entry in self.entries() {
                self.ctx().check_tick()?;
                result.core = result.core.try_insert_separate_space(entry.try_align_params(model)?)?;
            }
            Ok(result)
        }

        #[must_use]
        pub fn dim(&self, dim: SetDim) -> usize {
            dim_size(self.parameter_space(), dim)
        }

        #[must_use]
        pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize> {
            self.parameter_space().find_dim_by_name(space_dim(dim), name)
        }

        #[must_use]
        pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self {
            self.try_set_dim_name(dim, pos, name).expect("union polynomial dimension naming failed")
        }

        /// Set the name of the selected dimension.
        ///
        /// # Errors
        ///
        /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
        pub fn try_set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> IslResult<Self> {
            self.ctx().check_tick()?;
            if dim != SetDim::Param || pos >= self.dim(SetDim::Param) {
                return Err(invalid("union polynomial parameter position out of bounds"));
            }
            let space = self.parameter_space().clone().set_dim_name(space_dim(dim), pos, name);
            let mut result = Self { core: UnionSingleCore::empty(*self.core.meta(), space.clone()) };
            for entry in self.entries() {
                self.ctx().check_tick()?;
                let mut domain = entry.domain_space().clone();
                domain.replace_param_ids(&space);
                result = result.$insert(entry.try_reset_domain_space(domain)?)?;
            }
            Ok(result)
        }

        operation!(reset_user, try_reset_user, Self);

        /// Remove user data from the identifiers in the expression space.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        pub fn try_reset_user(self) -> IslResult<Self> {
            self.ctx().check_tick()?;
            let params = self.parameter_space().clone().try_reset_user()?;
            let mut result = Self { core: UnionSingleCore::empty(*self.core.meta(), params.clone()) };
            for entry in self.entries() {
                self.ctx().check_tick()?;
                let part = entry.try_reset_user()?;
                let mut domain = part.domain_space().clone();
                domain.replace_param_ids(&params);
                result = result.$insert(part.try_reset_domain_space(domain)?)?;
            }
            Ok(result)
        }

        #[must_use]
        pub fn domain(&self) -> UnionSet {
            self.try_domain().expect("union polynomial domain failed")
        }

        /// Collect the domains of the entries.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        pub fn try_domain(&self) -> IslResult<UnionSet> {
            self.ctx().check_tick()?;
            let mut domain = UnionSet::empty(self.parameter_space().clone());
            for entry in self.entries() {
                self.ctx().check_tick()?;
                domain = domain.add_set(entry.domain());
            }
            Ok(domain)
        }

        operation!(intersect_domain, try_intersect_domain, Self, domain: impl std::borrow::Borrow<UnionSet>);
        operation!(subtract_domain, try_subtract_domain, Self, domain: impl std::borrow::Borrow<UnionSet>);
        operation!(gist, try_gist, Self, domain: impl std::borrow::Borrow<UnionSet>);
        operation!(intersect_domain_space, try_intersect_domain_space, Self, space: impl std::borrow::Borrow<Space>);
        operation!(subtract_domain_space, try_subtract_domain_space, Self, space: impl std::borrow::Borrow<Space>);
        operation!(intersect_domain_wrapped_domain, try_intersect_domain_wrapped_domain, Self, domain: impl std::borrow::Borrow<UnionSet>);
        operation!(intersect_domain_wrapped_range, try_intersect_domain_wrapped_range, Self, domain: impl std::borrow::Borrow<UnionSet>);
        operation!(intersect_params, try_intersect_params, Self, params: impl std::borrow::Borrow<Set>);
        operation!(gist_params, try_gist_params, Self, params: impl std::borrow::Borrow<Set>);
        operation!(drop_unused_params, try_drop_unused_params, Self);

        /// Restrict the expression to the given domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_intersect_domain(self, domain: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.ctx().check_tick()?;
            if domain.is_params() {
                return self.try_intersect_params(domain.try_as_set()?);
            }
            self.match_domains(domain, false, <$entry>::try_intersect_domain)
        }

        /// Remove the given domain from the expression.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_subtract_domain(self, domain: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.match_domains(domain, true, <$entry>::try_subtract_domain)
        }

        /// Simplify the expression using the given context.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_gist(self, domain: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.ctx().check_tick()?;
            if domain.is_params() {
                return self.try_gist_params(domain.try_as_set()?);
            }
            self.match_domains(domain, false, <$entry>::try_gist)
        }

        /// Keep entries on the selected domain space.
        ///
        /// # Errors
        ///
        /// Returns an error if the space cannot be used as a domain or the context interrupts the computation.
        pub fn try_intersect_domain_space(self, space: impl std::borrow::Borrow<Space>) -> IslResult<Self> {
            let space = space.borrow().clone();
            self.ctx().assert_same(space.ctx());
            self.filter_space(space, true)
        }

        /// Remove entries on the selected domain space.
        ///
        /// # Errors
        ///
        /// Returns an error if the space cannot be used as a domain or the context interrupts the computation.
        pub fn try_subtract_domain_space(self, space: impl std::borrow::Borrow<Space>) -> IslResult<Self> {
            let space = space.borrow().clone();
            self.ctx().assert_same(space.ctx());
            self.filter_space(space, false)
        }

        fn filter_space(self, space: Space, keep: bool) -> IslResult<Self> {
            self.ctx().assert_same(space.ctx());
            self.ctx().check_tick()?;
            if !space.is_set() {
                return Err(invalid("expected set space"));
            }
            check_named_alignment(self.parameter_space(), &space)?;
            let value = self.try_align_params(&space)?;
            let (space, _) = space.align_params_to(value.parameter_space());
            value.map_entries(|entry| {
                Ok(((entry.domain_space() == &space) == keep).then_some(entry))
            })
        }

        /// Restrict the input tuple of the wrapped domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_intersect_domain_wrapped_domain(self, domain: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.match_wrapped(domain, false)
        }

        /// Restrict the output tuple of the wrapped domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_intersect_domain_wrapped_range(self, domain: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
            let domain = domain.borrow().clone();
            self.ctx().assert_same(domain.ctx());
            self.match_wrapped(domain, true)
        }

        fn match_wrapped(self, domain: UnionSet, range: bool) -> IslResult<Self> {
            self.ctx().assert_same(domain.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.parameter_space(), domain.parameter_space())?;
            let value = self.try_align_params(domain.parameter_space())?;
            let domain = domain.align_params(value.parameter_space());
            value.map_entries(|entry| {
                if !entry.domain_space().is_wrapping() {
                    return Ok(None);
                }
                let wrapped = set_space(entry.domain_space().clone()).unwrap();
                let target = if range { wrapped.range() } else { wrapped.domain() };
                let restriction = domain.extract_set(target);
                if restriction.plain_is_empty() {
                    return Ok(None);
                }
                if range {
                    entry.try_intersect_domain_wrapped_range(restriction).map(Some)
                } else {
                    entry.try_intersect_domain_wrapped_domain(restriction).map(Some)
                }
            })
        }

        fn match_domains(
            self, domain: UnionSet, keep_missing: bool, f: impl Fn($entry, Set) -> IslResult<$entry>,
        ) -> IslResult<Self> {
            self.ctx().assert_same(domain.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.parameter_space(), domain.parameter_space())?;
            let value = self.try_align_params(domain.parameter_space())?;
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
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_intersect_params(self, params: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let params = params.borrow().clone();
            self.ctx().assert_same(params.ctx());
            self.with_params(params, <$entry>::try_intersect_params)
        }

        /// Simplify the expression using the given parameter constraints.
        ///
        /// # Errors
        ///
        /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
        pub fn try_gist_params(self, params: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let params = params.borrow().clone();
            self.ctx().assert_same(params.ctx());
            self.with_params(params, <$entry>::try_gist_params)
        }

        fn with_params(self, mut params: Set, f: impl Fn($entry, Set) -> IslResult<$entry>) -> IslResult<Self> {
            self.ctx().assert_same(params.ctx());
            self.ctx().check_tick()?;
            check_named_alignment(self.parameter_space(), params.space())?;
            let value = self.try_align_params(params.space())?;
            params.align_params_to_mut(value.parameter_space());
            value.map_entries(|entry| f(entry, params.clone()).map(Some))
        }

        fn map_entries(self, mut f: impl FnMut($entry) -> IslResult<Option<$entry>>) -> IslResult<Self> {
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

        #[must_use]
        pub fn eval(&self, point: &Point) -> Val {
            self.ctx().assert_same(point.ctx());
            self.try_eval(point).expect("union polynomial evaluation failed")
        }

        /// Evaluate at the point in the expression domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the spaces are incompatible or the context interrupts the computation.
        pub fn try_eval(&self, point: &Point) -> IslResult<Val> {
            self.ctx().assert_same(point.ctx());
            self.ctx().check_tick()?;
            if point.is_void() {
                return Ok(self.ctx().val_nan());
            }
            if let Some(entry) = self.core.entry_at_space(point.space()) {
                return entry.try_eval(point);
            }
            Ok(self.ctx().val(0))
        }

        /// Drop parameters that do not occur in any expression or its domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation.
        pub fn try_drop_unused_params(mut self) -> IslResult<Self> {
            self.ctx().check_tick()?;
            for i in (0..self.parameter_space().n_param()).rev() {
                self.ctx().check_tick()?;
                let mut involved = false;
                for entry in self.entries() {
                    self.ctx().check_tick()?;
                    if entry.try_involves_dims(SetDim::Param, i..=i)? {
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
    }
}

macro_rules! union_polynomial_visitors {
    ($entry:ty, $every:ident, $try_every:ident) => {
        pub fn $every(&self, mut f: impl FnMut($entry) -> bool) -> bool {
            self.$try_every(|entry| Ok(f(entry)))
                .expect("union polynomial traversal failed")
        }

        /// Test a predicate on each member of the union.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the computation. Callback errors are propagated.
        pub fn $try_every(&self, mut f: impl FnMut($entry) -> IslResult<bool>) -> IslResult<bool> {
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
    /// Panics if the operation fails or the context interrupts it.
    pub fn from_piece(domain: Set, qp: QPolynomial) -> Self {
        domain.ctx().assert_same(qp.ctx());
        Self::try_from_piece(domain, qp).expect("piecewise polynomial construction failed")
    }

    /// Construct a piecewise expression with the given guard.
    ///
    /// # Errors
    ///
    /// Returns an error if the spaces are incompatible or the context interrupts the computation.
    pub fn try_from_piece(domain: Set, qp: QPolynomial) -> IslResult<Self> {
        domain.ctx().assert_same(qp.ctx());
        domain.ctx().check_tick()?;
        if domain.space() != qp.domain_space() {
            return Err(invalid("piece and polynomial domain spaces differ"));
        }
        Ok(Self::empty(domain.set_space()).add_piece(domain, qp))
    }

    #[must_use]
    pub fn from_qpolynomial(qp: QPolynomial) -> Self {
        let space = set_space(qp.domain_space().clone());
        Self::empty(space.clone()).add_piece(Set::universe(space), qp)
    }

    #[must_use]
    /// Convert each piece of a piecewise affine expression.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn from_pw_aff(value: PwAff) -> Self {
        Self::try_from_pw_aff(value).expect("piecewise affine polynomial conversion failed")
    }

    /// Convert each piece of a piecewise affine expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_from_pw_aff(value: PwAff) -> IslResult<Self> {
        value.ctx().check_tick()?;
        let mut result =
            Self::empty_with_domain(value.space().clone(), value.domain_space().clone());
        for (domain, aff) in value.into_pieces() {
            result.ctx().check_tick()?;
            result = result.add_piece(domain, QPolynomial::try_from_aff(aff)?);
        }
        Ok(result)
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

    operation!(as_qpolynomial, try_as_qpolynomial, QPolynomial);

    /// Extract a single quasi-polynomial defined on the full domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the expression has more than one piece or a restricted domain or the context interrupts the computation.
    pub fn try_as_qpolynomial(self) -> IslResult<QPolynomial> {
        self.ctx().check_tick()?;
        if !self.isa_qpolynomial() {
            return Err(invalid("piecewise polynomial is not a single polynomial"));
        }
        Ok(self.pieces().next().map_or_else(
            || QPolynomial::zero_on_domain(set_space(self.domain_space().clone())),
            |(_, qp)| qp,
        ))
    }

    #[must_use]
    pub fn to_union_pw_qpolynomial(self) -> UnionPwQPolynomial {
        UnionPwQPolynomial::from_pw_qpolynomial(self)
    }

    operation!(add, try_add, Self, other: impl std::borrow::Borrow<Self>);
    operation!(sub, try_sub, Self, other: impl std::borrow::Borrow<Self>);
    operation!(mul, try_mul, Self, other: impl std::borrow::Borrow<Self>);

    /// Add the expressions on their common domain and keep unmatched pieces.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_add(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.binary(other, true, |domain, left, right| {
            left.try_add(right)?.try_gist(domain.clone())
        })
    }

    /// Subtract the expressions over the union of their domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_sub(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.try_add(other.try_neg()?)
    }

    /// Multiply the expressions on their common domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_mul(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.binary(other, false, |_, left, right| left.try_mul(right))
    }

    fn binary(
        self,
        other: Self,
        include_remainders: bool,
        combine: impl FnMut(&Set, QPolynomial, QPolynomial) -> IslResult<QPolynomial>,
    ) -> IslResult<Self> {
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.space(), other.space())?;
        let left = self.try_align_params(other.space())?;
        let right = other.try_align_params(left.space())?;
        Ok(Self {
            core: partition_binary(left.core, right.core, include_remainders, combine)?,
        })
    }

    operation!(neg, try_neg, Self);

    /// Negate the expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_neg(self) -> IslResult<Self> {
        self.map_values(QPolynomial::try_neg)
    }

    #[must_use]
    /// Raise the expression to the given power.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn pow(self, exponent: u32) -> Self {
        self.try_pow(exponent)
            .expect("piecewise polynomial power failed")
    }

    /// Raise the expression to the given power.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_pow(self, exponent: u32) -> IslResult<Self> {
        self.map_values(|qp| qp.try_pow(exponent))
    }

    fn map_values(
        self,
        mut f: impl FnMut(QPolynomial) -> IslResult<QPolynomial>,
    ) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let result = PwCore::empty(self.space().clone(), self.core.meta().clone());
        Ok(Self {
            core: transform_pieces(self.core, result, |domain, qp| Ok((domain, f(qp)?)))?,
        })
    }

    #[must_use]
    /// Multiply by a rational value.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn scale_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.try_scale_val(value)
            .expect("piecewise polynomial scaling failed")
    }

    /// Multiply by a rational value.
    ///
    /// # Errors
    ///
    /// Returns an error if the factor is not rational or the context interrupts the computation.
    pub fn try_scale_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if !value.is_finite() {
            return Err(invalid("expecting rational factor"));
        }
        self.map_values(|qp| qp.try_scale_val(&value))
    }

    #[must_use]
    /// Divide by a nonzero rational value.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn scale_down_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.try_scale_down_val(value)
            .expect("piecewise polynomial scaling failed")
    }

    /// Divide by a nonzero rational value.
    ///
    /// # Errors
    ///
    /// Returns an error if the divisor is zero or not rational or the context interrupts the computation.
    pub fn try_scale_down_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if !value.is_finite() || value.is_zero() {
            return Err(invalid("expecting nonzero rational divisor"));
        }
        self.try_scale_val(value.inv())
    }

    #[must_use]
    /// Evaluate at the point in the expression domain.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn eval(&self, point: &Point) -> Val {
        self.ctx().assert_same(point.ctx());
        self.try_eval(point)
            .expect("piecewise polynomial evaluation failed")
    }

    /// Evaluate at the point in the expression domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the spaces are incompatible or the context interrupts the computation.
    pub fn try_eval(&self, point: &Point) -> IslResult<Val> {
        self.ctx().assert_same(point.ctx());
        self.ctx().check_tick()?;
        if parameters_match(self.domain_space(), point.space()) {
            return eval_aligned_pw_qpolynomial(self, point);
        }
        check_named_alignment(self.domain_space(), point.space())?;
        let aligned = self.clone().try_align_params(point.space())?;
        if point.space().n_param() != aligned.domain_space().n_param() {
            return Err(invalid("no value specified for some parameters"));
        }
        let point = point.clone().align_params(aligned.domain_space());
        eval_aligned_pw_qpolynomial(&aligned, &point)
    }

    operation!(max, try_max, Val);
    operation!(min, try_min, Val);

    /// Compute the maximum over the piece domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_max(self) -> IslResult<Val> {
        self.opt(true)
    }

    /// Compute the minimum over the piece domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_min(self) -> IslResult<Val> {
        self.opt(false)
    }

    fn opt(self, maximize: bool) -> IslResult<Val> {
        self.ctx().check_tick()?;
        let mut optimum = None;
        for (domain, qp) in self.pieces() {
            self.ctx().check_tick()?;
            let value = qp.try_opt_on_domain(domain, maximize)?;
            optimum = Some(update_optimum(optimum, value, maximize));
        }
        Ok(optimum.unwrap_or_else(|| self.ctx().val(0)))
    }

    operation!(domain_reverse, try_domain_reverse, Self);

    /// Reverse the relation wrapped by the domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the domain does not wrap a relation or the context interrupts the computation.
    pub fn try_domain_reverse(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let space = set_space(self.domain_space().clone());
        if !space.is_wrapping() {
            return Err(invalid("polynomial domain is not a wrapped relation"));
        }
        let new_domain = space.wrapped_reverse();
        let result = Self::empty_with_domain(
            self.space()
                .clone()
                .replace_expression_domain(new_domain.as_space()),
            new_domain.into_space(),
        );
        Ok(Self {
            core: transform_pieces(self.core, result.core, |domain, qp| {
                Ok((domain.wrapped_reverse(), qp.try_domain_reverse()?))
            })?,
        })
    }

    #[must_use]
    /// Split the domain into nonnegative and negative parts for the selected dimensions.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn split_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self {
        self.try_split_dims(dim, range)
            .expect("piecewise polynomial dimension split failed")
    }

    /// Split the domain into nonnegative and negative parts for the selected dimensions.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_split_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let (first, count) = normalize_range(self.dim(dim), range)?;
        let result = PwCore::empty(self.space().clone(), self.core.meta().clone());
        Ok(Self {
            core: transform_pieces(self.core, result, |domain, qp| {
                Ok((domain.try_split_dims(dim, first..first + count)?, qp))
            })?,
        })
    }

    #[must_use]
    /// Split pieces where a floor division takes at most the given number of values.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn split_periods(self, max_periods: usize) -> Self {
        self.try_split_periods(max_periods)
            .expect("piecewise polynomial period split failed")
    }

    /// Split pieces where a floor division takes at most the given number of values.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_split_periods(self, max_periods: usize) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let mut result = Self::empty_with_domain(self.space().clone(), self.domain_space().clone());
        let max_periods = Int::from_i128(max_periods as i128);
        for (domain, qp) in self.pieces() {
            self.ctx().check_tick()?;
            result = split_periods(result, domain, qp, &max_periods)?;
        }
        Ok(result)
    }

    #[must_use]
    /// Replace floor divisions with rational expressions in the requested approximation direction.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn to_polynomial(self, sign: i32) -> Self {
        self.try_to_polynomial(sign)
            .expect("piecewise polynomial approximation failed")
    }

    /// Replace floor divisions with rational expressions in the requested approximation direction.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_to_polynomial(self, sign: i32) -> IslResult<Self> {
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
                result = result.clone().add_piece(orthant, upper.try_add(lower)?);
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

fn eval_aligned_pw_qpolynomial(pw: &PwQPolynomial, point: &Point) -> IslResult<Val> {
    if pw.domain_space() != point.space() {
        return Err(invalid("point and piecewise polynomial spaces differ"));
    }
    if point.is_void() {
        return Ok(pw.ctx().val_nan());
    }
    for (domain, qp) in pw.pieces() {
        pw.ctx().check_tick()?;
        if domain.try_contains_point(point)? {
            return qp.try_eval(point);
        }
    }
    Ok(pw.ctx().val(0))
}

fn split_periods(
    mut result: PwQPolynomial,
    domain: Set,
    qp: QPolynomial,
    max_periods: &Int,
) -> IslResult<PwQPolynomial> {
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
        let LpResult::Optimal { value: min, .. } =
            domain.try_solve_lp_rounded(false, &objective, 1)?
        else {
            continue;
        };
        let LpResult::Optimal { value: max, .. } =
            domain.try_solve_lp_rounded(true, &objective, 1)?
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
            let slice = domain.clone().try_intersect(Set::from_basic_set(slice))?;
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
    union_polynomial_domain!(PwQPolynomial, try_add_pw_qpolynomial, |value: &Self| {
        Self::empty(value.parameter_space().clone())
    });
    union_polynomial_visitors!(
        PwQPolynomial,
        every_pw_qpolynomial,
        try_every_pw_qpolynomial
    );

    #[must_use]
    pub fn zero(space: Space) -> Self {
        Self::empty(space.params())
    }

    #[must_use]
    /// Construct the expression from a piecewise quasi-polynomial.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn from_pw_qpolynomial(value: PwQPolynomial) -> Self {
        Self::try_from_pw_qpolynomial(value).expect("union polynomial construction failed")
    }

    /// Construct the expression from a piecewise quasi-polynomial.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_from_pw_qpolynomial(value: PwQPolynomial) -> IslResult<Self> {
        Self::zero(value.space().clone()).try_add_pw_qpolynomial(value)
    }

    operation!(add_pw_qpolynomial, try_add_pw_qpolynomial, Self, value: impl std::borrow::Borrow<PwQPolynomial>);
    operation!(add, try_add, Self, other: impl std::borrow::Borrow<Self>);
    operation!(sub, try_sub, Self, other: impl std::borrow::Borrow<Self>);
    operation!(mul, try_mul, Self, other: impl std::borrow::Borrow<Self>);
    operation!(neg, try_neg, Self);
    operation!(domain_reverse, try_domain_reverse, Self);

    /// Add a piecewise quasi-polynomial to the union.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_add_pw_qpolynomial(
        self,
        value: impl std::borrow::Borrow<PwQPolynomial>,
    ) -> IslResult<Self> {
        let value = value.borrow().clone();
        self.ctx().assert_same(value.ctx());
        self.ctx().check_tick()?;
        if value.is_empty() {
            return Ok(self);
        }
        let result = self.try_align_params(value.space())?;
        let value = value.try_align_params(result.parameter_space())?;
        let core = result.core.insert_with(value, |entry, other| {
            *entry = entry.clone().try_add(other)?;
            Ok(())
        })?;
        Ok(Self { core })
    }

    #[must_use]
    /// Extract the polynomial on the requested expression space.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn extract_pw_qpolynomial(&self, space: Space) -> PwQPolynomial {
        self.ctx().assert_same(space.ctx());
        self.try_extract_pw_qpolynomial(space)
            .expect("union polynomial extraction failed")
    }

    /// Extract the polynomial on the requested expression space.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid scalar expression space or if the context interrupts the computation.
    pub fn try_extract_pw_qpolynomial(&self, space: Space) -> IslResult<PwQPolynomial> {
        self.ctx().assert_same(space.ctx());
        self.ctx().check_tick()?;
        if space.tuple_dim(multi_result_tuple(&space)) != Some(1) {
            return Err(invalid("scalar expression requires one result coordinate"));
        }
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
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_add(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.parameter_space(), other.parameter_space())?;
        let mut result = self.try_align_params(other.parameter_space())?;
        for entry in other.core.into_entries() {
            result = result.try_add_pw_qpolynomial(entry)?;
        }
        Ok(result)
    }

    /// Subtract the expressions over the union of their domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_sub(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.try_add(other.try_neg()?)
    }

    /// Multiply the expressions on their common domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_mul(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.parameter_space(), other.parameter_space())?;
        let value = self.try_align_params(other.parameter_space())?;
        let other = other.try_align_params(value.parameter_space())?;
        value.map_entries(|entry| {
            other
                .core
                .entry_at_space(entry.domain_space())
                .map(|other| entry.try_mul(other))
                .transpose()
        })
    }

    /// Negate the expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_neg(self) -> IslResult<Self> {
        self.map_entries(|entry| entry.try_neg().map(Some))
    }

    #[must_use]
    /// Multiply by a rational value.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn scale_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.try_scale_val(value)
            .expect("union polynomial scaling failed")
    }

    /// Multiply by a rational value.
    ///
    /// # Errors
    ///
    /// Returns an error if the factor is not rational or the context interrupts the computation.
    pub fn try_scale_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if !value.is_finite() {
            return Err(invalid("expecting rational factor"));
        }
        self.map_entries(|entry| entry.try_scale_val(&value).map(Some))
    }

    #[must_use]
    /// Divide by a nonzero rational value.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn scale_down_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.try_scale_down_val(value)
            .expect("union polynomial scaling failed")
    }

    /// Divide by a nonzero rational value.
    ///
    /// # Errors
    ///
    /// Returns an error if the divisor is zero or not rational or the context interrupts the computation.
    pub fn try_scale_down_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if !value.is_finite() || value.is_zero() {
            return Err(invalid("expecting nonzero rational divisor"));
        }
        self.try_scale_val(value.inv())
    }

    /// Reverse the relation wrapped by the domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the domain does not wrap a relation or the context interrupts the computation.
    pub fn try_domain_reverse(self) -> IslResult<Self> {
        self.map_entries(|entry| {
            if entry.domain_space().is_wrapping() {
                entry.try_domain_reverse().map(Some)
            } else {
                Ok(None)
            }
        })
    }

    #[must_use]
    /// Replace floor divisions with rational expressions in the requested approximation direction.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn to_polynomial(self, sign: i32) -> Self {
        self.try_to_polynomial(sign)
            .expect("union polynomial approximation failed")
    }

    /// Replace floor divisions with rational expressions in the requested approximation direction.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_to_polynomial(self, sign: i32) -> IslResult<Self> {
        self.map_entries(|entry| entry.try_to_polynomial(sign).map(Some))
    }
}

impl PwQPolynomial {
    fn try_morph_domain(self, morph: &crate::math::morph::Morph) -> IslResult<Self> {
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
    #[must_use]
    /// Factor the domain and multiply the results of applying the callback to each factor.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn multiplicative_call(self, mut f: impl FnMut(Self) -> PwQPolynomial) -> PwQPolynomial {
        self.try_multiplicative_call(|set| Ok(f(set)))
            .expect("multiplicative polynomial call failed")
    }

    /// Factor the domain and multiply the results of applying the callback to each factor.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation. Callback errors are propagated.
    pub fn try_multiplicative_call(
        self,
        mut f: impl FnMut(Self) -> IslResult<PwQPolynomial>,
    ) -> IslResult<PwQPolynomial> {
        multiplicative(self, &mut f)
    }
}

fn multiplicative(
    domain: BasicSet,
    f: &mut impl FnMut(BasicSet) -> IslResult<PwQPolynomial>,
) -> IslResult<PwQPolynomial> {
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
    } else if !domain.try_is_bounded()? {
        Some(ctx.val_infty())
    } else {
        None
    };
    if let Some(value) = constant {
        let domain = domain.try_params()?;
        let value = QPolynomial::val_on_domain(domain.set_space(), value);
        return PwQPolynomial::try_from_piece(Set::from_basic_set(domain), value);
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
    f: &mut impl FnMut(BasicSet) -> IslResult<PwQPolynomial>,
) -> IslResult<PwQPolynomial> {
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
            result = result.clone().try_mul(factor)?;
            Ok(true)
        },
        tick,
    )?;
    Ok(result)
}

fn multiplicative_base(
    domain: BasicSet,
    f: &mut impl FnMut(BasicSet) -> IslResult<PwQPolynomial>,
) -> IslResult<PwQPolynomial> {
    let ctx = domain.ctx().clone();
    let count = domain.n_equality() + domain.n_inequality();
    let domain = domain.try_remove_redundancies()?.try_detect_equalities()?;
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
) -> IslResult<bool> {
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
