//! Operations on heterogeneous affine expression containers.

use super::{ScalarOrder, empty_multi, projection, set_space};
use crate::aff::{expression_domain_space, multi_result_tuple, scalar_expression_space};

use crate::relation::check_named_alignment;
use crate::template::union::UnionGroupEntry;
use crate::{
    Aff, IntoVal, LimitResult, Map, MapSpace, MultiAff, MultiPwAff, MultiVal, PwAff, PwMultiAff,
    Set, SetSpace, Space, SpaceDim,
};
use crate::{MultiUnionPwAff, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet};

fn range_space(space: &Space) -> Space {
    if space.is_map() {
        space.clone().range_raw()
    } else {
        space.clone()
    }
}

fn union_entry_space(domain: &Space, range: &Space) -> Space {
    if domain.is_params() {
        range.clone()
    } else {
        MapSpace::from_domain_and_range(set_space(domain), set_space(range)).into_space()
    }
}

macro_rules! union_pieces {
    ($member:ty, $add:ident, $domain:expr, $space:expr, $empty:expr) => {
        /// Return the domains of all entries.
        /// # Errors
        /// Returns an error if the context is aborted or its operation quota is exceeded.
        #[track_caller]
        pub fn domain(&self) -> LimitResult<UnionSet> {
            self.ctx().check_tick()?;
            self.entries().try_fold(
                UnionSet::empty(self.parameter_space().clone()),
                |union, entry| Ok(union.add_set(entry.domain()?)),
            )
        }

        fn map_members(
            self,
            mut f: impl FnMut($member) -> LimitResult<$member>,
        ) -> LimitResult<Self> {
            let mut result = Self::empty(self.parameter_space().clone());
            for part in self.entries() {
                self.ctx().check_tick()?;
                result = result.$add(f(part)?)?;
            }
            Ok(result)
        }

        fn zip_members(
            self,
            other: Self,
            union: bool,
            f: impl Fn($member, $member) -> LimitResult<$member>,
        ) -> LimitResult<Self> {
            check_named_alignment(self.parameter_space(), other.parameter_space());
            let left = self.align_params(other.parameter_space());
            let right = other.align_params(left.parameter_space());
            let mut result = Self::empty(left.parameter_space().clone());
            for member in left.entries() {
                left.ctx().check_tick()?;
                if let Some(other) = right.entries().find(|part| $space(part) == $space(&member)) {
                    result = result.$add(f(member, other)?)?;
                } else if union {
                    result = result.$add(member)?;
                }
            }
            if union {
                for member in right.entries() {
                    right.ctx().check_tick()?;
                    if !left.entries().any(|part| $space(&part) == $space(&member)) {
                        result = result.$add(member)?;
                    }
                }
            }
            Ok(result)
        }

        fn apply_context(
            self,
            context: UnionSet,
            keep_unmatched: bool,
            op: impl Fn($member, Set) -> LimitResult<$member>,
        ) -> LimitResult<Self> {
            check_named_alignment(self.parameter_space(), context.parameter_space());
            let value = self.align_params(context.parameter_space());
            let context = context.align_params(value.parameter_space());
            let mut result = Self::empty(value.parameter_space().clone());
            for part in value.entries() {
                value.ctx().check_tick()?;
                let domain = $domain(&part);
                if context.contains(&domain) {
                    let set = context.extract_set(set_space(&domain));
                    result = result.$add(op(part, set)?)?;
                } else if keep_unmatched {
                    result = result.$add(part)?;
                }
            }
            Ok(result)
        }

        binary!(intersect_domain_space, Space, Self, |value, space| {
            value.map_members(|part| {
                if $domain(&part).has_equal_tuples(&space) {
                    Ok(part)
                } else {
                    Ok($empty(part.space().clone()))
                }
            })
        });

        binary!(intersect_domain, UnionSet, Self, |value, context| {
            if context.is_params() {
                return value.intersect_params(context.as_set()?);
            }
            value.apply_context(context, false, <$member>::intersect_domain)
        });

        binary!(intersect_params, Set, Self, |value, context| {
            check_named_alignment(value.parameter_space(), context.space());
            value
                .align_params(context.space())
                .map_members(|part| part.intersect_params(context.clone()))
        });

        binary!(subtract_domain, UnionSet, Self, |value, context| {
            value.apply_context(context, true, <$member>::subtract_domain)
        });

        binary!(gist, UnionSet, Self, |value, context| {
            if context.is_params() {
                return value.gist_params(context.as_set()?);
            }
            value.apply_context(context, false, <$member>::gist)
        });

        binary!(gist_params, Set, Self, |value, context| {
            check_named_alignment(value.parameter_space(), context.space());
            value
                .align_params(context.space())
                .map_members(|part| part.gist_params(context.clone()))
        });

        unary!(coalesce, Self, |value| {
            value.map_members(<$member>::coalesce)
        });

        unary!(neg, Self, |value| { value.map_members(<$member>::neg) });

        scalar_operation!(scale_val, |value, scale| {
            if !scale.is_finite() {
                panic!("scale factor must be rational");
            }
            value.map_members(|part| part.scale_val(&scale))
        });

        scalar_operation!(scale_down_val, |value, scale| {
            if !scale.is_finite() || !scale.is_positive() {
                panic!("scale divisor must be positive and rational");
            }
            value.map_members(|part| part.scale_down_val(&scale))
        });

        binary!(add, Self, Self, |left, right| {
            left.zip_members(right, false, <$member>::add)
        });

        binary!(sub, Self, Self, |left, right| {
            left.zip_members(right, false, <$member>::sub)
        });

        binary!(union_add, Self, Self, |left, right| {
            left.zip_members(right, true, <$member>::union_add)
        });
    };
}

fn scalar_domain(part: &PwAff) -> Space {
    part.domain_space().clone()
}

fn multi_domain(part: &PwMultiAff) -> Space {
    part.domain_space()
}

fn scalar_space(part: &PwAff) -> Space {
    part.space().clone()
}

fn multi_space(part: &PwMultiAff) -> Space {
    part.space().clone()
}

impl UnionPwAff {
    union_pieces!(
        PwAff,
        add_pw_aff,
        scalar_domain,
        scalar_space,
        PwAff::empty_in_space
    );

    /// Construct a singleton union of scalar expressions.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_pw_aff(value: PwAff) -> LimitResult<Self> {
        Self::empty(value.space().clone().params()).add_pw_aff(value)
    }

    /// Construct a singleton union from an affine expression.
    ///
    /// # Errors
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_aff(value: Aff) -> LimitResult<Self> {
        Self::from_pw_aff(PwAff::from_aff(value))
    }

    /// Construct a constant on a heterogeneous domain.
    ///
    /// # Panics
    ///
    /// Panics if the constant is invalid.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "constructor consumes the public domain handle"
    )]
    /// # Errors
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn val_on_domain(domain: UnionSet, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(domain.ctx());
        domain.entries().try_fold(
            Self::empty(domain.parameter_space().clone()),
            |union, set| union.add_pw_aff(PwAff::val_on_domain(set, &value)?),
        )
    }

    /// Evaluate a parametric piecewise affine expression on every member domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn pw_aff_on_domain(domain: UnionSet, value: PwAff) -> LimitResult<Self> {
        domain.ctx().assert_same(value.ctx());
        domain.ctx().check_tick()?;
        assert!(
            value.domain_space().is_params(),
            "expecting parametric expression"
        );
        check_named_alignment(domain.parameter_space(), value.space());
        let domain = domain.align_params(value.space());
        let value = value.align_params(domain.parameter_space());
        let mut result = Self::empty(domain.parameter_space().clone());
        for set in domain.entries() {
            domain.ctx().check_tick()?;
            let space = union_entry_space(set.space(), value.space());
            let mut lifted = PwAff::empty_in_space(space);
            let n = set.space().dim(SpaceDim::Set).expect("set dimension");
            for (params, item) in value.pieces() {
                domain.ctx().check_tick()?;
                let restricted = set.clone().intersect_params(params)?;
                if restricted.is_empty()? {
                    continue;
                }
                let mut item = if n == 0 {
                    item
                } else {
                    item.add_domain_dims(n)
                };
                item.reset_domain_space(set.space());
                lifted = lifted.add_piece(restricted, item);
            }
            result = result.add_pw_aff(lifted)?;
        }
        Ok(result)
    }

    /// Extract the scalar function on a given tuple.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn extract_pw_aff(&self, space: Space) -> LimitResult<PwAff> {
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
            .unwrap_or_else(|| PwAff::empty_in_space(space)))
    }

    unary!(floor, Self, |value| { value.map_members(PwAff::floor) });
    unary!(ceil, Self, |value| { value.map_members(PwAff::ceil) });

    scalar_operation!(mod_val, |value, modulus| {
        assert!(
            modulus.is_integer() && modulus.is_positive(),
            "modulus must be a positive integer"
        );
        value.map_members(|part| part.mod_val(&modulus))
    });

    unary!(zero_union_set, UnionSet, |value| {
        let mut result = UnionSet::empty(value.parameter_space().clone());
        for entry in value.entries() {
            result = result.add_set(entry.zero_set()?);
        }
        Ok(result)
    });

    binary!(
        pullback_union_pw_multi_aff,
        UnionPwMultiAff,
        Self,
        |outer, inner| {
            let map =
                UnionPwMultiAff::from_union_pw_aff(outer)?.pullback_union_pw_multi_aff(inner)?;
            let mut result = Self::empty(map.parameter_space().clone());
            for entry in map.entries() {
                let piece = entry.pw_aff_at(0)?;
                let domain = scalar_domain(&piece);
                let existing = result.entries().find(|p| p.domain_space() == &domain);
                if let Some(existing) = existing {
                    let merged = existing.add_disjoint(piece)?;
                    result = result.map_members(|p| {
                        Ok(if p.domain_space() == &domain {
                            merged.clone()
                        } else {
                            p
                        })
                    })?;
                } else {
                    result = result.add_pw_aff(piece)?;
                }
            }
            Ok(result)
        }
    );
}

impl UnionPwMultiAff {
    union_pieces!(
        PwMultiAff,
        add_pw_multi_aff,
        multi_domain,
        multi_space,
        empty_multi
    );

    /// Construct a singleton union of piecewise mappings.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    /// # Panics
    /// Panics if the expression has no result tuple.
    pub fn from_pw_multi_aff(value: PwMultiAff) -> LimitResult<Self> {
        Self::empty(value.space().clone().params()).add_pw_multi_aff(value)
    }

    /// Construct a singleton union from a multi-affine mapping.
    ///
    /// # Errors
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_multi_aff(value: MultiAff) -> LimitResult<Self> {
        Self::from_pw_multi_aff(PwMultiAff::from_multi_aff(value))
    }

    /// Construct a singleton union from a scalar affine expression.
    ///
    /// # Errors
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_aff(value: Aff) -> LimitResult<Self> {
        Self::from_pw_multi_aff(PwMultiAff::from_pw_aff(PwAff::from_aff(value)))
    }

    /// Promote scalar functions to one-coordinate mappings.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_union_pw_aff(value: impl std::borrow::Borrow<UnionPwAff>) -> LimitResult<Self> {
        let value = value.borrow();
        value.entries().map(PwMultiAff::from_pw_aff).try_fold(
            Self::empty(value.parameter_space().clone()),
            Self::add_pw_multi_aff,
        )
    }

    /// Construct a mapping from each domain to the empty tuple.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_domain(value: impl std::borrow::Borrow<UnionSet>) -> LimitResult<Self> {
        let value = value.borrow().clone();
        let range = SetSpace::set_from_params(value.parameter_space().clone()).into_space();
        let mut result = Self::empty(value.parameter_space().clone());
        for set in value.entries() {
            let space = union_entry_space(set.space(), &range);
            result =
                result.add_pw_multi_aff(PwMultiAff::from_piece(set, MultiAff::zero(space))?)?;
        }
        Ok(result)
    }

    /// Extract a parametric coordinate function for each single-valued set.
    ///
    /// # Errors
    ///
    /// Returns an error if interrupted. Multiple points per parameter value yield `Ok(None)`.
    #[track_caller]
    pub fn from_union_set(value: impl std::borrow::Borrow<UnionSet>) -> LimitResult<Option<Self>> {
        let value = value.borrow();
        value.ctx().check_tick()?;
        let mut result = Self::empty(value.parameter_space().clone());
        for set in value.entries() {
            let Some(piece) = PwMultiAff::from_set(set)? else {
                return Ok(None);
            };
            for previous in result.entries() {
                if !previous.domain()?.is_disjoint_from(piece.domain()?)? {
                    return Ok(None);
                }
            }
            result = result.add_pw_multi_aff(piece)?;
        }
        Ok(Some(result))
    }

    /// Extract a function from a single-valued union map.
    ///
    /// # Errors
    ///
    /// Returns an error if interrupted. Multiple outputs for one input yield `Ok(None)`.
    #[track_caller]
    pub fn from_union_map(value: impl std::borrow::Borrow<UnionMap>) -> LimitResult<Option<Self>> {
        let value = value.borrow();
        value.ctx().check_tick()?;
        if !value.is_single_valued()? {
            return Ok(None);
        }
        let mut result = Self::empty(value.parameter_space().clone());
        for map in value.entries() {
            let Some(piece) = PwMultiAff::from_map(map)? else {
                return Ok(None);
            };
            result = result.add_pw_multi_aff(piece)?;
        }
        Ok(Some(result))
    }

    /// Separate a union mapping into coordinate functions with a common result tuple.
    ///
    /// # Errors
    ///
    /// Returns an error if interrupted. An empty union or differing result tuples yield `Ok(None)`.
    #[track_caller]
    pub fn as_multi_union_pw_aff(self) -> LimitResult<Option<MultiUnionPwAff>> {
        MultiUnionPwAff::from_union_pw_multi_aff(self)
    }

    /// Extract the function on a given full tuple space.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn extract_pw_multi_aff(&self, space: Space) -> LimitResult<PwMultiAff> {
        self.ctx().assert_same(space.ctx());
        self.ctx().check_tick()?;
        assert!(
            space.tuple_dim(multi_result_tuple(&space)).is_some(),
            "expression requires a result tuple"
        );
        Ok(self
            .core
            .entry_at_space(&expression_domain_space(&space), &space)
            .unwrap_or_else(|| empty_multi(space)))
    }

    /// Collect coordinate expressions over their shared domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_multi_union_pw_aff(
        value: impl std::borrow::Borrow<MultiUnionPwAff>,
    ) -> LimitResult<Self> {
        let value = value.borrow();
        let domain = value.domain()?;
        let mut result = Self::empty(value.space().clone().params());
        for set in domain.entries() {
            value.ctx().check_tick()?;
            let multi = value.extract_on(set.space())?;
            result = result.add_pw_multi_aff(PwMultiAff::from_multi_pw_aff(multi)?)?;
        }
        Ok(result)
    }

    fn range_product_impl(self, other: Self, flat: bool) -> LimitResult<Self> {
        check_named_alignment(self.parameter_space(), other.parameter_space());
        let left = self.align_params(other.parameter_space());
        let right = other.align_params(left.parameter_space());
        let mut result = Self::empty(left.parameter_space().clone());
        for a in left.entries() {
            for b in right.entries() {
                left.ctx().check_tick()?;
                if a.domain_space() == b.domain_space() {
                    let part = if flat {
                        a.clone().flat_range_product(b)?
                    } else {
                        a.clone().range_product(b)?
                    };
                    result = result.add_pw_multi_aff(part)?;
                }
            }
        }
        Ok(result)
    }

    binary!(flat_range_product, Self, Self, |left, right| {
        left.range_product_impl(right, true)
    });
    binary!(range_product, Self, Self, |left, right| {
        left.range_product_impl(right, false)
    });

    fn range_factor_impl(self, range: bool) -> LimitResult<Self> {
        let mut result = Self::empty(self.parameter_space().clone());
        for part in self.entries() {
            self.ctx().check_tick()?;
            if range_space(part.space()).is_wrapping() {
                let part = if range {
                    part.range_factor_range()?
                } else {
                    part.range_factor_domain()?
                };
                result = result.add_pw_multi_aff(part)?;
            }
        }
        Ok(result)
    }

    unary!(range_factor_domain, Self, |value| {
        value.range_factor_impl(false)
    });
    unary!(range_factor_range, Self, |value| {
        value.range_factor_impl(true)
    });

    binary!(pullback_union_pw_multi_aff, Self, Self, |outer, inner| {
        check_named_alignment(outer.parameter_space(), inner.parameter_space());
        let outer = outer.align_params(inner.parameter_space());
        let inner = inner.align_params(outer.parameter_space());
        let mut result = Self::empty(outer.parameter_space().clone());
        for a in outer.entries() {
            for b in inner.entries() {
                outer.ctx().check_tick()?;
                if a.domain_space() == range_space(b.space()) {
                    result = result.add_pw_multi_aff(a.clone().pullback_pw_multi_aff(b)?)?;
                }
            }
        }
        Ok(result)
    });
}

impl MultiUnionPwAff {
    pub(crate) fn floor(self) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        self.transform(UnionPwAff::floor, Ok)
    }

    unary!(coalesce, Self, |value| {
        value.transform(UnionPwAff::coalesce, Ok)
    });

    binary!(flat_range_product, Self, Self, |left, right| {
        check_named_alignment(left.space(), right.space());
        let left = left.align_params(right.space());
        let right = right.align_params(left.space());
        let space = set_space(left.space())
            .product(set_space(right.space()))
            .flatten();
        let (_, mut items, left_domain) = left.core.into_parts();
        let (_, right_items, right_domain) = right.core.into_parts();
        for item in right_items {
            space.ctx().check_tick()?;
            items.push(item);
        }
        let mut product = if items.is_empty() {
            Self::zero(space)
        } else {
            Self::new(space, items, None)
        };
        for domain in [left_domain, right_domain].into_iter().flatten() {
            product = product.intersect_domain(domain)?;
        }
        Ok(product)
    });

    /// Construct a zero-output expression with no parameter constraints.
    ///
    /// # Panics
    ///
    /// Panics if the result space is not a proper zero-dimensional set.
    #[must_use]
    pub fn zero(space: SetSpace) -> Self {
        assert!(
            space.is_proper_set() && space.as_space().dim(SpaceDim::Set) == Some(0),
            "expected a proper zero-dimensional set space"
        );
        let params = set_space(&space.as_space().clone().params());
        Self::new(
            space,
            Vec::new(),
            Some(UnionSet::from_set(Set::universe(params))),
        )
    }

    /// Promote a scalar union expression to a one-coordinate tuple.
    #[must_use]
    pub fn from_union_pw_aff(value: impl std::borrow::Borrow<UnionPwAff>) -> Self {
        let value = value.borrow();
        let space = SetSpace::set_from_params(value.parameter_space().clone())
            .into_space()
            .insert_dims(SpaceDim::Set, 0, 1);
        Self::new(set_space(&space), vec![value.clone()], None)
    }

    /// Convert a multi-affine mapping to a multi-union expression.
    ///
    /// # Errors
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_multi_aff(value: MultiAff) -> LimitResult<Self> {
        Self::from_multi_pw_aff(MultiPwAff::from_multi_aff(value))
    }

    /// Convert a multi-piecewise affine mapping to a multi-union expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_multi_pw_aff(value: MultiPwAff) -> LimitResult<Self> {
        value.ctx().check_tick()?;
        let (space, elements, domain) = value.core.into_parts();
        let range = set_space(&range_space(&space));
        let domain = domain.map(UnionSet::from_set);
        let items = elements
            .into_iter()
            .map(UnionPwAff::from_pw_aff)
            .collect::<LimitResult<_>>()?;
        Ok(Self::new(range, items, domain))
    }

    /// Separate a union mapping into scalar coordinate functions.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_union_pw_multi_aff(
        value: impl std::borrow::Borrow<UnionPwMultiAff>,
    ) -> LimitResult<Option<Self>> {
        let value = value.borrow();
        value.ctx().check_tick()?;
        let Some(first) = value.entries().next() else {
            return Ok(None);
        };
        let range = range_space(first.space());
        let n = range.dim(SpaceDim::Set).unwrap_or(0);
        let mut components = vec![UnionPwAff::empty(value.parameter_space().clone()); n];
        for piece in value.entries() {
            value.ctx().check_tick()?;
            if range_space(piece.space()) != range {
                return Ok(None);
            }
            for (i, component) in components.iter_mut().enumerate() {
                let scalar = piece.pw_aff_at(i)?;
                let prior = component.extract_pw_aff(scalar.space().clone())?;
                let scalar = prior.add_disjoint(scalar)?;
                let space = scalar.domain_space().clone();
                let mut updated = UnionPwAff::empty(value.parameter_space().clone());
                for member in component.entries() {
                    if member.domain_space() != &space {
                        updated = updated.add_pw_aff(member)?;
                    }
                }
                *component = updated.add_pw_aff(scalar)?;
            }
        }
        Ok(Some(Self::new(
            set_space(&range),
            components,
            (n == 0).then(|| value.domain()).transpose()?,
        )))
    }

    /// Extract coordinate functions from a union map with a common result tuple.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn from_union_map(value: impl std::borrow::Borrow<UnionMap>) -> LimitResult<Option<Self>> {
        let value = value.borrow();
        let Some(mapping) = UnionPwMultiAff::from_union_map(value)? else {
            return Ok(None);
        };
        mapping.as_multi_union_pw_aff()
    }

    /// Construct a tuple of constants restricted to the given union domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn multi_val_on_domain(
        domain: impl std::borrow::Borrow<UnionSet>,
        value: impl std::borrow::Borrow<MultiVal>,
    ) -> LimitResult<Self> {
        let domain = domain.borrow().clone();
        let value = value.borrow().clone();
        domain.ctx().assert_same(value.ctx());
        domain.ctx().check_tick()?;
        check_named_alignment(domain.parameter_space(), value.space());
        let domain = domain.align_params(value.space());
        let value = value.align_params(domain.parameter_space());
        let mut coordinates = Vec::with_capacity(value.len());
        for value in value.iter() {
            domain.ctx().check_tick()?;
            assert!(
                value.is_finite() || value.is_nan(),
                "invalid affine constant"
            );
            let mut coordinate = UnionPwAff::empty(domain.parameter_space().clone());
            for set in domain.entries() {
                let affine =
                    Aff::val_on_domain(crate::LocalSpace::from(set.space().clone()), &value);
                coordinate = coordinate.add_pw_aff(PwAff::from_piece(set, affine)?)?;
            }
            coordinates.push(coordinate);
        }
        let explicit = coordinates.is_empty().then_some(domain);
        Ok(Self::new(value.set_space(), coordinates, explicit))
    }

    /// Evaluate a parametric tuple of affine expressions on a union domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn multi_aff_on_domain(
        domain: impl std::borrow::Borrow<UnionSet>,
        value: impl std::borrow::Borrow<MultiAff>,
    ) -> LimitResult<Self> {
        let domain = domain.borrow().clone();
        let value = value.borrow().clone();
        domain.ctx().assert_same(value.ctx());
        domain.ctx().check_tick()?;
        Self::pw_multi_aff_on_domain(domain, PwMultiAff::from_multi_aff(value))
    }

    /// Evaluate a parametric piecewise tuple on a union domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn pw_multi_aff_on_domain(domain: UnionSet, value: PwMultiAff) -> LimitResult<Self> {
        domain.ctx().assert_same(value.ctx());
        domain.ctx().check_tick()?;
        assert!(
            value.domain_space().is_params(),
            "expecting parametric expression"
        );
        check_named_alignment(domain.parameter_space(), value.space());
        let domain = domain.align_params(value.space());
        let value = value.align_params(domain.parameter_space());
        let n = value.space().dim(SpaceDim::Set).expect("parametric result");
        let mut coordinates = Vec::with_capacity(n);
        for i in 0..n {
            coordinates.push(UnionPwAff::pw_aff_on_domain(
                domain.clone(),
                value.pw_aff_at(i)?,
            )?);
        }
        let explicit = coordinates.is_empty().then_some(domain);
        Ok(Self::new(set_space(value.space()), coordinates, explicit))
    }

    /// Return the shared domain of the coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    /// # Panics
    /// Panics if the expression lacks a required domain.
    pub fn domain(&self) -> LimitResult<UnionSet> {
        self.ctx().check_tick()?;
        if let Some(domain) = self.explicit_domain() {
            return Ok(domain.clone());
        }
        let mut components = self.iter();
        let domain = components
            .next()
            .expect("missing explicit domain")
            .domain()?;
        components.try_fold(domain, |domain, part| domain.intersect(part.domain()?))
    }

    fn extract_on(&self, domain: &Space) -> LimitResult<MultiPwAff> {
        let space = union_entry_space(domain, self.space());
        let scalar = scalar_expression_space(domain.clone());
        let elements = self
            .iter()
            .map(|part| part.extract_pw_aff(scalar.clone()))
            .collect::<LimitResult<_>>()?;
        let domain = self
            .explicit_domain()
            .map(|set| set.extract_set(set_space(domain)));
        Ok(MultiPwAff::new_in_space(space, elements, domain))
    }

    fn transform(
        self,
        mut fn_part: impl FnMut(UnionPwAff) -> LimitResult<UnionPwAff>,
        f_domain: impl FnOnce(UnionSet) -> LimitResult<UnionSet>,
    ) -> LimitResult<Self> {
        let (space, components, domain) = self.core.into_parts();
        let components = components
            .into_iter()
            .map(|part| {
                space.ctx().check_tick()?;
                fn_part(part)
            })
            .collect::<LimitResult<_>>()?;
        Ok(Self::new(
            set_space(&space),
            components,
            domain.map(f_domain).transpose()?,
        ))
    }

    binary!(intersect_domain, UnionSet, Self, |value, context| {
        check_named_alignment(value.space(), context.parameter_space());
        let value = value.align_params(context.parameter_space());
        let context = context.align_params(value.space());
        value.transform(
            |part| part.intersect_domain(context.clone()),
            |domain| domain.intersect(context.clone()),
        )
    });

    binary!(intersect_params, Set, Self, |value, context| {
        check_named_alignment(value.space(), context.space());
        let value = value.align_params(context.space());
        let context = context.align_params_to(value.space());
        value.transform(
            |part| part.intersect_params(context.clone()),
            |domain| domain.intersect_params(context.clone()),
        )
    });

    binary!(gist, UnionSet, Self, |value, context| {
        if context.is_params() {
            return value.gist_params(context.as_set()?);
        }
        check_named_alignment(value.space(), context.parameter_space());
        let value = value.align_params(context.parameter_space());
        let context = context.align_params(value.space());
        value.transform(
            |part| part.gist(context.clone()),
            |domain| {
                if domain.is_params() {
                    domain.gist_params(context.clone().params()?)
                } else {
                    domain.gist(context.clone())
                }
            },
        )
    });

    binary!(gist_params, Set, Self, |value, context| {
        check_named_alignment(value.space(), context.space());
        let value = value.align_params(context.space());
        let context = context.align_params_to(value.space());
        value.transform(
            |part| part.gist_params(context.clone()),
            |domain| domain.gist_params(context.clone()),
        )
    });

    unary!(neg, Self, |value| { value.transform(UnionPwAff::neg, Ok) });

    scalar_operation!(scale_val, |value, scale| {
        assert!(scale.is_finite(), "scale factor must be rational");
        value.transform(|part| part.scale_val(&scale), Ok)
    });

    scalar_operation!(scale_down_val, |value, scale| {
        assert!(
            scale.is_finite() && scale.is_positive(),
            "scale divisor must be positive and rational"
        );
        value.transform(|part| part.scale_down_val(&scale), Ok)
    });

    fn combine(
        self,
        other: Self,
        union: bool,
        f: impl Fn(UnionPwAff, UnionPwAff) -> LimitResult<UnionPwAff>,
    ) -> LimitResult<Self> {
        check_named_alignment(self.space(), other.space());
        let left = self.align_params(other.space());
        let right = other.align_params(left.space());
        assert!(
            left.space() == right.space(),
            "multi-union affine spaces differ"
        );
        let (space, left, domain) = left.core.into_parts();
        let (_, right, other) = right.core.into_parts();
        let domain = domain
            .zip(other)
            .map(|(a, b)| {
                if !union {
                    return a.intersect(b);
                }
                for dom in [&a, &b] {
                    if dom.is_params() && dom.clone().as_set()?.plain_is_universe() {
                        return Ok(dom.clone());
                    }
                }
                assert!(
                    a.is_params() == b.is_params(),
                    "cannot union concrete and parameter-only domains"
                );
                a.union(b)
            })
            .transpose()?;
        let items = left
            .into_iter()
            .zip(right)
            .map(|(l, r)| f(l, r))
            .collect::<LimitResult<_>>()?;
        Ok(Self::new(set_space(&space), items, domain))
    }

    binary!(add, Self, Self, |left, right| {
        left.combine(right, false, UnionPwAff::add)
    });
    binary!(sub, Self, Self, |left, right| {
        left.combine(right, false, UnionPwAff::sub)
    });
    binary!(union_add, Self, Self, |left, right| {
        left.combine(right, true, UnionPwAff::union_add)
    });

    binary!(
        pullback_union_pw_multi_aff,
        UnionPwMultiAff,
        Self,
        |value, mapping| {
            check_named_alignment(value.space(), mapping.parameter_space());
            let value = value.align_params(mapping.parameter_space());
            let mapping = mapping.align_params(value.space());
            value.transform(
                |part| part.pullback_union_pw_multi_aff(mapping.clone()),
                |domain| {
                    if domain.is_params() {
                        domain.intersect_params(mapping.domain()?.params()?)
                    } else {
                        domain.preimage_union_pw_multi_aff(mapping.clone())
                    }
                },
            )
        }
    );

    unary!(zero_union_set, UnionSet, |value| {
        if let Some(domain) = value.explicit_domain() {
            return Ok(domain.clone());
        }
        let mut components = value.iter();
        let zero = components.next().expect("nonzero arity").zero_union_set()?;
        components.try_fold(zero, |domain, part| {
            domain.intersect(part.zero_union_set()?)
        })
    });
}

macro_rules! union_graph {
    ($result:ty, $name:ident, $value:ty, $body:expr) => {
        impl $result {
            /// Construct a union expression graph.
            ///
            /// # Errors
            ///
            /// Returns an error if the context is aborted or its operation quota is exceeded.
            #[track_caller]
            /// # Panics
            /// Panics if the expression space is incompatible with the target.
            pub fn $name(value: $value) -> LimitResult<Self> {
                value.ctx().check_tick()?;
                $body(value)
            }
        }
    };
}

union_graph!(
    UnionMap,
    from_union_pw_aff,
    UnionPwAff,
    |value: UnionPwAff| {
        value.entries().try_fold(
            UnionMap::empty(value.parameter_space().clone()),
            |result, part| Ok(result.add_map(Map::from_pw_aff(part)?)),
        )
    }
);

union_graph!(
    UnionMap,
    from_union_pw_multi_aff,
    UnionPwMultiAff,
    |value: UnionPwMultiAff| {
        value.entries().try_fold(
            UnionMap::empty(value.parameter_space().clone()),
            |result, part| Ok(result.add_map(Map::from_pw_multi_aff(part)?)),
        )
    }
);

union_graph!(
    UnionSet,
    from_union_pw_multi_aff,
    UnionPwMultiAff,
    |value: UnionPwMultiAff| {
        value.entries().try_fold(
            UnionSet::empty(value.parameter_space().clone()),
            |result, part| Ok(result.add_set(Set::from_pw_multi_aff(part)?)),
        )
    }
);

union_graph!(
    UnionMap,
    from_multi_union_pw_aff,
    MultiUnionPwAff,
    |value: MultiUnionPwAff| {
        assert!(
            !value.explicit_domain().is_some_and(UnionSet::is_params),
            "zero-dimensional expression has no concrete domain"
        );
        UnionMap::from_union_pw_multi_aff(UnionPwMultiAff::from_multi_union_pw_aff(value)?)
    }
);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Equal,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl Order {
    fn compare(self, domain: Set, left: &MultiAff, right: &MultiAff) -> LimitResult<Set> {
        let mut result = Set::empty(domain.set_space());
        let mut prefix = domain;
        let strict = match self {
            Self::Less | Self::LessEqual => Some(ScalarOrder::Less),
            Self::Greater | Self::GreaterEqual => Some(ScalarOrder::Greater),
            Self::Equal => None,
        };
        for (a, b) in left.iter().zip(right.iter()) {
            prefix.ctx().check_tick()?;
            if let Some(strict) = strict {
                let before = strict.select(prefix.clone(), a.clone(), b.clone())?;
                result = result.union(before)?;
            }
            prefix = ScalarOrder::Equal.select(prefix, a.clone(), b.clone())?;
        }
        if self.allows_equality() {
            result.union(prefix)
        } else {
            Ok(result)
        }
    }

    fn allows_equality(self) -> bool {
        matches!(self, Self::Equal | Self::LessEqual | Self::GreaterEqual)
    }
}

impl UnionMap {
    fn order_at(self, value: MultiUnionPwAff, order: Order) -> LimitResult<Self> {
        check_named_alignment(self.parameter_space(), value.space());
        let relation = self.align_params(value.space());
        let value = value.align_params(relation.parameter_space());
        let mut result = Self::empty(relation.parameter_space().clone());
        if let Some(domain) = value.explicit_domain() {
            if !order.allows_equality() {
                return Ok(result);
            }
            if domain.is_params() {
                return relation.intersect_params(domain.clone().as_set()?);
            }
            return relation
                .intersect_domain(domain.clone())?
                .intersect_range(domain.clone());
        }
        for member in relation.entries() {
            relation.ctx().check_tick()?;
            let space = member.map_space();
            let domain = space.clone().domain();
            let range = space.clone().range();
            let wrapped = space.wrap();
            let a = projection(wrapped.clone(), domain.clone(), 0);
            let b = projection(
                wrapped.clone(),
                range.clone(),
                domain.as_space().dim(SpaceDim::Set).unwrap_or(0),
            );
            let left = PwMultiAff::from_multi_pw_aff(value.extract_on(domain.as_space())?)?
                .pullback_multi_aff(a)?;
            let right = PwMultiAff::from_multi_pw_aff(value.extract_on(range.as_space())?)?
                .pullback_multi_aff(b)?;
            let mut selected = Set::empty(wrapped);
            for (a, left) in left.pieces() {
                for (b, right) in right.pieces() {
                    relation.ctx().check_tick()?;
                    let common = a.clone().intersect(b)?;
                    selected = selected.union(order.compare(common, &left, &right)?)?;
                }
            }
            result = result.add_map(member.intersect(selected.unwrap())?);
        }
        Ok(result)
    }

    binary!(
        eq_at_multi_union_pw_aff,
        MultiUnionPwAff,
        Self,
        |map, value| { map.order_at(value, Order::Equal) }
    );
    binary!(
        lex_lt_at_multi_union_pw_aff,
        MultiUnionPwAff,
        Self,
        |map, value| { map.order_at(value, Order::Less) }
    );
    binary!(
        lex_le_at_multi_union_pw_aff,
        MultiUnionPwAff,
        Self,
        |map, value| { map.order_at(value, Order::LessEqual) }
    );
    binary!(
        lex_gt_at_multi_union_pw_aff,
        MultiUnionPwAff,
        Self,
        |map, value| { map.order_at(value, Order::Greater) }
    );
    binary!(
        lex_ge_at_multi_union_pw_aff,
        MultiUnionPwAff,
        Self,
        |map, value| { map.order_at(value, Order::GreaterEqual) }
    );
}
