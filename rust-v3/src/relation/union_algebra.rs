//! Algebra on collections of relations indexed by tuple space.

use super::{Map, RelationCore, Set, Space, SpaceTuple, UnionCore};
use crate::math::simplify;
use crate::math::subtract::{operation, predicate};
use crate::relation::check_named_alignment;
use crate::{
    BasicMap, BasicSet, LocalSpace, MapDim, MultiUnionPwAff, MultiVal, Point, SetSpace, SpaceDim,
    UnionMap, UnionPwMultiAff, UnionSet,
};
use crate::{IslError, IslResult, MapSpace, MultiAff, MultiPwAff, PwMultiAff};
use std::collections::BTreeMap;
use std::rc::Rc;

fn invalid(message: &str) -> IslError {
    IslError::Invalid(message.into())
}

fn reset_shape(mut core: Rc<UnionCore>, space: Space) -> IslResult<Rc<UnionCore>> {
    let inner = UnionCore::make_mut(&mut core);
    for part in &mut inner.disjuncts {
        space.ctx().check_tick()?;
        RelationCore::replace_space(part, space.clone());
    }
    inner.space = space;
    inner.clear_normalized();
    Ok(core)
}

impl BasicSet {
    pub(crate) fn try_unwrap(self) -> IslResult<BasicMap> {
        self.ctx().check_tick()?;
        if !self.space().is_wrapping() {
            return Err(invalid("expected a wrapped basic set"));
        }
        let space = self.space().clone().unwrap();
        let mut core = self.into_core();
        RelationCore::replace_space(&mut core, space);
        Ok(BasicMap::from_core(core))
    }
}

impl Set {
    operation!(unwrap, try_unwrap, Map);

    /// Interpret a wrapped set as a relation.
    ///
    /// # Errors
    ///
    /// Returns an error for a non-wrapped set or interruption.
    pub fn try_unwrap(self) -> IslResult<Map> {
        self.ctx().check_tick()?;
        if !self.space().is_wrapping() {
            return Err(invalid("expected a wrapped set"));
        }
        let space = self
            .space()
            .clone()
            .try_into_set()
            .map_err(|_| invalid("expected a set space"))?
            .unwrap()
            .into_space();
        reset_shape(self.core, space).map(Map::from_core)
    }
}

impl Map {
    operation!(wrap, try_wrap, Set);

    /// Treat the pairs of this relation as a wrapped set.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the conversion.
    pub fn try_wrap(self) -> IslResult<Set> {
        self.ctx().check_tick()?;
        let space = self.map_space().wrap().into_space();
        reset_shape(self.core, space).map(Set::from_core)
    }
}

fn involves(core: &UnionCore, side: SpaceTuple) -> IslResult<bool> {
    for part in &core.disjuncts {
        let data = part.data();
        let layout = data.layout();
        let (first, width) = match side {
            SpaceTuple::In => (1 + layout.parameters, layout.inputs),
            SpaceTuple::Set | SpaceTuple::Out => {
                (1 + layout.parameters + layout.inputs, layout.outputs)
            }
        };
        for (rows, offset) in [(&data.eq, 0), (&data.ineq, 0), (&data.div, 1)] {
            for i in 0..rows.rows() {
                core.space.ctx().check_tick()?;
                if crate::math::seq::any_non_zero(
                    &rows.row(i)[first + offset..first + offset + width],
                ) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

macro_rules! multi_pw_preimage {
    ($ty:ty, $name:ident, $fallible:ident, $tuple:expr, $aff:ident, $pw:ident) => {
        impl $ty {
            operation!($name, $fallible, Self, value: impl std::borrow::Borrow<MultiPwAff>);
            /// Compute the preimage under a multi-piecewise affine mapping.
            ///
            /// # Errors
            ///
            /// Returns an error for incompatible spaces or interruption.
            ///
            /// # Panics
            ///
            /// Panics if the contexts differ.
            pub fn $fallible(self, value: impl std::borrow::Borrow<MultiPwAff>) -> IslResult<Self> {
            let value = value.borrow().clone();
                self.ctx().assert_same(value.ctx());
                self.ctx().check_tick()?;
                if value.explicit_domain().is_none_or(Set::plain_is_universe) && !involves(&self.core, $tuple)? {
                    return self.$aff(MultiAff::zero(value.space().clone()));
                }
                self.$pw(PwMultiAff::try_from_multi_pw_aff(value)?)
            }
        }
    };
}

multi_pw_preimage!(
    Set,
    preimage_multi_pw_aff,
    try_preimage_multi_pw_aff,
    SpaceTuple::Set,
    try_preimage_multi_aff,
    try_preimage_pw_multi_aff
);
multi_pw_preimage!(
    Map,
    preimage_domain_multi_pw_aff,
    try_preimage_domain_multi_pw_aff,
    SpaceTuple::In,
    try_preimage_domain_multi_aff,
    try_preimage_domain_pw_multi_aff
);
multi_pw_preimage!(
    Map,
    preimage_range_multi_pw_aff,
    try_preimage_range_multi_pw_aff,
    SpaceTuple::Out,
    try_preimage_range_multi_aff,
    try_preimage_range_pw_multi_aff
);

fn set_space(space: &Space) -> SetSpace {
    SetSpace::try_from_space(space.clone()).expect("set space")
}

fn map_space(space: &Space) -> MapSpace {
    MapSpace::try_from_space(space.clone()).expect("map space")
}

fn equal_side(left: &Space, a: SpaceTuple, right: &Space, b: SpaceTuple) -> bool {
    left.tuple_is_equal(a, right, b)
}

macro_rules! unary {
    ($name:ident, $fallible:ident, $result:ty, |$this:ident| $body:block) => {
        operation!($name, $fallible, $result);

        #[doc = concat!("Compute `", stringify!($name), "` on this union.")]
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        pub fn $fallible(self) -> IslResult<$result> {
            self.ctx().check_tick()?;
            let $this = self;
            $body
        }
    };
}

macro_rules! binary {
    ($name:ident, $fallible:ident, $arg:ty, $result:ty, |$this:ident, $other:ident| $body:block) => {
        operation!($name, $fallible, $result, other: impl std::borrow::Borrow<$arg>);

        #[doc = concat!("Compute `", stringify!($name), "` using the supplied operand.")]
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn $fallible(self, other: impl std::borrow::Borrow<$arg>) -> IslResult<$result> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            self.ctx().check_tick()?;
            let $this = self;
            let $other = other;
            $body
        }
    };
}

macro_rules! common {
    ($member:ty, $basic:ty, $space:ty, $checked:ident, $from:ident, $from_basic:ident, $add:ident, $find:ident, $isa:ident, $as:ident, $try_as:ident, $size:ident) => {
        /// Construct a union containing the supplied member.
        #[must_use]
        pub fn $from(member: $member) -> Self {
            Self::empty(member.space().clone().params()).$add(member)
        }

        /// Construct a union containing the supplied basic relation.
        #[must_use]
        pub fn $from_basic(member: $basic) -> Self {
            Self::$from(<$member>::$from_basic(member))
        }

        /// Return the number of tuple spaces in the union.
        #[must_use]
        pub fn $size(&self) -> usize {
            self.len()
        }

        /// Whether the union has exactly one member.
        #[must_use]
        pub fn $isa(&self) -> bool {
            self.len() == 1
        }

        /// Find the member with the given tuples.
        ///
        /// # Panics
        ///
        /// Panics if the space belongs to a different context.
        #[must_use]
        pub fn $find(&self, space: $space) -> $member {
            self.ctx().assert_same(space.ctx());
            self.lookup(space.as_space()).unwrap_or_else(|| <$member>::empty(space))
        }

        /// Whether the union contains a member with the given tuples.
        ///
        /// # Panics
        ///
        /// Panics if the space belongs to a different context.
        #[must_use]
        pub fn contains(&self, space: &Space) -> bool {
            self.ctx().assert_same(space.ctx());
            self.lookup(space).is_some()
        }

        unary!($as, $try_as, $member, |union| {
            if !union.$isa() {
                return Err(invalid("union needs exactly one tuple space"));
            }
            Ok(union.entries().next().expect("single member"))
        });

        fn align_pair(self, other: Self) -> IslResult<(Self, Self)> {
            check_named_alignment(self.parameter_space(), other.parameter_space())?;
            let left = self.align_params(other.parameter_space());
            let right = other.align_params(left.parameter_space());
            Ok((left, right))
        }

        fn map_members(self, mut f: impl FnMut($member) -> IslResult<$member>) -> IslResult<Self> {
            let mut result = Self::empty(self.parameter_space().clone());
            for member in self.entries() {
                self.ctx().check_tick()?;
                result = result.$add(f(member)?);
            }
            Ok(result)
        }

        fn match_members(self, other: Self, retain_absent: bool, mut f: impl FnMut($member, $member) -> IslResult<$member>) -> IslResult<Self> {
            let (left, right) = self.align_pair(other)?;
            let mut result = Self::empty(left.parameter_space().clone());
            for member in left.entries() {
                left.ctx().check_tick()?;
                if let Some(other) = right.lookup(member.space()) {
                    result = result.$add(f(member, other)?);
                } else if retain_absent {
                    result = result.$add(member);
                }
            }
            Ok(result)
        }

        unary!(universe, try_universe, Self, |union| {
            union.map_members(|member| Ok(<$member>::universe($checked(member.space()))))
        });

        unary!(params, try_params, Set, |union| {
            let mut result = Set::empty(set_space(union.parameter_space()));
            for member in union.entries() {
                result = result.try_union(member.try_params()?)?;
            }
            Ok(result)
        });

        binary!(union, try_union, Self, Self, |left, right| {
            let (mut left, right) = left.align_pair(right)?;
            for member in right.entries() {
                left.ctx().check_tick()?;
                left = left.$add(member);
            }
            Ok(left)
        });

        binary!(subtract, try_subtract, Self, Self, |left, right| {
            left.match_members(right, true, <$member>::try_subtract)
        });

        binary!(intersect_params, try_intersect_params, Set, Self, |union, context| {
            check_named_alignment(union.parameter_space(), context.space())?;
            union.align_params(context.space()).map_members(|member| member.try_intersect_params(context.clone()))
        });

        binary!(gist_params, try_gist_params, Set, Self, |union, context| {
            check_named_alignment(union.parameter_space(), context.space())?;
            union.align_params(context.space()).map_members(|member| member.try_gist_params(context.clone()))
        });

        binary!(plain_gist, try_plain_gist, Self, Self, |left, right| {
            left.match_members(right, false, <$member>::try_plain_gist)
        });

        unary!(coalesce, try_coalesce, Self, |union| {
            union.map_members(<$member>::try_coalesce)
        });
        unary!(detect_equalities, try_detect_equalities, Self, |union| {
            union.map_members(<$member>::try_detect_equalities)
        });
        unary!(affine_hull, try_affine_hull, Self, |union| {
            union.map_members(|member| member.try_affine_hull().map(<$member>::$from_basic))
        });
        unary!(simple_hull, try_simple_hull, Self, |union| {
            union.map_members(|member| member.try_simple_hull().map(<$member>::$from_basic))
        });
        unary!(plain_unshifted_simple_hull, try_plain_unshifted_simple_hull, Self, |union| {
            union.map_members(|member| member.try_plain_unshifted_simple_hull().map(<$member>::$from_basic))
        });
        unary!(remove_redundancies, try_remove_redundancies, Self, |union| {
            union.map_members(<$member>::try_remove_redundancies)
        });
        unary!(compute_divs, try_compute_divs, Self, |union| {
            union.map_members(<$member>::try_compute_divs)
        });
        unary!(lexmin, try_lexmin, Self, |union| { union.map_members(<$member>::try_lexmin) });
        unary!(lexmax, try_lexmax, Self, |union| { union.map_members(<$member>::try_lexmax) });

        unary!(project_out_all_params, try_project_out_all_params, Self, |union| {
            let mut result = Self::empty(union.ctx().params_space(0));
            for member in union.entries() {
                result = result.$add(member.try_project_out_all_params()?);
            }
            Ok(result)
        });

        unary!(drop_unused_params, try_drop_unused_params, Self, |union| {
            let mut relevant = vec![false; union.parameter_space().n_param()];
            for member in union.entries() {
                mark_params(&member.core, &mut relevant)?;
            }
            let mut result = union;
            for (i, used) in relevant.into_iter().enumerate().rev() {
                result.ctx().check_tick()?;
                if !used {
                    result = result.drop_params(i..i + 1);
                }
            }
            Ok(result)
        });

        unary!(remove_divs, try_remove_divs, Self, |union| {
            union.map_members(|member| remove_divisions(member.core).map(<$member>::from_core))
        });

        unary!(sample, try_sample, $basic, |union| {
            let mut result = <$basic>::from_core(crate::cow::new(RelationCore::empty(LocalSpace::from(union.parameter_space().clone()))));
            for member in union.entries() {
                result = member.try_sample()?;
                if !result.plain_is_empty() {
                    break;
                }
            }
            Ok(result)
        });

        predicate!(is_subset, try_is_subset, other: &Self);
        predicate!(is_strict_subset, try_is_strict_subset, other: &Self);
        predicate!(is_equal, try_is_equal, other: &Self);
        predicate!(is_disjoint, try_is_disjoint, other: &Self);
        predicate!(is_disjoint_from, try_is_disjoint_from, other: &Self);

        /// Test inclusion in the other union.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_subset(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            self.ctx().check_tick()?;
            let (left, right) = self.clone().align_pair(other.clone())?;
            for member in left.entries() {
                let included = match right.lookup(member.space()) {
                    Some(other) => member.try_is_subset(&other)?,
                    None => member.try_is_empty()?,
                };
                if !included {
                    return Ok(false);
                }
            }
            Ok(true)
        }

        /// Test proper inclusion in the other union.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_strict_subset(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            Ok(self.try_is_subset(other)? && !other.try_is_subset(self)?)
        }

        /// Test semantic equality.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            Ok(self.try_is_subset(other)? && other.try_is_subset(self)?)
        }

        /// Test whether the unions are disjoint.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_disjoint(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            self.try_is_disjoint_from(other)
        }

        /// Test whether the unions are disjoint.
        ///
        /// # Errors
        ///
        /// Returns an error if the computation fails or is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_disjoint_from(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            self.ctx().check_tick()?;
            let (left, right) = self.clone().align_pair(other.clone())?;
            for member in left.entries() {
                self.ctx().check_tick()?;
                if let Some(other) = right.lookup(member.space())
                    && !member.try_is_disjoint_from(&other)?
                {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    };
}

fn mark_params(core: &UnionCore, used: &mut [bool]) -> IslResult<()> {
    for member in &core.disjuncts {
        let data = member.data();
        for (rows, offset) in [(&data.eq, 1), (&data.ineq, 1), (&data.div, 2)] {
            for i in 0..rows.rows() {
                core.space.ctx().check_tick()?;
                for (flag, coefficient) in used.iter_mut().zip(&rows.row(i)[offset..]) {
                    *flag |= !coefficient.is_zero();
                }
            }
        }
    }
    Ok(())
}

pub(super) fn remove_divisions(mut core: Rc<UnionCore>) -> IslResult<Rc<UnionCore>> {
    let ctx = core.space.ctx().clone();
    UnionCore::for_each_basic(&mut core, |part| {
        RelationCore::run_pass(part, &ctx, simplify::remove_divs)
    })?;
    let core_mut = UnionCore::make_mut(&mut core);
    core_mut.invalidate_after_disjunct_change();
    Ok(core)
}

impl BasicSet {
    pub(crate) fn try_remove_divs(mut self) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        RelationCore::run_pass(&mut self.core, &ctx, simplify::remove_divs)?;
        Ok(self)
    }
}

impl Set {
    pub(crate) fn try_remove_divs(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        remove_divisions(self.core).map(Self::from_core)
    }
}

impl Map {
    pub(crate) fn try_remove_divs(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        remove_divisions(self.core).map(Self::from_core)
    }

    pub(crate) fn try_zip(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        if !self.space().can_zip() {
            return Err(invalid("map cannot be zipped"));
        }
        let space = self.map_space();
        let domain = space.clone().domain().unwrap();
        let range = space.clone().range().unwrap();
        let a = domain.as_space().dim(SpaceDim::In).unwrap_or(0);
        let b = domain.as_space().dim(SpaceDim::Out).unwrap_or(0);
        let c = range.as_space().dim(SpaceDim::In).unwrap_or(0);
        permute_blocks(self, space.zip().into_space(), a, b, c)
    }
}

impl Set {
    /// Extract the only member of a union set.
    ///
    /// # Errors
    ///
    /// Returns an error if the union has zero or multiple tuple spaces.
    pub fn try_from_union_set(union: UnionSet) -> IslResult<Self> {
        union.try_as_set()
    }
}

impl Map {
    /// Extract the only member of a union map.
    ///
    /// # Errors
    ///
    /// Returns an error if the union has zero or multiple tuple spaces.
    pub fn try_from_union_map(union: UnionMap) -> IslResult<Self> {
        union.try_as_map()
    }
}

macro_rules! pairs {
    ($name:ident, $fallible:ident, $result:ty, $add:ident, $member:ty, $method:ident, $filter:expr) => {
        binary!($name, $fallible, Self, $result, |left, right| {
            let (left, right) = left.align_pair(right)?;
            let mut result = <$result>::empty(left.parameter_space().clone());
            for l in left.entries() {
                for r in right.entries() {
                    left.ctx().check_tick()?;
                    if $filter(l.space(), r.space()) {
                        result = result.$add(<$member>::$method(l.clone(), r)?);
                    }
                }
            }
            Ok(result)
        });
    };
}

macro_rules! lift_member {
    ($name:ident, $fallible:ident, $result:ty, $add:ident, $op:expr, $filter:expr) => {
        unary!($name, $fallible, $result, |union| {
            let mut result = <$result>::empty(union.parameter_space().clone());
            for member in union.entries() {
                union.ctx().check_tick()?;
                if $filter(member.space()) {
                    result = result.$add($op(member)?);
                }
            }
            Ok(result)
        });
    };
}

macro_rules! preimage {
    ($name:ident, $fallible:ident, $member:ty, $mapping:ident, $add:ident, $side:expr) => {
        binary!($name, $fallible, UnionPwMultiAff, Self, |union, mapping| {
            check_named_alignment(union.parameter_space(), mapping.parameter_space())?;
            let union = union.align_params(mapping.parameter_space());
            let mapping = mapping.align_params(union.parameter_space());
            let mut result = Self::empty(union.parameter_space().clone());
            for member in union.entries() {
                for entry in mapping.entries() {
                    union.ctx().check_tick()?;
                    if equal_side(
                        member.space(),
                        $side,
                        entry.space(),
                        crate::aff::multi_result_tuple(entry.space()),
                    ) {
                        result = result.$add(<$member>::$mapping(member.clone(), entry)?);
                    }
                }
            }
            Ok(result)
        });
    };
}

impl UnionMap {
    operation!(
        as_union_pw_multi_aff,
        try_as_union_pw_multi_aff,
        UnionPwMultiAff
    );
    operation!(
        as_multi_union_pw_aff,
        try_as_multi_union_pw_aff,
        MultiUnionPwAff
    );

    /// Extract a union piecewise affine mapping.
    ///
    /// # Errors
    ///
    /// Returns an error for a multi-valued relation or interruption.
    pub fn try_as_union_pw_multi_aff(self) -> IslResult<UnionPwMultiAff> {
        UnionPwMultiAff::try_from_union_map(self)
    }

    /// Extract coordinate functions with a common result tuple.
    ///
    /// # Errors
    ///
    /// Returns an error for an empty or multi-valued union, inconsistent ranges, or interruption.
    pub fn try_as_multi_union_pw_aff(self) -> IslResult<MultiUnionPwAff> {
        MultiUnionPwAff::try_from_union_map(self)
    }
}

impl UnionSet {
    operation!(
        identity_union_pw_multi_aff,
        try_identity_union_pw_multi_aff,
        UnionPwMultiAff
    );

    /// Construct the identity function restricted to each member set.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation is interrupted.
    pub fn try_identity_union_pw_multi_aff(self) -> IslResult<UnionPwMultiAff> {
        self.ctx().check_tick()?;
        let mut result = UnionPwMultiAff::empty(self.parameter_space().clone());
        for set in self.entries() {
            self.ctx().check_tick()?;
            let proper = set.set_space();
            if !proper.is_proper_set() {
                return Err(invalid("not a proper set space"));
            }
            let identity = MultiAff::try_identity_on_domain(proper)?;
            result = result.try_add_pw_multi_aff(PwMultiAff::try_from_piece(set, identity)?)?;
        }
        Ok(result)
    }
}

impl UnionSet {
    common!(
        Set,
        BasicSet,
        SetSpace,
        set_space,
        from_set,
        from_basic_set,
        add_set,
        extract_set,
        isa_set,
        as_set,
        try_as_set,
        n_set
    );

    /// Whether the union consists of one parameter domain.
    #[must_use]
    pub fn is_params(&self) -> bool {
        self.len() == 1
            && self
                .entries()
                .next()
                .is_some_and(|set| set.space().is_params())
    }

    /// Construct the union containing the given point.
    ///
    /// # Panics
    ///
    /// Panics if point construction fails or is interrupted.
    #[must_use]
    pub fn from_point(point: Point) -> Self {
        Self::try_from_point(point).expect("cannot construct point set")
    }

    /// Construct the union containing the given point.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "conversion consumes the public point handle"
    )]
    pub fn try_from_point(point: Point) -> IslResult<Self> {
        let space = point.space().clone();
        let ctx = space.ctx();
        ctx.check_tick()?;
        let Some((denominator, coordinates)) = point.rational_coordinates() else {
            return Ok(Self::empty(space.params()));
        };
        let sample = std::iter::once(denominator)
            .chain(coordinates)
            .cloned()
            .collect();
        let mut data = crate::math::sample::basic_set_from_vec(sample);
        data.update_layout(super::layout_for_space(&space, 0));
        Ok(Self::from_basic_set(BasicSet::from_core(
            RelationCore::from_data(space, data),
        )))
    }

    binary!(intersect, try_intersect, Self, Self, |left, right| {
        if right.is_params() {
            return left.try_intersect_params(right.try_as_set()?);
        }
        if left.is_params() {
            return right.try_intersect_params(left.try_as_set()?);
        }
        left.match_members(right, false, Set::try_intersect)
    });

    binary!(gist, try_gist, Self, Self, |left, right| {
        if right.is_params() {
            return left.try_gist_params(right.try_as_set()?);
        }
        left.match_members(right, false, Set::try_gist)
    });

    pairs!(
        product,
        try_product,
        Self,
        add_set,
        Set,
        try_product,
        |_, _| true
    );
    pairs!(
        lex_lt_union_set,
        try_lex_lt_union_set,
        UnionMap,
        add_map,
        Set,
        try_lex_lt_set,
        Space::has_equal_tuples
    );
    pairs!(
        lex_le_union_set,
        try_lex_le_union_set,
        UnionMap,
        add_map,
        Set,
        try_lex_le_set,
        Space::has_equal_tuples
    );
    pairs!(
        lex_gt_union_set,
        try_lex_gt_union_set,
        UnionMap,
        add_map,
        Set,
        try_lex_gt_set,
        Space::has_equal_tuples
    );
    pairs!(
        lex_ge_union_set,
        try_lex_ge_union_set,
        UnionMap,
        add_map,
        Set,
        try_lex_ge_set,
        Space::has_equal_tuples
    );

    unary!(sample_point, try_sample_point, Point, |union| {
        union.try_sample()?.try_sample_point()
    });
    unary!(lift, try_lift, Self, |union| {
        union.map_members(Set::try_lift)
    });
    lift_member!(
        unwrap,
        try_unwrap,
        UnionMap,
        add_map,
        Set::try_unwrap,
        Space::is_wrapping
    );
    lift_member!(
        identity,
        try_identity,
        UnionMap,
        add_map,
        |set: Set| {
            let map = Map::try_from_multi_aff(MultiAff::try_identity_on_domain(set.set_space())?)?;
            map.try_intersect_domain(set)
        },
        Space::is_proper_set
    );

    binary!(apply, try_apply, UnionMap, Self, |set, map| {
        check_named_alignment(set.parameter_space(), map.parameter_space())?;
        let set = set.align_params(map.parameter_space());
        let map = map.align_params(set.parameter_space());
        let mut result = Self::empty(set.parameter_space().clone());
        for domain in set.entries() {
            for entry in map.entries() {
                set.ctx().check_tick()?;
                if equal_side(
                    domain.space(),
                    SpaceTuple::Set,
                    entry.space(),
                    SpaceTuple::In,
                ) {
                    result = result.add_set(domain.clone().try_apply(entry)?);
                }
            }
        }
        Ok(result)
    });

    binary!(
        preimage_multi_aff,
        try_preimage_multi_aff,
        MultiAff,
        Self,
        |set, mapping| {
            set.try_preimage_union_pw_multi_aff(UnionPwMultiAff::try_from_pw_multi_aff(
                PwMultiAff::from_multi_aff(mapping),
            )?)
        }
    );

    binary!(
        preimage_pw_multi_aff,
        try_preimage_pw_multi_aff,
        PwMultiAff,
        Self,
        |set, mapping| {
            set.try_preimage_union_pw_multi_aff(UnionPwMultiAff::try_from_pw_multi_aff(mapping)?)
        }
    );

    preimage!(
        preimage_union_pw_multi_aff,
        try_preimage_union_pw_multi_aff,
        Set,
        try_preimage_pw_multi_aff,
        add_set,
        SpaceTuple::Set
    );

    fn opt_union_aff(&self, value: &MultiUnionPwAff, maximize: bool) -> IslResult<MultiVal> {
        let restricted = value.clone().try_intersect_domain(self.clone())?;
        if maximize {
            restricted.try_max_multi_val()
        } else {
            restricted.try_min_multi_val()
        }
    }

    /// Minimize every coordinate of an expression over this union set.
    ///
    /// # Panics
    ///
    /// Panics if contexts differ or optimization fails or is interrupted.
    #[must_use]
    pub fn min_multi_union_pw_aff(&self, value: &MultiUnionPwAff) -> MultiVal {
        self.try_min_multi_union_pw_aff(value)
            .expect("union minimum failed")
    }

    /// Minimize every coordinate of an expression over this union set.
    ///
    /// # Errors
    ///
    /// Returns an error if optimization fails or is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_min_multi_union_pw_aff(&self, value: &MultiUnionPwAff) -> IslResult<MultiVal> {
        self.ctx().assert_same(value.ctx());
        self.opt_union_aff(value, false)
    }

    /// Maximize every coordinate of an expression over this union set.
    ///
    /// # Panics
    ///
    /// Panics if contexts differ or optimization fails or is interrupted.
    #[must_use]
    pub fn max_multi_union_pw_aff(&self, value: &MultiUnionPwAff) -> MultiVal {
        self.try_max_multi_union_pw_aff(value)
            .expect("union maximum failed")
    }

    /// Maximize every coordinate of an expression over this union set.
    ///
    /// # Errors
    ///
    /// Returns an error if optimization fails or is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_max_multi_union_pw_aff(&self, value: &MultiUnionPwAff) -> IslResult<MultiVal> {
        self.ctx().assert_same(value.ctx());
        self.opt_union_aff(value, true)
    }
}

fn same_domain(a: &Space, b: &Space) -> bool {
    equal_side(a, SpaceTuple::In, b, SpaceTuple::In)
}

fn same_range(a: &Space, b: &Space) -> bool {
    equal_side(a, SpaceTuple::Out, b, SpaceTuple::Out)
}

fn diagonal(space: &Space) -> bool {
    equal_side(space, SpaceTuple::In, space, SpaceTuple::Out)
}

macro_rules! map_shape {
    ($name:ident, $fallible:ident, $filter:ident, $space:ident) => {
        lift_member!(
            $name,
            $fallible,
            Self,
            add_map,
            |map: Map| {
                let space = map.map_space().$space().into_space();
                reset_shape(map.core, space).map(Map::from_core)
            },
            Space::$filter
        );
    };
}

#[derive(Clone, Copy)]
enum SideOp {
    Intersect,
    Subtract,
    Gist,
}

impl UnionMap {
    common!(
        Map,
        BasicMap,
        MapSpace,
        map_space,
        from_map,
        from_basic_map,
        add_map,
        extract_map,
        isa_map,
        as_map,
        try_as_map,
        n_map
    );

    /// Use the sets as domains of maps into zero-dimensional ranges.
    #[must_use]
    ///
    /// # Panics
    ///
    /// Panics if conversion fails or is interrupted.
    pub fn from_domain(set: impl std::borrow::Borrow<UnionSet>) -> Self {
        Self::try_from_domain(set).expect("cannot use sets as domains")
    }

    /// Use the sets as domains of maps into zero-dimensional ranges.
    ///
    /// # Errors
    ///
    /// Returns an error if conversion is interrupted.
    pub fn try_from_domain(set: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
        let set = set.borrow().clone();
        Self::from_side(set, SpaceTuple::In)
    }

    /// Use the sets as ranges of maps from zero-dimensional domains.
    ///
    /// # Panics
    ///
    /// Panics if conversion fails or is interrupted.
    #[must_use]
    pub fn from_range(set: UnionSet) -> Self {
        Self::try_from_range(set).expect("cannot use sets as ranges")
    }

    /// Use the sets as ranges of maps from zero-dimensional domains.
    ///
    /// # Errors
    ///
    /// Returns an error if conversion is interrupted.
    pub fn try_from_range(set: UnionSet) -> IslResult<Self> {
        Self::from_side(set, SpaceTuple::Out)
    }

    #[expect(
        clippy::needless_pass_by_value,
        reason = "conversion consumes the public handle"
    )]
    fn from_side(set: UnionSet, side: SpaceTuple) -> IslResult<Self> {
        set.ctx().check_tick()?;
        let mut result = Self::empty(set.parameter_space().clone());
        for member in set.entries() {
            let space = if member.space().is_params() {
                SetSpace::set_from_params(member.space().clone()).into_space()
            } else {
                member.space().clone()
            }
            .into_range_map_raw();
            let space = if side == SpaceTuple::In {
                space.reverse()
            } else {
                space
            };
            result = result.add_map(Map::from_core(reset_shape(member.core, space)?));
        }
        Ok(result)
    }

    /// Construct the Cartesian relation for each pair of sets.
    ///
    /// # Panics
    ///
    /// Panics if the computation fails, contexts differ, or the context interrupts it.
    #[must_use]
    pub fn from_domain_and_range(
        domain: impl std::borrow::Borrow<UnionSet>,
        range: impl std::borrow::Borrow<UnionSet>,
    ) -> Self {
        let domain = domain.borrow().clone();
        Self::try_from_domain_and_range(domain, range).expect("cannot construct union relation")
    }

    /// Construct the Cartesian relation for each pair of sets.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_from_domain_and_range(
        domain: impl std::borrow::Borrow<UnionSet>,
        range: impl std::borrow::Borrow<UnionSet>,
    ) -> IslResult<Self> {
        let domain = domain.borrow().clone();
        let range = range.borrow().clone();
        domain.ctx().assert_same(range.ctx());
        domain.ctx().check_tick()?;
        Self::try_from_domain(domain)?.try_apply_range(Self::try_from_range(range)?)
    }

    binary!(intersect, try_intersect, Self, Self, |left, right| {
        left.match_members(right, false, Map::try_intersect)
    });

    binary!(gist, try_gist, Self, Self, |left, right| {
        left.match_members(right, false, Map::try_gist)
    });

    pairs!(
        product,
        try_product,
        Self,
        add_map,
        Map,
        try_product,
        |_, _| true
    );
    pairs!(
        domain_product,
        try_domain_product,
        Self,
        add_map,
        Map,
        try_domain_product,
        same_range
    );
    pairs!(
        range_product,
        try_range_product,
        Self,
        add_map,
        Map,
        try_range_product,
        same_domain
    );
    pairs!(
        flat_domain_product,
        try_flat_domain_product,
        Self,
        add_map,
        Map,
        try_flat_domain_product,
        same_range
    );
    pairs!(
        flat_range_product,
        try_flat_range_product,
        Self,
        add_map,
        Map,
        try_flat_range_product,
        same_domain
    );
    pairs!(
        apply_range,
        try_apply_range,
        Self,
        add_map,
        Map,
        try_apply_range,
        |a, b| equal_side(a, SpaceTuple::Out, b, SpaceTuple::In)
    );
    pairs!(
        apply_domain,
        try_apply_domain,
        Self,
        add_map,
        Map,
        try_apply_domain,
        same_domain
    );

    pairs!(
        lex_lt_union_map,
        try_lex_lt_union_map,
        Self,
        add_map,
        Map,
        try_lex_lt_map,
        same_range
    );
    pairs!(
        lex_le_union_map,
        try_lex_le_union_map,
        Self,
        add_map,
        Map,
        try_lex_le_map,
        same_range
    );
    pairs!(
        lex_gt_union_map,
        try_lex_gt_union_map,
        Self,
        add_map,
        Map,
        try_lex_gt_map,
        same_range
    );
    pairs!(
        lex_ge_union_map,
        try_lex_ge_union_map,
        Self,
        add_map,
        Map,
        try_lex_ge_map,
        same_range
    );

    unary!(domain, try_domain, UnionSet, |union| {
        let mut result = UnionSet::empty(union.parameter_space().clone());
        for member in union.entries() {
            union.ctx().check_tick()?;
            result = result.try_add_normalized_set(member.try_domain()?)?;
        }
        Ok(result)
    });
    lift_member!(range, try_range, UnionSet, add_set, Map::try_range, |_| {
        true
    });
    lift_member!(
        domain_map,
        try_domain_map,
        Self,
        add_map,
        Map::try_domain_map,
        |_| true
    );
    lift_member!(
        range_map,
        try_range_map,
        Self,
        add_map,
        Map::try_range_map,
        |_| true
    );
    lift_member!(
        deltas,
        try_deltas,
        UnionSet,
        add_set,
        Map::try_deltas,
        diagonal
    );
    lift_member!(
        deltas_map,
        try_deltas_map,
        Self,
        add_map,
        Map::try_deltas_map,
        diagonal
    );
    lift_member!(wrap, try_wrap, UnionSet, add_set, Map::try_wrap, |_| true);
    lift_member!(
        domain_factor_domain,
        try_domain_factor_domain,
        Self,
        add_map,
        Map::try_domain_factor_domain,
        Space::domain_is_wrapping
    );
    lift_member!(
        domain_factor_range,
        try_domain_factor_range,
        Self,
        add_map,
        Map::try_domain_factor_range,
        Space::domain_is_wrapping
    );
    lift_member!(
        range_factor_domain,
        try_range_factor_domain,
        Self,
        add_map,
        Map::try_range_factor_domain,
        Space::range_is_wrapping
    );
    lift_member!(
        range_factor_range,
        try_range_factor_range,
        Self,
        add_map,
        Map::try_range_factor_range,
        Space::range_is_wrapping
    );
    lift_member!(
        factor_domain,
        try_factor_domain,
        Self,
        add_map,
        Map::try_factor_domain,
        Space::is_product
    );
    lift_member!(
        factor_range,
        try_factor_range,
        Self,
        add_map,
        Map::try_factor_range,
        Space::is_product
    );

    unary!(reverse, try_reverse, Self, |union| {
        union.map_members(Map::try_reverse_for_predicate)
    });

    lift_member!(
        domain_reverse,
        try_domain_reverse,
        Self,
        add_map,
        |map| mirror_wrapped(map, SpaceTuple::In),
        Space::domain_is_wrapping
    );
    lift_member!(
        range_reverse,
        try_range_reverse,
        Self,
        add_map,
        |map| mirror_wrapped(map, SpaceTuple::Out),
        Space::range_is_wrapping
    );

    map_shape!(curry, try_curry, can_curry, curry);
    map_shape!(uncurry, try_uncurry, can_uncurry, uncurry);
    map_shape!(range_curry, try_range_curry, can_range_curry, range_curry);

    lift_member!(zip, try_zip, Self, add_map, Map::try_zip, Space::can_zip);

    fn side_op(self, context: UnionSet, side: SpaceTuple, op: SideOp) -> IslResult<Self> {
        check_named_alignment(self.parameter_space(), context.parameter_space())?;
        let map = self.align_params(context.parameter_space());
        let context = context.align_params(map.parameter_space());
        let mut result = Self::empty(map.parameter_space().clone());
        for member in map.entries() {
            map.ctx().check_tick()?;
            let space = if side == SpaceTuple::In {
                member.space().clone().domain_raw()
            } else {
                member.space().clone().range_raw()
            };
            let part = context.lookup(&space);
            result = match (op, part) {
                (SideOp::Subtract, None) => result.add_map(member),
                (_, None) => result,
                (SideOp::Intersect, Some(set)) if side == SpaceTuple::In => {
                    result.add_map(member.try_intersect_domain(set)?)
                }
                (SideOp::Intersect, Some(set)) => result.add_map(member.try_intersect_range(set)?),
                (SideOp::Gist, Some(set)) if side == SpaceTuple::In => {
                    result.add_map(member.try_gist_domain(set)?)
                }
                (SideOp::Gist, Some(set)) => result.add_map(member.try_gist_range(set)?),
                (SideOp::Subtract, Some(set)) if side == SpaceTuple::In => {
                    result.add_map(member.try_subtract_domain(set)?)
                }
                (SideOp::Subtract, Some(set)) => result.add_map(member.try_subtract_range(set)?),
            };
        }
        Ok(result)
    }

    binary!(
        intersect_domain,
        try_intersect_domain,
        UnionSet,
        Self,
        |map, domain| {
            if domain.is_params() {
                map.try_intersect_params(domain.try_as_set()?)
            } else {
                map.side_op(domain, SpaceTuple::In, SideOp::Intersect)
            }
        }
    );

    binary!(
        intersect_range,
        try_intersect_range,
        UnionSet,
        Self,
        |map, range| { map.side_op(range, SpaceTuple::Out, SideOp::Intersect) }
    );

    binary!(
        subtract_domain,
        try_subtract_domain,
        UnionSet,
        Self,
        |map, domain| { map.side_op(domain, SpaceTuple::In, SideOp::Subtract) }
    );

    binary!(
        subtract_range,
        try_subtract_range,
        UnionSet,
        Self,
        |map, range| { map.side_op(range, SpaceTuple::Out, SideOp::Subtract) }
    );

    binary!(
        gist_domain,
        try_gist_domain,
        UnionSet,
        Self,
        |map, domain| {
            if domain.is_params() {
                map.try_gist_params(domain.try_as_set()?)
            } else {
                map.side_op(domain, SpaceTuple::In, SideOp::Gist)
            }
        }
    );

    binary!(gist_range, try_gist_range, UnionSet, Self, |map, range| {
        map.side_op(range, SpaceTuple::Out, SideOp::Gist)
    });

    fn intersect_side_space(self, space: &Space, side: SpaceTuple) -> IslResult<Self> {
        let mut result = Self::empty(self.parameter_space().clone());
        for member in self.entries() {
            self.ctx().check_tick()?;
            if equal_side(member.space(), side, space, SpaceTuple::Set) {
                result = result.add_map(member);
            }
        }
        Ok(result)
    }

    binary!(
        intersect_domain_space,
        try_intersect_domain_space,
        Space,
        Self,
        |map, domain| { map.intersect_side_space(&domain, SpaceTuple::In) }
    );

    binary!(
        intersect_range_space,
        try_intersect_range_space,
        Space,
        Self,
        |map, range| { map.intersect_side_space(&range, SpaceTuple::Out) }
    );

    binary!(
        preimage_domain_multi_aff,
        try_preimage_domain_multi_aff,
        MultiAff,
        Self,
        |map, mapping| {
            map.try_preimage_domain_union_pw_multi_aff(UnionPwMultiAff::try_from_pw_multi_aff(
                PwMultiAff::from_multi_aff(mapping),
            )?)
        }
    );

    binary!(
        preimage_range_multi_aff,
        try_preimage_range_multi_aff,
        MultiAff,
        Self,
        |map, mapping| {
            map.try_preimage_range_union_pw_multi_aff(UnionPwMultiAff::try_from_pw_multi_aff(
                PwMultiAff::from_multi_aff(mapping),
            )?)
        }
    );

    binary!(
        preimage_domain_pw_multi_aff,
        try_preimage_domain_pw_multi_aff,
        PwMultiAff,
        Self,
        |map, mapping| {
            map.try_preimage_domain_union_pw_multi_aff(UnionPwMultiAff::try_from_pw_multi_aff(
                mapping,
            )?)
        }
    );

    binary!(
        preimage_range_pw_multi_aff,
        try_preimage_range_pw_multi_aff,
        PwMultiAff,
        Self,
        |map, mapping| {
            map.try_preimage_range_union_pw_multi_aff(UnionPwMultiAff::try_from_pw_multi_aff(
                mapping,
            )?)
        }
    );

    binary!(
        preimage_domain_multi_pw_aff,
        try_preimage_domain_multi_pw_aff,
        MultiPwAff,
        Self,
        |map, mapping| {
            check_named_alignment(map.parameter_space(), mapping.space())?;
            let map = map.align_params(mapping.space());
            let mapping = mapping.align_params(map.parameter_space());
            let mut result = Self::empty(map.parameter_space().clone());
            for entry in map.entries() {
                map.ctx().check_tick()?;
                if equal_side(
                    entry.space(),
                    SpaceTuple::In,
                    mapping.space(),
                    crate::aff::multi_result_tuple(mapping.space()),
                ) {
                    result =
                        result.add_map(entry.try_preimage_domain_multi_pw_aff(mapping.clone())?);
                }
            }
            Ok(result)
        }
    );

    preimage!(
        preimage_domain_union_pw_multi_aff,
        try_preimage_domain_union_pw_multi_aff,
        Map,
        try_preimage_domain_pw_multi_aff,
        add_map,
        SpaceTuple::In
    );
    preimage!(
        preimage_range_union_pw_multi_aff,
        try_preimage_range_union_pw_multi_aff,
        Map,
        try_preimage_range_pw_multi_aff,
        add_map,
        SpaceTuple::Out
    );

    predicate!(is_single_valued, try_is_single_valued);
    predicate!(is_injective, try_is_injective);
    predicate!(is_bijective, try_is_bijective);
    predicate!(is_identity, try_is_identity);

    /// Test whether each input has at most one output across all tuple spaces.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_is_single_valued(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        let mut entries = self.entries();
        if let Some(first) = entries.next()
            && entries.next().is_none()
        {
            return first.try_is_single_valued();
        }
        self.clone()
            .try_reverse()?
            .try_apply_range(self.clone())?
            .try_is_identity()
    }

    /// Check injectivity by inspecting member equalities and fixed range coordinates.
    #[must_use]
    pub fn plain_is_injective(&self) -> bool {
        let mut ranges: Vec<Vec<Map>> = Vec::new();
        for entry in self.entries() {
            if !entry.plain_is_injective() {
                return false;
            }
            if let Some(group) = ranges
                .iter_mut()
                .find(|group| same_range(group[0].space(), entry.space()))
            {
                group.push(entry);
            } else {
                ranges.push(vec![entry]);
            }
        }
        ranges
            .into_iter()
            .all(|group| distinct_fixed_ranges(group, 0))
    }

    /// Test whether each output has at most one input across all tuple spaces.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_is_injective(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        if self.plain_is_injective() {
            return Ok(true);
        }
        self.clone().try_reverse()?.try_is_single_valued()
    }

    /// Test whether the union is single-valued and injective.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_is_bijective(&self) -> IslResult<bool> {
        Ok(self.try_is_single_valued()? && self.try_is_injective()?)
    }

    /// Test whether every pair belongs to a diagonal relation.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_is_identity(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        for map in self.entries() {
            let identity = if diagonal(map.space()) {
                map.try_is_identity()?
            } else {
                map.try_is_empty()?
            };
            if !identity {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn distinct_fixed_ranges(maps: Vec<Map>, first: usize) -> bool {
    if maps.len() <= 1 {
        return true;
    }
    let dimensions = maps[0].space().dim(SpaceDim::Out).unwrap_or(0);
    for coordinate in first..dimensions {
        let values: Vec<_> = maps
            .iter()
            .map(|map| map.plain_val_if_fixed(MapDim::Out, coordinate))
            .collect();
        if values.iter().any(crate::Val::is_nan) {
            continue;
        }
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (map, value) in maps.into_iter().zip(values) {
            groups.entry(value.into_integer()).or_default().push(map);
        }
        return groups
            .into_values()
            .all(|maps| distinct_fixed_ranges(maps, coordinate + 1));
    }
    false
}

fn mirror_wrapped(map: Map, side: SpaceTuple) -> IslResult<Map> {
    let space = map.map_space();
    let left = side == SpaceTuple::In;
    let tuple = if left {
        space.clone().domain()
    } else {
        space.clone().range()
    }
    .unwrap();
    let a = tuple.as_space().dim(SpaceDim::In).unwrap_or(0);
    let b = tuple.as_space().dim(SpaceDim::Out).unwrap_or(0);
    let start = if left {
        0
    } else {
        space.as_space().dim(SpaceDim::In).unwrap_or(0)
    };
    let result = if left {
        space.domain_reverse()
    } else {
        space.range_reverse()
    };
    permute_blocks(map, result.into_space(), start, a, b)
}

fn permute_blocks(map: Map, space: Space, first: usize, a: usize, b: usize) -> IslResult<Map> {
    let ctx = map.ctx().clone();
    let mut core = map.core;
    let position = 1 + core.space.n_param() + first;
    UnionCore::for_each_basic(&mut core, |part| {
        RelationCore::run_pass(part, &ctx, |data, tick| {
            data.move_columns(position, position + a, b);
            data.clear_flags(super::BasicMapFlags::COORDINATE_FACTS);
            *data.sample.get_mut() = None;
            simplify::gauss(data, &mut *tick)?;
            simplify::finalize(data, tick)
        })
    })?;
    reset_shape(core, space).map(Map::from_core)
}
