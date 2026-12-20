mod algebra;

use crate::math::subtract::{operation, predicate, pw_aff_graph, pw_multi_graph};
use crate::relation::check_named_alignment;
use crate::{IslError, LocalSpace, MapDim, SetDim};

use crate::aff::{
    domains_match, expression_domain_space, multi_result_dim, multi_result_tuple, parameters_match,
    scalar_expression_space,
};
use crate::relation::integer::val_opt;
use crate::space::{TupleKey, normalize_range};
use crate::template::multi::{
    MultiCore, MultiDomainElement, MultiElement, MultiExplicitDomain, MultiLocalExplicitDomain,
    multi_local_domain_methods, multi_metadata_methods, multi_methods,
};
use crate::template::pw::{
    PwCore, PwDimValue, ScalarPwMeta, impl_pw_value, pw_dim_methods, pw_methods, scalar_pw_methods,
};
use crate::template::union::{
    UnionGroupEntry, UnionMergeEntry, UnionMultiCore, UnionSingleCore, impl_union_entry,
    union_methods,
};
use crate::{
    Aff, IslResult, Map, MapSpace, MultiAff, MultiVal, Set, SetSpace, Space, SpaceDim, SpaceTuple,
    Val,
};
use core::fmt;
use core::ops::RangeBounds;

/// A scalar affine expression defined piecewise over an ordered set partition.
#[derive(Clone)]
pub struct PwAff {
    core: PwCore<Aff, ScalarPwMeta>,
}

impl PwAff {
    pw_methods!();

    scalar_pw_methods!();

    pw_dim_methods!();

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
            core: PwCore::empty(space, ScalarPwMeta { domain_space }),
        }
    }

    /// # Panics
    ///
    /// Panics if the affine domain is not set-shaped.
    #[must_use]
    pub fn from_aff(value: Aff) -> Self {
        let checked = SetSpace::try_from_space(value.local_space().space().clone())
            .expect("affine domain must be set-shaped");
        let domain = Set::universe(checked);
        let space = SetSpace::try_from_space(value.local_space().space().clone())
            .expect("affine domain must be set-shaped");
        Self::empty(space).add_piece(domain, value)
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, Aff)> + '_ {
        self.core.pieces()
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(self, domain: Set, value: Aff) -> Self {
        Self {
            core: self.core.add_piece(domain, value),
        }
    }

    pub(crate) fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }

    pub(crate) fn into_pieces(self) -> impl Iterator<Item = (Set, Aff)> {
        self.core
            .into_pieces()
            .into_iter()
            .map(|piece| (piece.domain, piece.value))
    }

    fn reset_domain_space(&mut self, space: &Space) {
        self.core
            .reset_scalar_domain_space(space, Aff::reset_domain_space);
    }
}

impl fmt::Debug for PwAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwAff")
            .field("space", self.space())
            .field("piece_count", &self.len())
            .finish_non_exhaustive()
    }
}

/// A tuple-valued affine expression defined piecewise over one domain space.
#[derive(Clone)]
pub struct PwMultiAff {
    core: PwCore<MultiAff>,
}

impl PwMultiAff {
    pw_methods!();

    pw_dim_methods!();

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
            core: PwCore::empty(space, ()),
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

    /// Compatibility accessor for zero-output expressions. The set is computed
    /// from the pieces and is returned as an owned handle.
    #[must_use]
    pub fn explicit_domain(&self) -> Option<Set> {
        (self.space().tuple_dim(multi_result_tuple(self.space())) == Some(0)).then(|| self.domain())
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, MultiAff)> + '_ {
        self.core.pieces()
    }

    pub(crate) fn into_pieces(self) -> impl Iterator<Item = (Set, MultiAff)> {
        self.core
            .into_pieces()
            .into_iter()
            .map(|piece| (piece.domain, piece.value))
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(self, domain: Set, value: MultiAff) -> Self {
        Self {
            core: self.core.add_piece(domain, value),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_id<'name>(self, id: impl crate::IntoIdArg<'name>) -> Self {
        Self {
            core: self.core.set_range_tuple_id(id),
        }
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
        self.core.transform_range(
            |space| {
                let dimension = multi_result_dim(space);
                space.drop_dims_mut(dimension, position, count);
            },
            |value| value.drop_range_dims_mut(position, count),
        );
        self
    }
}

impl fmt::Debug for PwMultiAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwMultiAff")
            .field("space", self.space())
            .field("piece_count", &self.len())
            .finish_non_exhaustive()
    }
}

/// A tuple of scalar piecewise-affine expressions sharing one domain.
#[derive(Clone)]
pub struct MultiPwAff {
    core: MultiCore<PwAff, Option<Set>>,
}

impl MultiPwAff {
    multi_methods!();

    multi_local_domain_methods!();

    multi_metadata_methods!();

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
            core: MultiCore::from_parts(runtime, elements, explicit_domain),
        }
    }

    #[must_use]
    pub fn explicit_domain(&self) -> Option<&Set> {
        self.core.explicit_domain().as_ref()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the element tuple.
    pub fn at(&self, position: usize) -> PwAff {
        self.core
            .get_cloned(position)
            .expect("multi-piecewise-affine position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = PwAff> + '_ {
        self.core.iter_cloned()
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }
}

impl fmt::Debug for MultiPwAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiPwAff")
            .field("space", self.space())
            .field("element_count", &self.len())
            .field("has_explicit_domain", &self.explicit_domain().is_some())
            .finish_non_exhaustive()
    }
}

macro_rules! semantic_union_empty {
    () => {
        /// Test whether every member relation is empty.
        ///
        /// # Panics
        ///
        /// Panics if feasibility testing fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn is_empty(&self) -> bool {
            self.try_is_empty().expect("emptiness test failed")
        }

        /// Test whether every member relation is empty.
        ///
        /// # Errors
        ///
        /// Returns an error if feasibility testing fails or is interrupted.
        pub fn try_is_empty(&self) -> crate::IslResult<bool> {
            self.ctx().check_tick()?;
            for entry in self.entries() {
                if !entry.try_is_empty()? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    };
}

/// A heterogeneous collection with at most one set per parameter-insensitive tuple key.
#[derive(Clone)]
pub struct UnionSet {
    core: UnionSingleCore<Set>,
}

impl UnionSet {
    union_methods!(Set, plain_is_empty);
    semantic_union_empty!();

    pub(crate) fn lookup(&self, space: &Space) -> Option<Set> {
        self.core.entry_at_space(space)
    }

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
            core: UnionSingleCore::empty((), parameter_space),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn add_set(self, set: Set) -> Self {
        Self {
            core: self.core.insert_merging(set),
        }
    }

    pub(crate) fn try_add_normalized_set(self, set: Set) -> IslResult<Self> {
        let core = self.core.insert_with(set, |current, incoming| {
            *current = current.clone().try_union(incoming)?;
            Ok(())
        })?;
        Ok(Self { core })
    }

    fn reset_parameter_space(&mut self, model: &Space) {
        let params = model.clone().params();
        self.core.reset_parameter_space(params, |entry| {
            let mut space = entry.space().clone();
            space.replace_param_ids(model);
            entry.reset_equal_dim_space(space);
        });
    }
}

impl fmt::Debug for UnionSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionSet")
            .field("parameter_space", self.parameter_space())
            .field("entry_count", &self.len())
            .finish_non_exhaustive()
    }
}

/// A heterogeneous collection with at most one map per parameter-insensitive tuple key.
#[derive(Clone)]
pub struct UnionMap {
    core: UnionSingleCore<Map>,
}

impl UnionMap {
    union_methods!(Map, plain_is_empty);
    semantic_union_empty!();

    pub(crate) fn lookup(&self, space: &Space) -> Option<Map> {
        self.core.entry_at_space(space)
    }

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
            core: UnionSingleCore::empty((), parameter_space),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn add_map(self, map: crate::Map) -> Self {
        Self {
            core: self.core.insert_merging(map),
        }
    }
}

impl fmt::Debug for UnionMap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionMap")
            .field("parameter_space", self.parameter_space())
            .field("entry_count", &self.len())
            .finish_non_exhaustive()
    }
}

/// A scalar piecewise-affine expression over heterogeneous domain spaces.
#[derive(Clone)]
pub struct UnionPwAff {
    core: UnionSingleCore<PwAff>,
}

impl UnionPwAff {
    union_methods!(PwAff);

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
    pub fn add_pw_aff(self, value: PwAff) -> Self {
        self.try_add_pw_aff(value)
            .expect("cannot add piecewise affine entry")
    }

    /// Add a piecewise affine expression on a separate domain space.
    ///
    /// # Errors
    ///
    /// Returns an error on duplicate domains, incompatible parameters or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_add_pw_aff(self, value: PwAff) -> IslResult<Self> {
        self.ctx().assert_same(value.ctx());
        Ok(Self {
            core: self.core.try_insert_separate_space(value)?,
        })
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }

    fn reset_parameter_space(&mut self, model: &Space) {
        let params = model.clone().params();
        self.core.reset_parameter_space(params, |entry| {
            let mut domain = entry.domain_space().clone();
            domain.replace_param_ids(model);
            entry.reset_domain_space(&domain);
        });
    }
}

impl fmt::Debug for UnionPwAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwAff")
            .field("parameter_space", self.parameter_space())
            .field("entry_count", &self.len())
            .finish()
    }
}

/// Piecewise multi-affine expressions grouped first by domain and then by full expression space.
#[derive(Clone)]
pub struct UnionPwMultiAff {
    core: UnionMultiCore<PwMultiAff>,
}

impl UnionPwMultiAff {
    union_methods!(PwMultiAff);

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self {
            core: UnionMultiCore::empty(parameter_space),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts, domains overlap,
    /// or the operation fails or is interrupted.
    pub fn add_pw_multi_aff(self, value: PwMultiAff) -> Self {
        self.try_add_pw_multi_aff(value)
            .expect("cannot add piecewise multi-affine entry")
    }

    /// Add a piecewise multi-affine expression on a disjoint domain.
    ///
    /// # Errors
    ///
    /// Returns an error on overlapping domains, incompatible parameters or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_add_pw_multi_aff(self, value: PwMultiAff) -> IslResult<Self> {
        self.ctx().assert_same(value.ctx());
        Ok(Self {
            core: self.core.try_insert_merging(value)?,
        })
    }
}

impl fmt::Debug for UnionPwMultiAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwMultiAff")
            .field("parameter_space", self.parameter_space())
            .field("group_count", &self.core.group_count())
            .field("entry_count", &self.len())
            .finish()
    }
}

/// A tuple of union piecewise-affine expressions sharing a parameter space.
#[derive(Clone)]
pub struct MultiUnionPwAff {
    core: MultiCore<UnionPwAff, Option<UnionSet>>,
}

impl MultiUnionPwAff {
    multi_methods!();

    multi_metadata_methods!();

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
            core: MultiCore::from_parts(runtime, elements, explicit_domain),
        }
    }

    #[must_use]
    pub fn explicit_domain(&self) -> Option<&UnionSet> {
        self.core.explicit_domain().as_ref()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the element tuple.
    pub fn at(&self, position: usize) -> UnionPwAff {
        self.core
            .get_cloned(position)
            .expect("multi-union-affine position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = UnionPwAff> + '_ {
        self.core.iter_cloned()
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }
}

impl fmt::Debug for MultiUnionPwAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiUnionPwAff")
            .field("space", self.space())
            .field("element_count", &self.len())
            .field("has_explicit_domain", &self.explicit_domain().is_some())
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

impl_pw_value!(
    Aff,
    is_nan,
    fn validate_piece(&self, _: &Space, domain_space: Option<&Space>, domain: &Set) {
        let expected = domain_space.expect("scalar domain space");
        assert_eq!(
            expected,
            domain.space(),
            "piece domain has a different space"
        );
        assert_eq!(
            expected,
            self.local_space().space(),
            "piece value has a different domain"
        );
    }
);

impl PwDimValue for Aff {
    fn insert_domain_or_param_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        self.insert_dims_mut(dim, position, count);
    }
    fn drop_domain_or_param_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        self.drop_dims_mut(dim, position, count);
    }
    fn move_domain_and_param_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    ) {
        self.move_dims_mut(dst, dst_pos, src, src_pos, count);
    }
}

impl_pw_value!(
    MultiAff,
    involves_nan,
    fn reset_result_space(&mut self, space: &Space) {
        self.reset_result_space(space);
    },
    fn validate_piece(&self, space: &Space, _: Option<&Space>, domain: &Set) {
        assert!(
            domains_match(space, domain.space()),
            "piece domain does not match the expression domain"
        );
        assert_eq!(space, self.space(), "piece has a different result space");
    }
);

impl MultiElement for PwAff {
    const HAS_DOMAIN: bool = true;
    const RECORD_ITERATOR_ITEMS: bool = true;
    const RANGE_ERROR: &'static str = "multi-piecewise-affine value must have a range tuple";

    fn involves_nan(&self) -> bool {
        self.involves_nan()
    }
    fn plain_is_equal(&self, other: &Self) -> bool {
        self.plain_is_equal(other)
    }

    fn align_params_to_mut(&mut self, model: &Space) {
        self.core.align_params_to_mut(model);
    }

    fn drop_params_mut(&mut self, position: usize, count: usize) {
        self.core.drop_dims_mut(SpaceDim::Param, position, count);
    }

    fn reset_domain_space(&mut self, space: &Space) {
        self.reset_domain_space(space);
    }
}

impl MultiDomainElement for PwAff {
    fn insert_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        self.core.insert_dims_mut(dim, position, count);
    }
    fn drop_domain_dims_mut(&mut self, position: usize, count: usize) {
        self.core.drop_dims_mut(SpaceDim::Set, position, count);
    }
    fn move_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    ) {
        self.core.move_dims_mut(dst, dst_pos, src, src_pos, count);
    }
}

impl MultiExplicitDomain for Option<Set> {
    fn init_zero_result_domain(space: &Space) -> Self {
        Some(set_universe_for_expression_domain(space))
    }
    fn explicit_domain_plain_is_equal(&self, other: &Self) -> bool {
        option_set_equal(self.as_ref(), other.as_ref())
    }
    fn align_params_to_mut(&mut self, model: &Space) {
        if let Some(domain) = self {
            domain.align_params_to_mut(model);
        }
    }
    fn drop_params_mut(&mut self, position: usize, count: usize) {
        if let Some(domain) = self {
            domain.drop_dims_mut(SpaceDim::Param, position, count);
        }
    }
    fn reset_domain_space(&mut self, space: &Space) {
        if let Some(domain) = self {
            domain.reset_equal_dim_space(space.clone());
        }
    }
}

impl MultiLocalExplicitDomain for Option<Set> {
    fn insert_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        if let Some(domain) = self {
            domain.insert_dims_mut(dim, position, count);
        }
    }
    fn drop_domain_dims_mut(&mut self, position: usize, count: usize) {
        if let Some(domain) = self {
            domain.drop_dims_mut(SpaceDim::Set, position, count);
        }
    }
    fn move_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    ) {
        if let Some(domain) = self {
            domain.move_dims_mut(dst, dst_pos, src, src_pos, count);
        }
    }
}

impl MultiElement for UnionPwAff {
    const HAS_DOMAIN: bool = true;
    const RECORD_ITERATOR_ITEMS: bool = true;
    const RANGE_ERROR: &'static str = "multi-union-affine result must be set-shaped";

    fn involves_nan(&self) -> bool {
        self.involves_nan()
    }
    fn plain_is_equal(&self, other: &Self) -> bool {
        self.plain_is_equal(other)
    }

    fn align_params_to_mut(&mut self, model: &Space) {
        self.core.align_params_to_mut(model);
    }

    fn drop_params_mut(&mut self, position: usize, count: usize) {
        self.core.drop_param_range_mut(position, count);
    }

    fn reset_domain_space(&mut self, space: &Space) {
        self.reset_parameter_space(space);
    }
}

impl MultiExplicitDomain for Option<UnionSet> {
    fn init_zero_result_domain(space: &Space) -> Self {
        let parameters = space.clone().params();
        let domain = Set::universe(
            SetSpace::try_from_space(parameters.clone()).expect("parameter set space"),
        );
        Some(UnionSet::empty(parameters).add_set(domain))
    }

    fn explicit_domain_plain_is_equal(&self, other: &Self) -> bool {
        match (self, other) {
            (None, None) => true,
            (Some(left), Some(right)) => left.plain_is_equal(right),
            _ => false,
        }
    }

    fn align_params_to_mut(&mut self, model: &Space) {
        if let Some(domain) = self.take() {
            *self = Some(domain.align_params(model));
        }
    }

    fn drop_params_mut(&mut self, position: usize, count: usize) {
        if let Some(domain) = self.take() {
            *self = Some(domain.drop_params(position..position + count));
        }
    }

    fn reset_domain_space(&mut self, space: &Space) {
        if let Some(domain) = self {
            domain.reset_parameter_space(space);
        }
    }
}

macro_rules! relation_union_entry {
    ($entry:ty) => {
        impl_union_entry!(
            $entry,
            space,
            align_params_to,
            plain_is_empty;
            fn drop_params(self, position: usize, count: usize) -> Self {
                self.remove_params(position..position + count)
            }
        );

        impl UnionMergeEntry for $entry {
            fn merge_same_space_mut(&mut self, other: Self) {
                self.append_same_space_mut(other);
            }
        }
    };
}

relation_union_entry!(Set);
relation_union_entry!(Map);

impl_union_entry!(
    PwAff,
    domain_space,
    align_params,
    fn involves_nan(&self) -> bool {
        self.involves_nan()
    },
    fn drop_params(self, position: usize, count: usize) -> Self {
        self.drop_params(position..position + count)
    }
);

impl_union_entry!(
    PwMultiAff,
    space,
    align_params,
    fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    },
    fn drop_params(self, position: usize, count: usize) -> Self {
        self.drop_params(position..position + count)
    }
);

// The structural merge is available internally for provably disjoint pieces.
impl UnionMergeEntry for PwAff {
    fn merge_same_space_mut(&mut self, other: Self) {
        self.core
            .try_union_add_same_space_mut(other.core)
            .expect("cannot merge piecewise affine entries");
    }
}

impl UnionGroupEntry for PwMultiAff {
    fn domain_key(&self) -> TupleKey {
        if self.space().is_map() {
            self.space().domain_tuple_key()
        } else {
            self.domain_space().tuple_key()
        }
    }
    fn domain_space(&self) -> Space {
        expression_domain_space(self.space())
    }
    fn try_domains_are_disjoint(&self, other: &Self) -> IslResult<bool> {
        self.core.try_domains_are_disjoint(&other.core)
    }

    fn try_merge_same_space_mut(&mut self, other: Self) -> IslResult<()> {
        self.core.try_union_add_same_space_mut(other.core)
    }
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

macro_rules! semantic_pw_methods {
    ($graph:ident, $empty:expr) => {
        predicate!(is_equal, try_is_equal, other: &Self);
        operation!(add_disjoint, try_add_disjoint, Self, other: Self);

        /// Test semantic equality of the piecewise expressions.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_equal(&self, other: &Self) -> IslResult<bool> {
            self.ctx().assert_same(other.ctx());
            let tick = &mut || self.ctx().check_tick();
            tick()?;
            if self.core.involves_nan() || other.core.involves_nan() {
                return Ok(false);
            }
            if self.plain_is_equal(other) {
                return Ok(true);
            }
            $graph(self.clone(), tick)?.try_is_equal(&$graph(other.clone(), tick)?)
        }

        /// Combine the pieces of two expressions on disjoint domains.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_add_disjoint(self, other: Self) -> IslResult<Self> {
            self.ctx().assert_same(other.ctx());
            let ctx = self.ctx().clone();
            ctx.check_tick()?;
            check_named_alignment(self.space(), other.space())?;
            let left = self.align_params(other.space());
            let right = other.align_params(left.space());
            if left.space() != right.space() {
                return Err(IslError::Invalid("piecewise expression spaces differ".into()));
            }
            let mut result = $empty(left.space().clone());
            for (domain, value) in left.into_pieces().chain(right.into_pieces()) {
                ctx.check_tick()?;
                result = result.add_piece(domain, value);
            }
            Ok(result)
        }
    };
}

impl PwAff {
    semantic_pw_methods!(pw_aff_graph, Self::empty_in_space);
}

impl PwMultiAff {
    semantic_pw_methods!(pw_multi_graph, |space| Self::empty_in_space(space, None));
    operation!(intersect_domain, try_intersect_domain, Self, domain: Set);
    operation!(pullback_multi_aff, try_pullback_multi_aff, Self, affine: MultiAff);
    operation!(substitute, try_substitute, Self, pos: usize, subs: &PwAff; subs);

    /// Restrict each piece to the intersection with the given domain.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_intersect_domain(self, domain: Set) -> IslResult<Self> {
        self.ctx().assert_same(domain.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        check_named_alignment(self.space(), domain.space())?;
        let value = self.align_params(domain.space());
        let domain = domain.align_params_to(value.space());
        if !domains_match(value.space(), domain.space()) && !domain.space().is_params() {
            return Err(IslError::Invalid(
                "piecewise expression domain space differs".into(),
            ));
        }
        let mut result = Self::empty_in_space(value.space().clone(), None);
        for (set, item) in value.pieces() {
            ctx.check_tick()?;
            let restricted = if domain.space().is_params() {
                set.try_intersect_params(domain.clone())?
            } else {
                set.try_intersect(domain.clone())?
            };
            if !restricted.try_is_empty()? {
                result = result.add_piece(restricted, item);
            }
        }
        Ok(result)
    }

    /// Project parameters or domain coordinates out of each piece.
    ///
    /// # Panics
    ///
    /// Panics for an invalid dimension range or if the operation fails.
    #[must_use]
    #[track_caller]
    pub fn project_out(self, dim: MapDim, first: usize, count: usize) -> Self {
        self.try_project_out(dim, first, count)
            .expect("piecewise projection failed")
    }

    /// Project parameters or domain coordinates out of each piece.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid dimension range or interruption.
    pub fn try_project_out(self, dim: MapDim, first: usize, count: usize) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let (map_dim, set_dim) = match dim {
            MapDim::Param => (SpaceDim::Param, SetDim::Param),
            MapDim::In => (SpaceDim::In, SetDim::Set),
            MapDim::Out => {
                return Err(IslError::Invalid(
                    "piecewise projection requires parameters or input dimensions".into(),
                ));
            }
        };
        let n = self.space().dim(map_dim).unwrap_or(0);
        if first > n || count > n - first {
            return Err(IslError::Invalid(
                "projection dimensions out of bounds".into(),
            ));
        }
        if count == 0 && !self.space().is_named_or_nested(map_dim) {
            return Ok(self);
        }
        let space = self.space().clone().drop_dims(map_dim, first, count);
        let mut result = Self::empty_in_space(space, None);
        for (domain, item) in self.pieces() {
            ctx.check_tick()?;
            let domain = domain.try_project_out(set_dim, first, count)?;
            let item = if dim == MapDim::Param {
                item.drop_params(first..first + count)
            } else {
                item.drop_domain_dims(first..first + count)
            };
            result = result.add_piece(domain, item);
        }
        Ok(result)
    }

    /// Compose the piecewise function with a multi-affine mapping.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid affine arguments or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_pullback_multi_aff(self, affine: MultiAff) -> IslResult<Self> {
        self.ctx().assert_same(affine.ctx());
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        check_named_alignment(self.space(), affine.space())?;
        let value = self.align_params(affine.space());
        let affine = affine.align_params(value.space()).align_divs();
        let space = expression_domain_space(value.space());
        if !space.tuple_is_equal(
            SpaceTuple::Set,
            affine.space(),
            multi_result_tuple(affine.space()),
        ) {
            return Err(IslError::Invalid("pullback tuples differ".into()));
        }
        let result_space = if affine.space().is_map() {
            affine.space().join_raw(value.space())
        } else {
            value.space().clone().range_raw()
        };
        let mut result = Self::empty_in_space(result_space.clone(), None);
        let mapping = Self::from_multi_aff(affine.clone());
        for (set, item) in value.pieces() {
            tick()?;
            let domain = set.try_preimage_pw_multi_aff(mapping.clone())?;
            let values = item
                .iter()
                .map(|item| crate::relation::algebra::pullback_aff(item, &affine, tick))
                .collect::<IslResult<_>>()?;
            result = result.add_piece(domain, MultiAff::new_in_space(result_space.clone(), values));
        }
        Ok(result)
    }

    /// Substitute a scalar piecewise affine expression for one input coordinate.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid affine arguments or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_substitute(self, pos: usize, subs: &PwAff) -> IslResult<Self> {
        self.ctx().assert_same(subs.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let space = expression_domain_space(self.space());
        let count = space.dim(SpaceDim::Set).unwrap_or(0);
        if space != *subs.domain_space() || pos >= count {
            return Err(IslError::Invalid(
                "substitution domain or input position differs".into(),
            ));
        }
        let checked = SetSpace::try_from_space(space.clone()).expect("substitution domain");
        let mut result = Self::empty_in_space(self.space().clone(), None);
        for (cell, item) in self.pieces() {
            ctx.check_tick()?;
            for (sub_domain, sub) in subs.pieces() {
                ctx.check_tick()?;
                let common = cell.clone().try_intersect(sub_domain)?;
                if common.plain_is_empty() {
                    continue;
                }
                if sub.local_space().n_div() != 0 && !item.is_empty() {
                    return Err(IslError::Unsupported(
                        "substitution with local divisions".into(),
                    ));
                }
                let mut values = Vec::with_capacity(count);
                for i in 0..count {
                    ctx.check_tick()?;
                    let value = if i == pos {
                        sub.clone()
                    } else {
                        let mut row = vec![crate::int::Int::zero(); 1 + space.total_dim()];
                        row[1 + space.n_param() + i] = crate::int::Int::one();
                        Aff::from_coefficients(
                            LocalSpace::from(space.clone()),
                            1,
                            crate::IntVec::from_ints(&ctx, row),
                        )
                    };
                    values.push(value);
                }
                let mapping = MultiAff::new(MapSpace::from_set(checked.clone()), values);
                let piece = Self::empty_in_space(self.space().clone(), None)
                    .add_piece(common, item.clone());
                result = result.try_add_disjoint(piece.try_pullback_multi_aff(mapping)?)?;
            }
        }
        Ok(result)
    }
}

impl MultiPwAff {
    predicate!(is_equal, try_is_equal, other: &Self);

    /// Test semantic equality of the component piecewise functions.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_is_equal(&self, other: &Self) -> IslResult<bool> {
        self.ctx().assert_same(other.ctx());
        let ctx = self.ctx();
        ctx.check_tick()?;
        if self.involves_nan() || other.involves_nan() {
            return Ok(false);
        }
        if !(self.space().has_equal_params(other.space())
            || self.space().has_named_params() && other.space().has_named_params())
        {
            return Ok(false);
        }
        let left = self.clone().align_params(other.space());
        let right = other.clone().align_params(left.space());
        if left.space() != right.space() {
            return Ok(false);
        }
        for (a, b) in left.iter().zip(right.iter()) {
            ctx.check_tick()?;
            if !a.try_is_equal(&b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cow::{
        iterator_items, outer_allocations, reset_iterator_items, reset_outer_allocations,
    };
    use crate::space::{reset_tuple_key_costs, tuple_key_costs, with_forced_tuple_key_collisions};
    use crate::test_support::assert_panics;
    use crate::{BasicSet, Constraint, Context, LocalSpace};
    use std::rc::Rc;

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
    fn multi_union_equality_aligns_parameters_and_checks_explicit_domains_and_nan() {
        Context::with(|ctx| {
            let params = |first, second| {
                ctx.params_space(2)
                    .set_dim_name(SpaceDim::Param, 0, first)
                    .set_dim_name(SpaceDim::Param, 1, second)
            };
            let pq = params("p", "q");
            let qp = params("q", "p");
            let make = |model: &Space, reverse, nan| {
                let part = |name| {
                    let domain = SetSpace::set_from_params(model.clone())
                        .into_space()
                        .insert_dims(SpaceDim::Set, 0, 1)
                        .set_tuple_name(SpaceTuple::Set, name);
                    let domain = LocalSpace::from(domain);
                    PwAff::from_aff(if nan {
                        Aff::nan_on_domain(domain)
                    } else {
                        let p = model.find_dim_by_name(SpaceDim::Param, "p").unwrap();
                        let mut coefficients = [0, 0, 0, 1];
                        coefficients[p + 1] = 2;
                        Aff::from_coefficients(domain, 1_i64, ctx.int_vec(coefficients))
                    })
                };
                let names = if reverse { ["B", "A"] } else { ["A", "B"] };
                let element = UnionPwAff::empty(model.clone())
                    .add_pw_aff(part(names[0]))
                    .add_pw_aff(part(names[1]));
                let space = SetSpace::set_from_params(model.clone())
                    .into_space()
                    .insert_dims(SpaceDim::Set, 0, 1);
                MultiUnionPwAff::new(set_space(space), vec![element], None)
            };
            let original = make(&pq, false, false);
            assert!(original.plain_is_equal(&make(&pq, true, false)));
            let aligned = original.clone().align_params(&qp);
            assert!(aligned.plain_is_equal(&make(&qp, true, false)));
            assert_eq!(aligned.at(0).parameter_space(), &qp);
            assert_eq!(original.at(0).parameter_space(), &pq);

            let zero = |model: &Space, present| {
                let space = SetSpace::set_from_params(model.clone());
                let mut explicit = UnionSet::empty(model.clone());
                if present {
                    explicit = explicit.add_set(Set::universe(space.clone()));
                }
                MultiUnionPwAff::new(space, Vec::new(), Some(explicit))
            };
            let zero_pq = zero(&pq, true);
            assert!(
                zero_pq
                    .clone()
                    .align_params(&qp)
                    .plain_is_equal(&zero(&qp, true))
            );
            assert!(!zero_pq.plain_is_equal(&zero(&pq, false)));

            let nan = make(&pq, false, true);
            assert!(nan.involves_nan());
            assert!(nan.at(0).plain_is_equal(&nan.at(0)));
            assert!(!nan.plain_is_equal(&nan.clone()));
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
                .drop_params(0..1);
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
            changed.core.remove_entry(0, 0);
            assert_eq!(changed.len(), 2);
            assert!(
                changed
                    .entries()
                    .next()
                    .unwrap()
                    .plain_is_equal(&multi_for("A", "Y", 1))
            );
            assert!(
                changed.plain_is_equal(
                    &UnionPwMultiAff::empty(ctx.params_space(0))
                        .add_pw_multi_aff(multi_for("A", "Y", 1))
                        .add_pw_multi_aff(multi_for("B", "Z", 0))
                )
            );
            changed.core.remove_entry(0, 0);
            assert_eq!(changed.len(), 1);
            assert!(
                changed
                    .entries()
                    .next()
                    .unwrap()
                    .plain_is_equal(&multi_for("B", "Z", 0))
            );
            // Merging at the moved group's key exercises the repaired index.
            let changed = changed.add_pw_multi_aff(multi_for("B", "Z", 1));
            assert_eq!(union.len(), 3);
            let changed = changed.add_pw_multi_aff(multi_for("A", "X", 0));
            assert_eq!(changed.len(), 2);
            assert!(
                changed.plain_is_equal(
                    &UnionPwMultiAff::empty(ctx.params_space(0))
                        .add_pw_multi_aff(multi_for("A", "X", 0))
                        .add_pw_multi_aff(multi_for("B", "Z", 0))
                        .add_pw_multi_aff(multi_for("B", "Z", 1))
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
            let merged_aff = UnionPwAff {
                core: union_aff.core.insert_merging(make_pw_aff(1)),
            };
            let merged_entry = merged_aff.entries().next().unwrap();
            assert_eq!(merged_aff.len(), 1);
            assert_eq!(merged_entry.len(), 2);
            assert!(merged_entry.is_disjoint());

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

macro_rules! expression_opt {
    ($name:ident, $fallible:ident, $result:ty, $maximize:literal, $doc:literal) => {
        #[doc = $doc]
        ///
        /// # Panics
        ///
        /// Panics if optimization fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(self) -> $result {
            self.$fallible()
                .expect("integer expression optimization failed")
        }

        #[doc = $doc]
        ///
        /// # Errors
        ///
        /// Returns an error for an unsupported objective or an interrupted computation.
        pub fn $fallible(self) -> IslResult<$result> {
            self.ctx().check_tick()?;
            self.integer_opt($maximize)
        }
    };
}

macro_rules! scalar_opt {
    () => {
        expression_opt!(
            min_val,
            try_min_val,
            Val,
            false,
            "Minimize the expression over its integer domain."
        );
        expression_opt!(
            max_val,
            try_max_val,
            Val,
            true,
            "Maximize the expression over its integer domain."
        );
    };
}

macro_rules! multi_opt {
    () => {
        expression_opt!(
            min_multi_val,
            try_min_multi_val,
            MultiVal,
            false,
            "Minimize each component over its integer domain."
        );
        expression_opt!(
            max_multi_val,
            try_max_multi_val,
            MultiVal,
            true,
            "Maximize each component over its integer domain."
        );
    };
}

impl PwAff {
    scalar_opt!();

    fn integer_opt(&self, maximize: bool) -> IslResult<Val> {
        self.integer_opt_on(maximize, None)
    }

    fn integer_opt_on(&self, maximize: bool, domain: Option<&Set>) -> IslResult<Val> {
        let mut optimum = self.ctx().val_nan();
        for (piece, objective) in self.pieces() {
            self.ctx().check_tick()?;
            let piece = if let Some(domain) = domain {
                piece.try_intersect(domain.clone())?
            } else {
                piece
            };
            optimum = val_opt(optimum, piece.integer_opt(&objective, maximize)?, maximize);
        }
        Ok(optimum)
    }
}

impl UnionPwAff {
    scalar_opt!();

    fn integer_opt(&self, maximize: bool) -> IslResult<Val> {
        let mut optimum = self.ctx().val_nan();
        for entry in self.entries() {
            optimum = val_opt(optimum, entry.integer_opt(maximize)?, maximize);
        }
        Ok(optimum)
    }
}

fn optimization_range(space: &Space) -> SetSpace {
    let range = if space.is_map() {
        space.clone().range_raw()
    } else {
        space.clone()
    };
    let parameters = range.n_param();
    range
        .drop_dims(SpaceDim::Param, 0, parameters)
        .try_into_set()
        .expect("expression range space")
}

impl PwMultiAff {
    multi_opt!();

    fn integer_opt(&self, maximize: bool) -> IslResult<MultiVal> {
        let n = self
            .space()
            .tuple_dim(multi_result_tuple(self.space()))
            .expect("result dimensions");
        let mut result = MultiVal::zero(optimization_range(self.space()));
        for i in 0..n {
            let mut optimum = self.ctx().val_nan();
            for (domain, objective) in self.pieces() {
                self.ctx().check_tick()?;
                optimum = val_opt(
                    optimum,
                    domain.integer_opt(objective.at(i), maximize)?,
                    maximize,
                );
            }
            result = result.set_at(i, optimum);
        }
        Ok(result)
    }
}

impl MultiPwAff {
    multi_opt!();

    fn integer_opt(&self, maximize: bool) -> IslResult<MultiVal> {
        let mut result = MultiVal::zero(optimization_range(self.space()));
        for (i, component) in self.iter().enumerate() {
            let optimum = component.integer_opt_on(maximize, self.explicit_domain())?;
            result = result.set_at(i, optimum);
        }
        Ok(result)
    }
}

impl MultiUnionPwAff {
    multi_opt!();

    fn integer_opt(&self, maximize: bool) -> IslResult<MultiVal> {
        let mut result = MultiVal::zero(
            self.space()
                .clone()
                .try_into_set()
                .expect("multi-union result space"),
        );
        for (i, component) in self.iter().enumerate() {
            result = result.set_at(i, component.integer_opt(maximize)?);
        }
        Ok(result)
    }
}

#[cfg(test)]
mod optimization_tests {
    use super::*;
    use crate::{BasicSet, Constraint, Context, IntVec, LocalSpace};

    #[test]
    fn parameter_domain_multi_optima_keep_the_result_tuple() {
        Context::with(|ctx| {
            let result = ctx
                .set_space(1, 1)
                .set_dim_name(SpaceDim::Param, 0, "p")
                .set_tuple_name(SpaceTuple::Set, "Result");
            let domain = result.clone().params();
            let local = LocalSpace::from(domain);
            let component = Aff::from_coefficients(local.clone(), 1, ctx.int_vec([2, 1]));
            let restricted = Set::from_basic_set(BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::inequality(local.clone(), ctx.int_vec([-1, 1])),
                    Constraint::inequality(local, ctx.int_vec([4, -1])),
                ],
            ));
            let scalar = PwAff::empty_in_space(result.clone())
                .add_piece(restricted.clone(), component.clone());
            let tuple = MultiAff::new_in_space(result.clone(), vec![component]);
            let piecewise =
                PwMultiAff::empty_in_space(result.clone(), None).add_piece(restricted, tuple);
            let components = MultiPwAff::new_in_space(result, vec![scalar], None);
            for optimum in [piecewise.min_multi_val(), components.min_multi_val()] {
                assert_eq!(optimum.at(0), ctx.val(3));
                assert_eq!(optimum.space().n_param(), 0);
                assert_eq!(optimum.space().tuple_name(SpaceTuple::Set), Some("Result"));
            }
        });
    }

    #[test]
    fn piecewise_optimization_keeps_latent_empty_domains_and_ignores_their_values() {
        Context::with(|ctx| {
            let space = SetSpace::anonymous(&ctx, 0, 2);
            let local = LocalSpace::from(space.as_space().clone());
            let empty = Set::from_basic_set(BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::inequality(local.clone(), ctx.int_vec([-1, 2, -2])),
                    Constraint::inequality(local.clone(), ctx.int_vec([1, -2, 2])),
                ],
            ));
            let aff = |value| {
                Aff::from_coefficients(
                    local.clone(),
                    1,
                    IntVec::from_ints(
                        &ctx,
                        vec![
                            crate::int::Int::from(value),
                            crate::int::Int::zero(),
                            crate::int::Int::zero(),
                        ],
                    ),
                )
            };
            let pw = PwAff::empty(space.clone())
                .add_piece(empty.clone(), aff(-10))
                .add_piece(Set::universe(space), aff(5));
            assert_eq!(pw.len(), 2);
            let union = UnionSet::empty(ctx.params_space(0)).add_set(empty);
            assert!(!union.plain_is_empty());
            assert!(union.is_empty());
            assert!(!union.plain_is_empty());
            assert_eq!(pw.min_val(), ctx.val(5));
        });
    }
}
