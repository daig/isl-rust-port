mod algebra;

use crate::int::Int;
use crate::local_space::{LocalSpaceDim, move_coefficients};
use crate::math::seq;
use crate::space::normalize_range;
use crate::storage::{CoeffCategory, IntVec, realign_values};
use crate::template::multi::{
    MultiCore, MultiDomainElement, MultiElement, MultiNoDomainElement, align_domainless_space,
    multi_local_domain_methods, multi_metadata_methods, multi_methods, multi_no_domain_methods,
    multi_range_methods, multi_result_len,
};
use crate::{Context, Id, IntoVal, LocalSpace, MapSpace, SetSpace, SpaceDim, SpaceTuple, Val};
use core::fmt;
use core::ops::{Add, Mul, Neg, RangeBounds, Sub};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ConstraintKind {
    Equality,
    Inequality,
}

#[derive(Clone)]
struct ConstraintInner {
    local_space: LocalSpace,
    kind: ConstraintKind,
    coefficients: Vec<Int>,
}

/// An affine equality or nonnegative inequality with integer coefficients.
#[derive(Clone)]
pub struct Constraint(Rc<ConstraintInner>);

impl Constraint {
    fn zero(local_space: LocalSpace, kind: ConstraintKind) -> Self {
        let coefficients = vec![Int::from(0); local_space.layout().constraint_width()];
        Self(crate::cow::new(ConstraintInner {
            local_space,
            kind,
            coefficients,
        }))
    }

    #[must_use]
    pub fn equality_zero(local_space: impl Into<LocalSpace>) -> Self {
        Self::zero(local_space.into(), ConstraintKind::Equality)
    }

    #[must_use]
    pub fn inequality_zero(local_space: impl Into<LocalSpace>) -> Self {
        Self::zero(local_space.into(), ConstraintKind::Inequality)
    }

    #[must_use]
    pub fn is_equality(&self) -> bool {
        self.kind() == ConstraintKind::Equality
    }

    #[must_use]
    pub fn is_inequality(&self) -> bool {
        self.kind() == ConstraintKind::Inequality
    }

    #[must_use]
    pub fn constant(&self) -> Val {
        Val::from_integer(self.ctx(), self.0.coefficients[0].clone())
    }

    #[track_caller]
    fn index(&self, dim: LocalSpaceDim, pos: usize) -> usize {
        let local = self.local_space();
        assert!(pos < local.dim(dim), "constraint dimension out of bounds");
        let category = match dim {
            LocalSpaceDim::Param => CoeffCategory::Param,
            LocalSpaceDim::In => CoeffCategory::In,
            LocalSpaceDim::Out | LocalSpaceDim::Set => CoeffCategory::Out,
            LocalSpaceDim::Div => CoeffCategory::Local,
        };
        local.layout().range(category, 1).start + pos
    }

    /// # Panics
    /// Panics for an invalid dimension or position.
    #[must_use]
    #[track_caller]
    pub fn coefficient(&self, dim: LocalSpaceDim, pos: usize) -> Val {
        Val::from_integer(
            self.ctx(),
            self.0.coefficients[self.index(dim, pos)].clone(),
        )
    }

    #[track_caller]
    fn with_entry(mut self, index: usize, value: impl IntoVal) -> Self {
        let integer = value.into_val(self.ctx()).into_storage_integer();
        crate::cow::make_mut(&mut self.0).coefficients[index] = integer;
        self
    }

    /// # Panics
    /// Panics unless the value is a finite integer in this context.
    #[must_use]
    #[track_caller]
    pub fn set_constant(self, value: impl IntoVal) -> Self {
        self.with_entry(0, value)
    }

    /// # Panics
    /// Panics for an invalid dimension or position, a non-integer, or a context mismatch.
    #[must_use]
    #[track_caller]
    pub fn set_coefficient(self, dim: LocalSpaceDim, pos: usize, value: impl IntoVal) -> Self {
        let index = self.index(dim, pos);
        self.with_entry(index, value)
    }

    // The normalized denominator is positive, so only the numerator matters.
    #[track_caller]
    fn from_aff(aff: &Aff, kind: ConstraintKind) -> Self {
        let AffRepr::Finite { coefficients, .. } = &aff.core.repr else {
            panic!("NaN cannot define a constraint")
        };
        Self(crate::cow::new(ConstraintInner {
            local_space: aff.local_space().clone(),
            kind,
            coefficients: coefficients.clone(),
        }))
    }

    /// Enforce `aff == 0`.
    ///
    /// # Panics
    /// Panics for a NaN expression.
    #[must_use]
    #[track_caller]
    pub fn equality_from_aff(aff: impl std::borrow::Borrow<Aff>) -> Self {
        Self::from_aff(aff.borrow(), ConstraintKind::Equality)
    }

    /// Enforce `aff >= 0`.
    ///
    /// # Panics
    /// Panics for a NaN expression.
    #[must_use]
    #[track_caller]
    pub fn inequality_from_aff(aff: impl std::borrow::Borrow<Aff>) -> Self {
        Self::from_aff(aff.borrow(), ConstraintKind::Inequality)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the vector width does not match the local space.
    pub fn new(local_space: LocalSpace, kind: ConstraintKind, coefficients: IntVec) -> Self {
        local_space.ctx().assert_same(coefficients.ctx());
        assert_eq!(
            coefficients.len(),
            local_space.layout().constraint_width(),
            "constraint coefficient width mismatch"
        );
        Self(crate::cow::new(ConstraintInner {
            local_space,
            kind,
            coefficients: coefficients.into_values(),
        }))
    }

    #[must_use]
    pub fn equality(local_space: LocalSpace, coefficients: IntVec) -> Self {
        Self::new(local_space, ConstraintKind::Equality, coefficients)
    }

    #[must_use]
    pub fn inequality(local_space: LocalSpace, coefficients: IntVec) -> Self {
        Self::new(local_space, ConstraintKind::Inequality, coefficients)
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.local_space.ctx()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace {
        &self.0.local_space
    }

    #[must_use]
    pub fn kind(&self) -> ConstraintKind {
        self.0.kind
    }

    #[must_use]
    pub fn coefficients(&self) -> IntVec {
        IntVec::from_ints(self.ctx(), self.0.coefficients.clone())
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.kind == other.0.kind
                && self.0.local_space.plain_is_equal(&other.0.local_space)
                && self.0.coefficients == other.0.coefficients)
    }

    pub(crate) fn into_parts(self) -> (LocalSpace, ConstraintKind, Vec<Int>) {
        let inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        (inner.local_space, inner.kind, inner.coefficients)
    }
}

impl fmt::Debug for Constraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Constraint")
            .field("kind", &self.kind())
            .field("local_space", self.local_space())
            .field("coefficients", &self.0.coefficients)
            .finish()
    }
}

#[derive(Clone)]
enum AffRepr {
    NaN,
    Finite {
        denominator: Int,
        coefficients: Vec<Int>,
    },
}

#[derive(Clone)]
pub(crate) struct AffInner {
    local_space: LocalSpace,
    repr: AffRepr,
}

impl AffInner {
    fn insert_dims(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let column = (count != 0).then(|| affine_column(&self.local_space, dimension, position));
        self.local_space.insert_dims_mut(dimension, position, count);
        if let (Some(column), AffRepr::Finite { coefficients, .. }) = (column, &mut self.repr) {
            coefficients
                .splice(
                    column..column,
                    std::iter::repeat_with(Int::zero).take(count),
                )
                .for_each(drop);
        }
    }

    fn drop_dims(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let column = (count != 0).then(|| affine_column(&self.local_space, dimension, position));
        self.local_space.drop_dims_mut(dimension, position, count);
        if let (Some(column), AffRepr::Finite { coefficients, .. }) = (column, &mut self.repr) {
            coefficients.drain(column..column + count).for_each(drop);
        }
    }

    fn move_dims(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        let columns = (count != 0).then(|| {
            (
                affine_column(&self.local_space, destination, destination_position),
                affine_column(&self.local_space, source, source_position),
            )
        });
        self.local_space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        if let (Some((destination_column, source_column)), AffRepr::Finite { coefficients, .. }) =
            (columns, &mut self.repr)
        {
            move_coefficients(coefficients, destination_column, source_column, count);
        }
    }

    fn align_params_to(&mut self, model: &crate::Space) {
        self.local_space.ctx().assert_same(model.ctx());
        let source_parameters = self.local_space.space().n_param();
        let reordering = self.local_space.align_params_to_mut(model);
        if let AffRepr::Finite { coefficients, .. } = &mut self.repr {
            realign_values(
                coefficients,
                1,
                source_parameters,
                reordering.destination_len,
                &reordering.positions,
            );
        }
    }

    fn involves_nan(&self) -> bool {
        matches!(self.repr, AffRepr::NaN)
    }

    fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        self.local_space.plain_is_equal(&other.local_space)
            && match (&self.repr, &other.repr) {
                (
                    AffRepr::Finite {
                        denominator: left_denominator,
                        coefficients: left_coefficients,
                    },
                    AffRepr::Finite {
                        denominator: right_denominator,
                        coefficients: right_coefficients,
                    },
                ) => {
                    left_denominator == right_denominator && left_coefficients == right_coefficients
                }
                (AffRepr::NaN, _) | (_, AffRepr::NaN) => false,
            }
    }
}

/// An exact affine expression over a set-shaped local space.
#[derive(Clone)]
pub struct Aff {
    pub(crate) core: Rc<AffInner>,
}

impl Aff {
    #[must_use]
    #[track_caller]
    pub fn zero_on_domain(local_space: LocalSpace) -> Self {
        validate_aff_domain(&local_space);
        let width = local_space.layout().constraint_width();
        Self {
            core: crate::cow::new(AffInner {
                local_space,
                repr: AffRepr::Finite {
                    denominator: Int::one(),
                    coefficients: vec![Int::zero(); width],
                },
            }),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `local_space` is not set-shaped or has unknown local divisions.
    pub fn nan_on_domain(local_space: LocalSpace) -> Self {
        validate_aff_domain(&local_space);
        Self {
            core: crate::cow::new(AffInner {
                local_space,
                repr: AffRepr::NaN,
            }),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain is not set-shaped, contexts or coefficient widths differ, or the denominator is not a finite nonzero integer.
    pub fn from_coefficients(
        local_space: LocalSpace,
        denominator: impl IntoVal,
        coefficients: IntVec,
    ) -> Self {
        local_space.ctx().assert_same(coefficients.ctx());
        validate_aff_domain(&local_space);
        let denominator = denominator.into_val(local_space.ctx());
        let Some((numerator, unit)) = denominator.finite_parts() else {
            panic!("affine denominator must be finite");
        };
        assert_eq!(unit, &1, "affine denominator must be an integer");
        assert_ne!(numerator, &0, "affine denominator must be nonzero");
        assert_eq!(
            coefficients.len(),
            local_space.layout().constraint_width(),
            "affine coefficient width mismatch"
        );
        let (denominator, coefficients) =
            normalize_aff(numerator.clone(), coefficients.into_values());
        Self {
            core: crate::cow::new(AffInner {
                local_space,
                repr: AffRepr::Finite {
                    denominator,
                    coefficients,
                },
            }),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.local_space.ctx()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace {
        &self.core.local_space
    }

    #[must_use]
    pub fn is_nan(&self) -> bool {
        matches!(self.core.repr, AffRepr::NaN)
    }

    #[must_use]
    pub fn denominator(&self) -> Option<Val> {
        match &self.core.repr {
            AffRepr::NaN => None,
            AffRepr::Finite { denominator, .. } => {
                Some(Val::from_integer(self.ctx(), denominator.clone()))
            }
        }
    }

    #[must_use]
    pub fn coefficients(&self) -> Option<IntVec> {
        match &self.core.repr {
            AffRepr::NaN => None,
            AffRepr::Finite { coefficients, .. } => {
                Some(IntVec::from_ints(self.ctx(), coefficients.clone()))
            }
        }
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        if Rc::ptr_eq(&self.core, &other.core) {
            return !self.core.involves_nan();
        }
        self.core.plain_is_equal(&other.core)
    }

    pub(crate) fn finite_parts(&self) -> Option<(&Int, &[Int])> {
        match &self.core.repr {
            AffRepr::Finite {
                denominator,
                coefficients,
            } => Some((denominator, coefficients)),
            AffRepr::NaN => None,
        }
    }

    pub(crate) fn expand_divs(
        &mut self,
        divisions: crate::storage::DenseRows,
        expansion: &[usize],
    ) {
        let core = crate::cow::make_mut(&mut self.core);
        let old_count = core.local_space.divisions().rows();
        let new_count = divisions.rows();
        if let AffRepr::Finite { coefficients, .. } = &mut core.repr {
            let offset = coefficients.len() - old_count;
            crate::storage::realign_values(coefficients, offset, old_count, new_count, expansion);
        }
        core.local_space = LocalSpace::from_parts(core.local_space.space().clone(), divisions);
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &crate::Space) {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.local_space().space(), model) {
            return;
        }
        crate::cow::make_mut(&mut self.core).align_params_to(model);
    }

    pub(crate) fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        crate::cow::make_mut(&mut self.core).insert_dims(dimension, position, count);
    }

    pub(crate) fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        crate::cow::make_mut(&mut self.core).drop_dims(dimension, position, count);
    }

    pub(crate) fn move_dims_mut(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        crate::cow::make_mut(&mut self.core).move_dims(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
    }

    pub(crate) fn reset_domain_space(&mut self, space: &crate::Space) {
        crate::cow::make_mut(&mut self.core)
            .local_space
            .reset_equal_dim_space(space.clone());
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.local_space().space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the affine domain is not set-shaped or the resulting dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self
            .local_space()
            .space()
            .dim(SpaceDim::Set)
            .expect("affine domain must be set-shaped");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn add_local_divs(self, count: usize) -> Self {
        let position = self.local_space().n_div();
        self.insert_local_divs(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, at: usize, count: usize) -> Self {
        self.insert_coordinate_dims(SpaceDim::Param, at, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(self, at: usize, count: usize) -> Self {
        self.insert_coordinate_dims(SpaceDim::Set, at, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `at` is outside the local-division range or the resulting layout overflows.
    pub fn insert_local_divs(self, at: usize, count: usize) -> Self {
        if count == 0 {
            return self;
        }
        assert!(
            at <= self.local_space().n_div(),
            "local division position out of bounds"
        );
        let column = self
            .local_space()
            .layout()
            .range(CoeffCategory::Local, 1)
            .start
            + at;
        self.with_surgery(
            |local_space| local_space.insert_local_divs_mut(at, count),
            |coefficients| {
                coefficients
                    .splice(
                        column..column,
                        std::iter::repeat_with(Int::zero).take(count),
                    )
                    .for_each(drop);
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.local_space().space().n_param(), range);
        self.drop_coordinate_dims(SpaceDim::Param, position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the affine domain is not set-shaped or `range` is out of bounds.
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .local_space()
            .space()
            .dim(SpaceDim::Set)
            .expect("affine domain must be set-shaped");
        let (position, count) = normalize_range(size, range);
        self.drop_coordinate_dims(SpaceDim::Set, position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn drop_local_divs(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.local_space().n_div(), range);
        if count == 0 {
            return self;
        }
        let column = self
            .local_space()
            .layout()
            .range(CoeffCategory::Local, 1)
            .start
            + position;
        self.with_surgery(
            |local_space| local_space.drop_local_divs_mut(position, count),
            |coefficients| {
                coefficients.drain(column..column + count).for_each(drop);
            },
        )
    }

    #[must_use]
    #[track_caller]
    pub fn move_params_to_domain(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let (source, count) = normalize_range(self.local_space().space().n_param(), source);
        self.move_coordinate_dims(SpaceDim::Set, destination, SpaceDim::Param, source, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the affine domain is not set-shaped or either source or destination is out of bounds.
    pub fn move_domain_to_params(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let size = self
            .local_space()
            .space()
            .dim(SpaceDim::Set)
            .expect("affine domain must be set-shaped");
        let (source, count) = normalize_range(size, source);
        self.move_coordinate_dims(SpaceDim::Param, destination, SpaceDim::Set, source, count)
    }

    fn insert_coordinate_dims(self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        let column = (count != 0).then(|| affine_column(self.local_space(), dimension, position));
        self.with_surgery(
            |local_space| local_space.insert_dims_mut(dimension, position, count),
            |coefficients| {
                if let Some(column) = column {
                    coefficients
                        .splice(
                            column..column,
                            std::iter::repeat_with(Int::zero).take(count),
                        )
                        .for_each(drop);
                }
            },
        )
    }

    fn drop_coordinate_dims(self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        let column = (count != 0).then(|| affine_column(self.local_space(), dimension, position));
        self.with_surgery(
            |local_space| local_space.drop_dims_mut(dimension, position, count),
            |coefficients| {
                if let Some(column) = column {
                    coefficients.drain(column..column + count).for_each(drop);
                }
            },
        )
    }

    fn move_coordinate_dims(
        self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) -> Self {
        let columns = (count != 0).then(|| {
            (
                affine_column(self.local_space(), destination, destination_position),
                affine_column(self.local_space(), source, source_position),
            )
        });
        self.with_surgery(
            |local_space| {
                local_space.move_dims_mut(
                    destination,
                    destination_position,
                    source,
                    source_position,
                    count,
                );
            },
            |coefficients| {
                if let Some((destination_column, source_column)) = columns {
                    move_coefficients(coefficients, destination_column, source_column, count);
                }
            },
        )
    }

    fn with_surgery(
        mut self,
        update_local_space: impl FnOnce(&mut LocalSpace),
        update_coefficients: impl FnOnce(&mut Vec<Int>),
    ) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        update_local_space(&mut core.local_space);
        if let AffRepr::Finite { coefficients, .. } = &mut core.repr {
            update_coefficients(coefficients);
        }
        self
    }
}

fn affine_column(local_space: &LocalSpace, dimension: SpaceDim, position: usize) -> usize {
    let category = match dimension {
        SpaceDim::Param => CoeffCategory::Param,
        SpaceDim::Set => CoeffCategory::Out,
        SpaceDim::In | SpaceDim::Out => panic!("invalid affine dimension category"),
    };
    let range = local_space.layout().range(category, 1);
    assert!(position <= range.len(), "dimension position out of bounds");
    range.start + position
}

fn validate_aff_domain(local_space: &LocalSpace) {
    assert!(local_space.is_set(), "affine domain must be set-shaped");
    assert!(
        local_space.divs_known(),
        "affine domain has unknown local divisions"
    );
}

fn normalize_aff(mut denominator: Int, mut coefficients: Vec<Int>) -> (Int, Vec<Int>) {
    if denominator < 0 {
        denominator.neg_assign();
        seq::neg(&mut coefficients);
    }
    let divisor = seq::gcd_with(&denominator, &coefficients);
    if divisor > 1 {
        seq::scale_down(std::slice::from_mut(&mut denominator), &divisor);
        seq::scale_down(&mut coefficients, &divisor);
    }
    (denominator, coefficients)
}

impl fmt::Debug for Aff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = f.debug_struct("Aff");
        debug.field("local_space", self.local_space());
        match &self.core.repr {
            AffRepr::NaN => debug.field("value", &"NaN"),
            AffRepr::Finite {
                denominator,
                coefficients,
            } => debug
                .field("denominator", denominator)
                .field("coefficients", coefficients),
        };
        debug.finish()
    }
}

/// A tuple of affine expressions sharing one domain.
#[derive(Clone)]
pub struct MultiAff {
    core: MultiCore<Aff>,
}

impl MultiAff {
    multi_methods!();

    multi_local_domain_methods!();

    multi_metadata_methods!();

    multi_range_methods!();

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the space is not map-shaped, the element count differs from the range arity, or an element has an incompatible domain.
    pub fn new(space: MapSpace, elements: Vec<Aff>) -> Self {
        Self::new_in_space(space.into_space(), elements)
    }

    /// Construct an expression on a map space, or a parameter-domain expression
    /// with a set-shaped result space.
    ///
    /// # Panics
    ///
    /// Panics if the element count differs from the result arity or an element
    /// has an incompatible domain.
    #[must_use]
    #[track_caller]
    pub fn new_in_space(runtime: crate::Space, elements: Vec<Aff>) -> Self {
        for element in &elements {
            runtime.ctx().assert_same(element.ctx());
        }
        let output = runtime
            .tuple_dim(multi_result_tuple(&runtime))
            .expect("expression result space");
        assert_eq!(elements.len(), output, "multi-affine result arity mismatch");
        for element in &elements {
            assert!(
                domains_match(&runtime, element.local_space().space()),
                "multi-affine element has a different domain"
            );
        }
        Self {
            core: MultiCore::from_parts(runtime, elements, ()),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the range tuple.
    pub fn at(&self, position: usize) -> &Aff {
        self.core
            .get_ref(position)
            .expect("multi-affine position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Aff> {
        self.core.iter_ref()
    }

    pub(crate) fn into_elements(self) -> (crate::Space, Vec<Aff>) {
        let (space, elements, ()) = self.core.into_parts();
        (space, elements)
    }

    fn align_aff_divisions(target: &mut Aff, source: &Aff) {
        let source_divs = source.local_space().divisions();
        let target_divs = target.local_space().divisions();
        if source_divs.rows() == 0 || source_divs == target_divs {
            return;
        }
        let (divisions, _, expansion) =
            crate::local_space::merge_divisions(source_divs, target_divs);
        target.expand_divs(divisions, &expansion);
    }

    /// Expand each component to use the same local division definitions.
    ///
    /// # Panics
    ///
    /// Panics if the component local spaces have incompatible dimensions.
    #[must_use]
    pub fn align_divs(mut self) -> Self {
        if self.len() <= 1 {
            return self;
        }
        let elements = &mut self.core.inner_mut().elements;
        let (first, rest) = elements
            .split_first_mut()
            .expect("nonempty multidimensional affine");
        for source in rest.iter() {
            Self::align_aff_divisions(first, source);
        }
        for target in rest.iter_mut() {
            Self::align_aff_divisions(target, first);
        }
        self
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &crate::Space) {
        self.core.align_params_to_mut(model);
    }

    pub(crate) fn drop_range_dims_mut(&mut self, position: usize, count: usize) {
        self.core.drop_range_dims_mut(position, count);
    }

    pub(crate) fn reset_result_space(&mut self, space: &crate::Space) {
        self.core.inner_mut().space = space.clone();
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }
}

pub(crate) fn domains_match(map_space: &crate::Space, domain: &crate::Space) -> bool {
    parameters_match(map_space, domain)
        && if map_space.is_map() {
            domain.is_set() && tuples_match(map_space, SpaceTuple::In, domain, SpaceTuple::Set)
        } else {
            domain.is_params()
        }
}

pub(crate) fn parameters_match(left: &crate::Space, right: &crate::Space) -> bool {
    left.n_param() == right.n_param()
        && (0..left.n_param()).all(|position| {
            left.dim_id(crate::SpaceDim::Param, position)
                == right.dim_id(crate::SpaceDim::Param, position)
        })
}

pub(crate) fn tuples_match(
    left: &crate::Space,
    left_tuple: SpaceTuple,
    right: &crate::Space,
    right_tuple: SpaceTuple,
) -> bool {
    left.tuple_is_equal(left_tuple, right, right_tuple)
}

/// The full space of a scalar expression has one result coordinate.
/// With an absent input tuple (parameter-only domain), it is set-shaped.
pub(crate) fn scalar_expression_space(domain: crate::Space) -> crate::Space {
    let space = domain.into_domain_map_raw();
    let dimension = multi_result_dim(&space);
    space.insert_dims(dimension, 0, 1)
}

/// Extract the domain of an expression, including parameter-only domains.
pub(crate) fn expression_domain_space(space: &crate::Space) -> crate::Space {
    if space.is_map() {
        space.clone().domain_raw()
    } else {
        space.clone().params()
    }
}

/// Domain-dimension surgery may introduce an input tuple into a set-shaped
/// expression; its existing set tuple becomes the output tuple.
pub(crate) fn ensure_expression_domain_tuple(space: &mut crate::Space) {
    if space.is_set() {
        if space.is_params() {
            *space = crate::SetSpace::set_from_params(space.clone()).into_space();
        }
        *space = space.clone().into_range_map_raw();
    }
}

impl fmt::Debug for MultiAff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiAff")
            .field("space", self.space())
            .field("elements", &self.core.elements())
            .finish()
    }
}

pub(crate) fn multi_result_tuple(space: &crate::Space) -> SpaceTuple {
    if space.is_set() {
        SpaceTuple::Set
    } else {
        assert!(
            space.is_map(),
            "multi space must be set-shaped or map-shaped"
        );
        SpaceTuple::Out
    }
}

pub(crate) fn multi_result_dim(space: &crate::Space) -> SpaceDim {
    if space.is_set() {
        SpaceDim::Set
    } else {
        assert!(
            space.is_map(),
            "multi space must be set-shaped or map-shaped"
        );
        SpaceDim::Out
    }
}

/// A tuple of exact scalar values with no domain semantics.
#[derive(Clone)]
pub struct MultiVal {
    core: MultiCore<Val>,
}

impl MultiVal {
    /// Returns the result tuple space, including the range of a map-shaped value.
    #[must_use]
    pub fn set_space(&self) -> SetSpace {
        self.space().result_set_space()
    }

    multi_methods!();

    multi_metadata_methods!();

    multi_range_methods!();

    multi_no_domain_methods!();

    fn from_parts(space: crate::Space, elements: Vec<Val>) -> Self {
        assert!(
            space.is_set() || space.is_map(),
            "multi-value space must be set-shaped or map-shaped"
        );
        assert_eq!(
            multi_result_len(&space),
            elements.len(),
            "multi-value arity mismatch"
        );
        Self {
            core: MultiCore::from_parts(space, elements, ()),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn new(space: SetSpace, elements: Vec<Val>) -> Self {
        for element in &elements {
            space.ctx().assert_same(element.ctx());
        }
        Self::from_parts(space.into_space(), elements)
    }

    #[must_use]
    #[track_caller]
    pub fn from_iter(space: SetSpace, elements: impl IntoIterator<Item = Val>) -> Self {
        Self::new(space, elements.into_iter().collect())
    }

    /// # Panics
    ///
    /// Panics if `position` is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn at(&self, position: usize) -> Val {
        self.core
            .get_cloned(position)
            .expect("multi-value position out of bounds")
    }

    #[must_use]
    pub(crate) fn into_values(self) -> (crate::Space, Vec<Val>) {
        let (space, values, ()) = self.core.into_parts();
        (space, values)
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Val> + '_ {
        self.core.iter_cloned()
    }

    /// # Panics
    ///
    /// Panics if `position` is out of bounds or `value` belongs to another context.
    #[must_use]
    #[track_caller]
    pub fn set_at(mut self, position: usize, value: impl IntoVal) -> Self {
        assert!(position < self.len(), "multi-value position out of bounds");
        let value = value.into_val(self.ctx());
        self.core.inner_mut().elements[position] = value;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn zero(space: SetSpace) -> Self {
        let n = multi_result_len(space.as_space());
        let ctx = space.as_space().ctx().clone();
        Self::new(space, (0..n).map(|_| ctx.val(0)).collect())
    }

    fn map_elements(mut self, op: impl FnMut(Val) -> Val) -> Self {
        let inner = self.core.inner_mut();
        let elements = core::mem::take(&mut inner.elements);
        inner.elements = elements.into_iter().map(op).collect();
        self
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.core.iter_ref().all(Val::is_zero)
    }

    #[must_use]
    pub fn is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.plain_is_equal(other)
    }

    /// Negates every element.
    #[must_use]
    #[expect(
        clippy::should_implement_trait,
        reason = "Preserve the inherent API alongside Neg"
    )]
    pub fn neg(self) -> Self {
        self.map_elements(Neg::neg)
    }

    /// Adds the tuples element by element.
    ///
    /// # Panics
    ///
    /// Panics if the contexts differ, parameter alignment fails, or the
    /// tuple spaces differ after alignment.
    #[must_use]
    #[track_caller]
    #[expect(
        clippy::should_implement_trait,
        reason = "Preserve the inherent API alongside Add"
    )]
    pub fn add(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.binary(other, Add::add)
    }

    /// Subtracts the tuples element by element.
    ///
    /// # Panics
    ///
    /// Panics if the contexts differ, parameter alignment fails, or the
    /// tuple spaces differ after alignment.
    #[must_use]
    #[track_caller]
    #[expect(
        clippy::should_implement_trait,
        reason = "Preserve the inherent API alongside Sub"
    )]
    pub fn sub(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.binary(other, Sub::sub)
    }

    #[must_use]
    #[track_caller]
    pub fn min(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.binary(other, Val::min)
    }

    #[must_use]
    #[track_caller]
    pub fn max(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.binary(other, Val::max)
    }

    #[must_use]
    #[track_caller]
    pub fn add_constant(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.map_elements(|element| element + &value)
    }

    #[must_use]
    #[track_caller]
    pub fn scale(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.map_elements(|element| element * &value)
    }

    #[must_use]
    #[track_caller]
    pub fn scale_down(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.map_elements(|element| element / &value)
    }

    #[must_use]
    #[track_caller]
    pub fn mod_floor(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.map_elements(|element| element.mod_floor(value.clone()))
    }

    #[must_use]
    #[track_caller]
    pub fn scale_multi(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.binary(other, Mul::mul)
    }

    #[must_use]
    #[track_caller]
    pub fn scale_down_multi(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.binary(other, core::ops::Div::div)
    }

    #[must_use]
    #[track_caller]
    pub fn mod_floor_multi(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.binary(other, Val::mod_floor)
    }

    fn binary(mut self, other: Self, op: impl Fn(Val, Val) -> Val) -> Self {
        self.ctx().assert_same(other.ctx());
        assert_eq!(self.len(), other.len(), "multi-value arity mismatch");
        self = self.align_params(other.space());
        let other = other.align_params(self.space());
        assert_eq!(
            self.space(),
            other.space(),
            "multi-value spaces differ after alignment"
        );
        let (_, right, ()) = other.core.into_parts();
        let inner = self.core.inner_mut();
        let left = core::mem::take(&mut inner.elements);
        inner.elements = left
            .into_iter()
            .zip(right)
            .map(|(left, right)| op(left, right))
            .collect();
        self
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }
}

impl fmt::Debug for MultiVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiVal")
            .field("space", self.space())
            .field("elements", &self.core.elements())
            .finish()
    }
}

impl Neg for MultiVal {
    type Output = Self;
    fn neg(self) -> Self::Output {
        MultiVal::neg(self)
    }
}

impl Add for MultiVal {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        MultiVal::add(self, rhs)
    }
}

impl Sub for MultiVal {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        MultiVal::sub(self, rhs)
    }
}

impl Neg for &MultiVal {
    type Output = MultiVal;

    fn neg(self) -> Self::Output {
        MultiVal::neg(self.clone())
    }
}

impl Add for &MultiVal {
    type Output = MultiVal;

    fn add(self, rhs: Self) -> Self::Output {
        MultiVal::add(self.clone(), rhs.clone())
    }
}

impl Sub for &MultiVal {
    type Output = MultiVal;

    fn sub(self, rhs: Self) -> Self::Output {
        MultiVal::sub(self.clone(), rhs.clone())
    }
}

/// A tuple of identifiers with no domain semantics.
#[derive(Clone)]
pub struct MultiId {
    core: MultiCore<Id>,
}

impl MultiId {
    /// Returns the result tuple space, including the range of a map-shaped value.
    #[must_use]
    pub fn set_space(&self) -> SetSpace {
        self.space().result_set_space()
    }

    multi_methods!();

    multi_metadata_methods!();

    multi_range_methods!();

    multi_no_domain_methods!();

    fn from_parts(space: crate::Space, elements: Vec<Id>) -> Self {
        assert!(
            space.is_set() || space.is_map(),
            "multi-id space must be set-shaped or map-shaped"
        );
        assert_eq!(
            multi_result_len(&space),
            elements.len(),
            "multi-id arity mismatch"
        );
        Self {
            core: MultiCore::from_parts(space, elements, ()),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn new(space: SetSpace, elements: Vec<Id>) -> Self {
        for element in &elements {
            space.ctx().assert_same(element.ctx());
        }
        Self::from_parts(space.into_space(), elements)
    }

    #[must_use]
    #[track_caller]
    pub fn from_iter(space: SetSpace, elements: impl IntoIterator<Item = Id>) -> Self {
        Self::new(space, elements.into_iter().collect())
    }

    /// # Panics
    ///
    /// Panics if `position` is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn at(&self, position: usize) -> Id {
        self.core
            .get_cloned(position)
            .expect("multi-id position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Id> + '_ {
        self.core.iter_cloned()
    }

    /// # Panics
    ///
    /// Panics if `position` is out of bounds or `value` belongs to another context.
    #[must_use]
    #[track_caller]
    pub fn set_at(mut self, position: usize, value: impl std::borrow::Borrow<Id>) -> Self {
        let value = value.borrow().clone();
        self.ctx().assert_same(value.ctx());
        assert!(position < self.len(), "multi-id position out of bounds");
        self.core.inner_mut().elements[position] = value;
        self
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }
}

impl fmt::Debug for MultiId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiId")
            .field("space", self.space())
            .field("elements", &self.core.elements())
            .finish()
    }
}

impl MultiElement for Aff {
    const HAS_DOMAIN: bool = true;
    const RANGE_ERROR: &'static str = "multi-affine value must have a range tuple";

    fn involves_nan(&self) -> bool {
        self.is_nan()
    }

    fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.core, &other.core) || self.plain_is_equal(other)
    }

    fn align_params_to_mut(&mut self, model: &crate::Space) {
        // The multi has already established that these parameters differ.
        crate::cow::make_mut(&mut self.core).align_params_to(model);
    }

    fn drop_params_mut(&mut self, position: usize, count: usize) {
        self.drop_dims_mut(SpaceDim::Param, position, count);
    }

    fn reset_domain_space(&mut self, space: &crate::Space) {
        self.reset_domain_space(space);
    }
}

impl MultiDomainElement for Aff {
    fn insert_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        self.insert_dims_mut(dim, position, count);
    }

    fn drop_domain_dims_mut(&mut self, position: usize, count: usize) {
        self.drop_dims_mut(SpaceDim::Set, position, count);
    }

    fn move_dims_mut(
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

macro_rules! domainless_element {
    ($element:ty, $range_error:literal $(, $nan:ident)?) => {
        impl MultiElement for $element {
            $(fn involves_nan(&self) -> bool { self.$nan() })?

            fn plain_is_equal(&self, other: &Self) -> bool {
                self == other
            }

            fn align_space_and_elements(space: &mut crate::Space, _: &mut [Self], model: &crate::Space) {
                align_domainless_space(space, model);
            }
        }

        impl MultiNoDomainElement for $element {
            const FROM_RANGE_ERROR: &'static str = $range_error;
        }
    };
}

domainless_element!(Val, "from_range requires a set multi-value", is_nan);
domainless_element!(Id, "from_range requires a set multi-id");

impl crate::template::pw::PwDimValue for MultiAff {
    fn insert_domain_or_param_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        self.core.insert_dims_mut(dim, position, count);
    }

    fn drop_domain_or_param_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        if dim == SpaceDim::Param {
            self.core.drop_params_mut(position, count);
        } else {
            self.core.drop_domain_dims_mut(position, count);
        }
    }

    fn move_domain_and_param_dims_mut(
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::template::multi::{multi_element_array_clones, reset_multi_element_array_clones};
    use crate::test_support::assert_panics;
    fn values(items: &[Int]) -> Vec<i64> {
        items
            .iter()
            .map(|value| value.to_i64().expect("small test integer"))
            .collect()
    }

    #[test]
    fn affine_normalization_scans_every_coefficient_and_validates_domains() {
        let (denominator, coefficients) = normalize_aff(
            Int::from_i64(12),
            [18, 5].into_iter().map(Int::from_i64).collect(),
        );
        assert_eq!(denominator, 12);
        assert_eq!(values(&coefficients), [18, 5]);

        let (denominator, coefficients) = normalize_aff(
            Int::from_i64(-6),
            [3, 9].into_iter().map(Int::from_i64).collect(),
        );
        assert_eq!(denominator, 2);
        assert_eq!(values(&coefficients), [-1, -3]);

        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 2));
            assert_eq!(affine_column(&local, SpaceDim::Set, 2), 3);
            assert_panics(|| {
                validate_aff_domain(&LocalSpace::from(ctx.map_space(0, 1, 1)));
            });
            assert_panics(|| {
                validate_aff_domain(&LocalSpace::from(ctx.set_space(0, 1)).add_unknown());
            });
        });
    }

    #[test]
    fn nan_affine_requires_known_local_divisions() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let unknown = local.clone().add_unknown();
            let unknown_chain = unknown.clone().add_division(3_i64, ctx.int_vec([0, 0, 1]));
            for invalid in [unknown, unknown_chain] {
                assert_panics(|| {
                    let _ = Aff::nan_on_domain(invalid);
                });
            }

            let known_chain = local
                .add_division(2_i64, ctx.int_vec([0, 1]))
                .add_division(3_i64, ctx.int_vec([0, 0, 1]));
            let nan = Aff::nan_on_domain(known_chain.clone());
            assert!(nan.is_nan());
            assert!(nan.local_space().is_equal(&known_chain));
        });
    }

    #[test]
    fn multi_aff_borrows_elements_directly_and_reuses_unique_allocations() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let build = || {
                let elements = (0..3)
                    .map(|constant| {
                        Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([constant, 0]))
                    })
                    .collect();
                MultiAff::new(ctx.map_space(0, 1, 3), elements)
            };

            let multi = build();
            let equal = build();
            assert!(multi.plain_is_equal(&equal));
            assert!(
                multi
                    .core
                    .elements()
                    .iter()
                    .all(|element| Rc::strong_count(&element.core) == 1)
            );
            let element_pointers: Vec<_> = multi
                .core
                .elements()
                .iter()
                .map(|element| Rc::as_ptr(&element.core))
                .collect();

            crate::cow::reset_outer_allocations();
            let first = multi.at(0);
            assert!(std::ptr::eq(first, multi.at(0)));
            assert!(std::ptr::eq(first, multi.iter().next().unwrap()));
            assert!(
                multi
                    .iter()
                    .all(|element| Rc::strong_count(&element.core) == 1)
            );
            assert_eq!(crate::cow::outer_allocations(), 0);

            let changed = multi.insert_params(0, 1);
            assert!(
                changed
                    .iter()
                    .zip(element_pointers)
                    .all(|(element, ptr)| Rc::as_ptr(&element.core) == ptr
                        && Rc::strong_count(&element.core) == 1)
            );
        });
    }

    #[test]
    fn multi_from_range_preserves_result_metadata_and_cow_siblings() {
        Context::with(|ctx| {
            let parameter = ctx.id("p");
            let first = ctx.id("x");
            let range = ctx
                .set_space(1, 2)
                .set_dim_id(crate::SetDim::Param, 0, parameter.clone())
                .set_tuple_name("R")
                .set_dim_id(crate::SetDim::Set, 0, first.clone())
                .set_dim_name(crate::SetDim::Set, 1, "y");
            let source = MultiVal::new(range.clone(), vec![ctx.val(3), ctx.val(5)]);
            let shared_core = source.core.allocation_ptr();
            let retained = source.clone();
            let converted = source.from_range();
            assert_eq!(retained.core.allocation_ptr(), shared_core);
            assert_ne!(converted.core.allocation_ptr(), shared_core);
            assert!(retained.space().is_set());
            assert!(converted.space().is_map());
            assert_eq!(converted.dim(SpaceDim::Param), 1);
            assert_eq!(converted.dim(SpaceDim::In), 0);
            assert_eq!(converted.dim(SpaceDim::Out), 2);
            assert_eq!(converted.tuple_name(SpaceTuple::Out), Some("R"));
            assert_eq!(converted.dim_id(SpaceDim::Out, 0), Some(&first));
            assert_eq!(
                converted.domain_space().dim_id(SpaceDim::Param, 0),
                Some(&parameter)
            );
            assert_eq!(converted.clone().add_constant(2).at(1).to_i64(), Some(7));
            assert!(converted.clone().add_constant(2).space().is_map());
            let tail_range = ctx
                .set_space(1, 1)
                .set_dim_id(crate::SetDim::Param, 0, parameter.clone())
                .set_tuple_name("T");
            let product = converted
                .clone()
                .range_product(MultiVal::new(tail_range.clone(), vec![ctx.val(11)]).from_range());
            assert!(product.space().is_map());
            assert!(product.range_is_wrapping());
            assert_eq!(product.clone().range_factor_domain().len(), 2);
            assert_eq!(
                product.clone().range_factor_range().at(0).to_i64(),
                Some(11)
            );
            let flattened = product.flatten_range();
            assert!(!flattened.range_is_wrapping());
            assert_eq!(flattened.len(), 3);
            let projected = converted
                .clone()
                .insert_params(1, 1)
                .insert_domain_dims(0, 1)
                .project_out_domain(0..1)
                .project_out_range(1..2);
            assert!(projected.space().is_map());
            assert_eq!(projected.len(), 1);
            assert_eq!(projected.at(0).to_i64(), Some(3));

            let unique = MultiVal::new(range.clone(), vec![ctx.val(13), ctx.val(17)]);
            let unique_core = unique.core.allocation_ptr();
            let unique = unique.from_range();
            assert_eq!(unique.core.allocation_ptr(), unique_core);

            let ids = MultiId::new(range.clone(), vec![ctx.id("a"), ctx.id("b")]);
            let ids_shared_core = ids.core.allocation_ptr();
            let ids_retained = ids.clone();
            let ids = ids.from_range();
            assert_eq!(ids_retained.core.allocation_ptr(), ids_shared_core);
            assert_ne!(ids.core.allocation_ptr(), ids_shared_core);
            assert!(ids_retained.space().is_set());
            assert!(ids.space().is_map());
            assert_eq!(ids.space().tuple_name(SpaceTuple::Out), Some("R"));
            assert_eq!(ids.at(1), ctx.id("b"));
            let id_product = ids
                .clone()
                .range_product(MultiId::new(tail_range, vec![ctx.id("c")]).from_range());
            assert!(id_product.range_is_wrapping());
            assert_eq!(id_product.clone().range_factor_domain().len(), 2);
            assert_eq!(id_product.clone().range_factor_range().at(0), ctx.id("c"));
            assert_eq!(id_product.flatten_range().len(), 3);

            let unique_ids = MultiId::new(range, vec![ctx.id("u"), ctx.id("v")]);
            let unique_ids_core = unique_ids.core.allocation_ptr();
            let unique_ids = unique_ids.from_range();
            assert_eq!(unique_ids.core.allocation_ptr(), unique_ids_core);

            let empty = MultiVal::zero(SetSpace::anonymous(&ctx, 0, 0)).from_range();
            assert!(empty.space().is_map());
            assert_eq!(empty.dim(SpaceDim::In), 0);
            assert_eq!(empty.dim(SpaceDim::Out), 0);

            let nested = SetSpace::anonymous(&ctx, 0, 1).product(SetSpace::anonymous(&ctx, 0, 2));
            let nested = MultiVal::zero(nested).from_range();
            assert!(nested.range_is_wrapping());
            assert_eq!(nested.len(), 3);
        });
    }

    #[test]
    fn multi_val_arithmetic_and_product_round_trip() {
        Context::with(|ctx| {
            let s = SetSpace::anonymous(&ctx, 0, 2);
            let mv = MultiVal::new(s.clone(), vec![ctx.val(3), ctx.val(-4)]);
            assert!(
                mv.clone()
                    .neg()
                    .is_equal(MultiVal::new(s.clone(), vec![ctx.val(-3), ctx.val(4)]))
            );
            let sum = mv
                .clone()
                .add(MultiVal::new(s.clone(), vec![ctx.val(1), ctx.val(2)]));
            assert_eq!(sum.at(0).to_i64(), Some(4));
            assert_eq!(sum.at(1).to_i64(), Some(-2));
            let other = MultiVal::new(SetSpace::anonymous(&ctx, 0, 1), vec![ctx.val(9)]);
            let prod = mv.range_product(other);
            assert_eq!(prod.len(), 3);
            assert_eq!(prod.at(2).to_i64(), Some(9));
            let ids = MultiId::new(
                SetSpace::anonymous(&ctx, 0, 2),
                vec![ctx.id("a"), ctx.id("b")],
            );
            assert_eq!(ids.at(0), ctx.id("a"));
            let ids2 = MultiId::new(SetSpace::anonymous(&ctx, 0, 1), vec![ctx.id("c")]);
            let ip = ids.range_product(ids2);
            assert_eq!(ip.len(), 3);
            assert_eq!(ip.at(2), ctx.id("c"));
        });
    }
    #[test]
    fn multi_val_shared_nan_is_not_equal() {
        Context::with(|ctx| {
            let space = SetSpace::anonymous(&ctx, 0, 1);
            let finite = MultiVal::new(space.clone(), vec![ctx.val(7)]);
            assert!(finite.plain_is_equal(&finite.clone()));
            assert!(finite.is_equal(finite.clone()));

            let nan = MultiVal::new(space, vec![ctx.val_nan()]);
            assert!(!nan.plain_is_equal(&nan.clone()));
            assert!(!nan.is_equal(nan.clone()));
        });
    }

    #[test]
    fn multi_id_equality_uses_identifier_identity() {
        Context::with(|ctx| {
            let space = SetSpace::anonymous(&ctx, 0, 1);
            let first = ctx.anonymous_id();
            let same = MultiId::new(space.clone(), vec![first.clone()]);
            assert!(same.plain_is_equal(&same.clone()));

            let distinct = MultiId::new(space, vec![ctx.anonymous_id()]);
            assert!(!same.plain_is_equal(&distinct));
        });
    }

    #[test]
    fn multi_set_at_cow_reuses_unique_and_forks_shared_arrays() {
        Context::with(|ctx| {
            let value_space = SetSpace::anonymous(&ctx, 0, 2);
            let replacement = ctx.val(9);
            let unique = MultiVal::new(value_space.clone(), vec![ctx.val(1), ctx.val(2)]);
            let unique_core = unique.core.allocation_ptr();
            let unique_elements = unique.core.elements().as_ptr();

            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            let unique = unique.set_at(1, replacement.clone());
            assert_eq!(unique.core.allocation_ptr(), unique_core);
            assert_eq!(unique.core.elements().as_ptr(), unique_elements);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(unique.at(1).to_i64(), Some(9));

            let shared = MultiVal::new(value_space.clone(), vec![ctx.val(3), ctx.val(4)]);
            let retained = shared.clone();
            let retained_core = retained.core.allocation_ptr();
            let retained_elements = retained.core.elements().as_ptr();
            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            let changed = shared.set_at(0, replacement);
            assert_eq!(retained.core.allocation_ptr(), retained_core);
            assert_ne!(changed.core.allocation_ptr(), retained_core);
            assert_eq!(retained.core.elements().as_ptr(), retained_elements);
            assert_ne!(changed.core.elements().as_ptr(), retained_elements);
            assert_eq!(crate::cow::outer_allocations(), 1);
            assert_eq!(multi_element_array_clones(), 1);
            assert_eq!(retained.at(0).to_i64(), Some(3));
            assert_eq!(changed.at(0).to_i64(), Some(9));

            let replacement_id = ctx.id("replacement");
            let unique_ids = MultiId::new(value_space.clone(), vec![ctx.id("u0"), ctx.id("u1")]);
            let unique_core = unique_ids.core.allocation_ptr();
            let unique_elements = unique_ids.core.elements().as_ptr();
            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            let unique_ids = unique_ids.set_at(1, replacement_id.clone());
            assert_eq!(unique_ids.core.allocation_ptr(), unique_core);
            assert_eq!(unique_ids.core.elements().as_ptr(), unique_elements);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(multi_element_array_clones(), 0);

            let shared_ids = MultiId::new(value_space, vec![ctx.id("s0"), ctx.id("s1")]);
            let retained_ids = shared_ids.clone();
            let retained_core = retained_ids.core.allocation_ptr();
            let retained_elements = retained_ids.core.elements().as_ptr();
            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            let changed_ids = shared_ids.set_at(0, replacement_id);
            assert_eq!(retained_ids.core.allocation_ptr(), retained_core);
            assert_ne!(changed_ids.core.allocation_ptr(), retained_core);
            assert_eq!(retained_ids.core.elements().as_ptr(), retained_elements);
            assert_ne!(changed_ids.core.elements().as_ptr(), retained_elements);
            assert_eq!(crate::cow::outer_allocations(), 1);
            assert_eq!(multi_element_array_clones(), 1);
            assert_eq!(retained_ids.at(0), ctx.id("s0"));
            assert_eq!(changed_ids.at(0), ctx.id("replacement"));
        });
    }

    #[test]
    fn multi_factor_and_splice_reuse_unique_element_arrays() {
        Context::with(|ctx| {
            let make_value_product = || {
                MultiVal::new(
                    SetSpace::anonymous(&ctx, 0, 2),
                    vec![ctx.val(1), ctx.val(2)],
                )
                .range_product(MultiVal::new(
                    SetSpace::anonymous(&ctx, 0, 3),
                    vec![ctx.val(10), ctx.val(11), ctx.val(12)],
                ))
            };

            let product = make_value_product();
            let elements = product.core.elements().as_ptr();
            reset_multi_element_array_clones();
            let factor = product.factor_range();
            assert_eq!(factor.core.elements().as_ptr(), elements);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(
                factor
                    .iter()
                    .map(|value| value.to_i64().expect("integer"))
                    .collect::<Vec<_>>(),
                [10, 11, 12]
            );

            let map_product = MultiVal::new(
                SetSpace::anonymous(&ctx, 0, 2),
                vec![ctx.val(1), ctx.val(2)],
            )
            .from_range()
            .range_product(
                MultiVal::new(
                    SetSpace::anonymous(&ctx, 0, 3),
                    vec![ctx.val(10), ctx.val(11), ctx.val(12)],
                )
                .from_range(),
            );
            let elements = map_product.core.elements().as_ptr();
            reset_multi_element_array_clones();
            let factor = map_product.range_factor_domain();
            assert_eq!(factor.core.elements().as_ptr(), elements);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(factor.len(), 2);

            let shared = make_value_product();
            let retained = shared.clone();
            let retained_elements = retained.core.elements().as_ptr();
            reset_multi_element_array_clones();
            let factor = shared.factor_range();
            assert_eq!(multi_element_array_clones(), 1);
            assert_eq!(retained.core.elements().as_ptr(), retained_elements);
            assert_ne!(factor.core.elements().as_ptr(), retained_elements);
            assert_eq!(retained.len(), 5);
            assert_eq!(factor.len(), 3);

            let id_product = MultiId::new(
                SetSpace::anonymous(&ctx, 0, 2),
                vec![ctx.id("a"), ctx.id("b")],
            )
            .range_product(MultiId::new(
                SetSpace::anonymous(&ctx, 0, 2),
                vec![ctx.id("c"), ctx.id("d")],
            ));
            let elements = id_product.core.elements().as_ptr();
            reset_multi_element_array_clones();
            let factor = id_product.factor_range();
            assert_eq!(factor.core.elements().as_ptr(), elements);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(factor.at(0), ctx.id("c"));

            let mut left_values = Vec::with_capacity(16);
            left_values.extend([ctx.val(1), ctx.val(2), ctx.val(3)]);
            let left = MultiVal::new(SetSpace::anonymous(&ctx, 0, 3), left_values);
            let elements = left.core.elements().as_ptr();
            reset_multi_element_array_clones();
            let spliced = left.range_splice(
                1,
                MultiVal::new(
                    SetSpace::anonymous(&ctx, 0, 2),
                    vec![ctx.val(10), ctx.val(11)],
                ),
            );
            assert_eq!(spliced.core.elements().as_ptr(), elements);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(
                spliced
                    .iter()
                    .map(|value| value.to_i64().expect("integer"))
                    .collect::<Vec<_>>(),
                [1, 10, 11, 2, 3]
            );
        });
    }

    #[test]
    fn failed_multi_updates_leave_retained_siblings_unchanged() {
        Context::with(|ctx| {
            let space = SetSpace::anonymous(&ctx, 0, 2);
            let source = MultiVal::new(space.clone(), vec![ctx.val(3), ctx.val(5)]);
            let retained = source.clone();
            let retained_core = retained.core.allocation_ptr();
            let retained_elements = retained.core.elements().as_ptr();
            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            assert_panics(|| {
                let _ = source.set_at(2, 99_i64);
            });
            assert_eq!(retained.core.allocation_ptr(), retained_core);
            assert_eq!(retained.core.elements().as_ptr(), retained_elements);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(retained.at(0).to_i64(), Some(3));
            assert_eq!(retained.at(1).to_i64(), Some(5));

            let left_space = ctx
                .set_space(1, 2)
                .set_dim_name(crate::SetDim::Param, 0, "p");
            let right_space = ctx.set_space(2, 1);
            let left = MultiVal::new(left_space, vec![ctx.val(1), ctx.val(2)]);
            let right = MultiVal::new(right_space, vec![ctx.val(10)]);
            let retained_left = left.clone();
            let retained_right = right.clone();
            assert_panics(|| {
                let _ = left.range_splice(1, right);
            });
            assert_eq!(retained_left.len(), 2);
            assert_eq!(retained_left.at(0).to_i64(), Some(1));
            assert_eq!(retained_right.len(), 1);
            assert_eq!(retained_right.at(0).to_i64(), Some(10));

            let ids = MultiId::new(space, vec![ctx.id("left"), ctx.id("right")]);
            let retained_ids = ids.clone();
            reset_multi_element_array_clones();
            assert_panics(|| {
                let _ = ids.set_at(2, ctx.id("replacement"));
            });
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(retained_ids.at(0), ctx.id("left"));
            assert_eq!(retained_ids.at(1), ctx.id("right"));
        });
    }
}
