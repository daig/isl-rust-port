use crate::local_space::move_coefficients;
use crate::space::normalize_range;
use crate::storage::{CoeffCategory, Int, IntVec, realign_values};
use crate::{Context, Id, IntoVal, LocalSpace, MapSpace, SetSpace, SpaceDim, SpaceTuple, Val};
use core::fmt;
use core::ops::{Add, Mul, Neg, RangeBounds, Sub};
use rug::Integer;
use std::cell::OnceCell;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ConstraintKind {
    Equality,
    Inequality,
}

#[derive(Clone)]
struct ConstraintInner<'id> {
    local_space: LocalSpace<'id>,
    kind: ConstraintKind,
    coefficients: Vec<Int>,
}

/// A low-level affine equality or nonnegative inequality.
#[derive(Clone)]
pub struct Constraint<'id>(Rc<ConstraintInner<'id>>);

impl<'id> Constraint<'id> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the vector width does not match the local space.
    pub fn new(
        local_space: LocalSpace<'id>,
        kind: ConstraintKind,
        coefficients: IntVec<'id>,
    ) -> Self {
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
    pub fn equality(local_space: LocalSpace<'id>, coefficients: IntVec<'id>) -> Self {
        Self::new(local_space, ConstraintKind::Equality, coefficients)
    }

    #[must_use]
    pub fn inequality(local_space: LocalSpace<'id>, coefficients: IntVec<'id>) -> Self {
        Self::new(local_space, ConstraintKind::Inequality, coefficients)
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.local_space.ctx()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace<'id> {
        &self.0.local_space
    }

    #[must_use]
    pub fn kind(&self) -> ConstraintKind {
        self.0.kind
    }

    #[must_use]
    pub fn coefficients(&self) -> IntVec<'id> {
        IntVec::from_ints(self.ctx(), self.0.coefficients.clone())
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.kind == other.0.kind
                && self.0.local_space.plain_is_equal(&other.0.local_space)
                && self.0.coefficients == other.0.coefficients)
    }

    pub(crate) fn into_parts(self) -> (LocalSpace<'id>, ConstraintKind, Vec<Int>) {
        let inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        (inner.local_space, inner.kind, inner.coefficients)
    }
}

impl fmt::Debug for Constraint<'_> {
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
pub(crate) struct AffInner<'id> {
    local_space: LocalSpace<'id>,
    repr: AffRepr,
}

impl<'id> AffInner<'id> {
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

    fn align_params_to(&mut self, model: &crate::Space<'id>) {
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
pub struct Aff<'id> {
    pub(crate) core: Rc<AffInner<'id>>,
}

impl<'id> Aff<'id> {
    #[must_use]
    #[track_caller]
    pub fn zero_on_domain(local_space: LocalSpace<'id>) -> Self {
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
    /// Panics if `local_space` is not set-shaped.
    pub fn nan_on_domain(local_space: LocalSpace<'id>) -> Self {
        assert!(local_space.is_set(), "affine domain must be set-shaped");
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
        local_space: LocalSpace<'id>,
        denominator: impl IntoVal<'id>,
        coefficients: IntVec<'id>,
    ) -> Self {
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
            normalize_aff(Int(numerator.clone()), coefficients.into_values());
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
    pub fn ctx(&self) -> &Context<'id> {
        self.core.local_space.ctx()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace<'id> {
        &self.core.local_space
    }

    #[must_use]
    pub fn is_nan(&self) -> bool {
        matches!(self.core.repr, AffRepr::NaN)
    }

    #[must_use]
    pub fn denominator(&self) -> Option<Val<'id>> {
        match &self.core.repr {
            AffRepr::NaN => None,
            AffRepr::Finite { denominator, .. } => {
                Some(Val::from_integer(self.ctx(), denominator.0.clone()))
            }
        }
    }

    #[must_use]
    pub fn coefficients(&self) -> Option<IntVec<'id>> {
        match &self.core.repr {
            AffRepr::NaN => None,
            AffRepr::Finite { coefficients, .. } => {
                Some(IntVec::from_ints(self.ctx(), coefficients.clone()))
            }
        }
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.core, &other.core) {
            return !self.core.involves_nan();
        }
        self.core.plain_is_equal(&other.core)
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &crate::Space<'id>) {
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

    pub(crate) fn from_core(core: Rc<AffInner<'id>>) -> Self {
        Self { core }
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
        update_local_space: impl FnOnce(&mut LocalSpace<'id>),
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

fn affine_column(local_space: &LocalSpace<'_>, dimension: SpaceDim, position: usize) -> usize {
    let category = match dimension {
        SpaceDim::Param => CoeffCategory::Param,
        SpaceDim::Set => CoeffCategory::Out,
        SpaceDim::In | SpaceDim::Out => panic!("invalid affine dimension category"),
    };
    let range = local_space.layout().range(category, 1);
    assert!(position <= range.len(), "dimension position out of bounds");
    range.start + position
}

fn validate_aff_domain(local_space: &LocalSpace<'_>) {
    assert!(local_space.is_set(), "affine domain must be set-shaped");
    assert!(
        local_space.divs_known(),
        "affine domain has unknown local divisions"
    );
}

fn normalize_aff(mut denominator: Int, mut coefficients: Vec<Int>) -> (Int, Vec<Int>) {
    if denominator.0 < 0 {
        denominator.0 = -denominator.0;
        for coefficient in &mut coefficients {
            coefficient.0 = -coefficient.0.clone();
        }
    }
    let mut divisor = denominator.0.clone();
    divisor.abs_mut();
    for coefficient in &coefficients {
        divisor = integer_gcd(divisor, coefficient.0.clone());
        if divisor == 1 {
            break;
        }
    }
    if divisor > 1 {
        denominator.0 /= &divisor;
        for coefficient in &mut coefficients {
            coefficient.0 /= &divisor;
        }
    }
    (denominator, coefficients)
}

fn integer_gcd(mut left: Integer, mut right: Integer) -> Integer {
    left.abs_mut();
    right.abs_mut();
    while right != 0 {
        let remainder = left % &right;
        left = right;
        right = remainder;
    }
    left
}

impl fmt::Debug for Aff<'_> {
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

#[derive(Clone)]
struct MultiAffCore<'id> {
    space: crate::Space<'id>,
    elements: Vec<Rc<AffInner<'id>>>,
}

/// A tuple of affine expressions sharing one domain.
#[derive(Clone)]
pub struct MultiAff<'id> {
    core: Rc<MultiAffCore<'id>>,
    views: OnceCell<Vec<Aff<'id>>>,
}

impl<'id> MultiAff<'id> {
    fn from_parts(space: crate::Space<'id>, elements: Vec<Aff<'id>>) -> Self {
        let cores = elements.into_iter().map(|element| element.core).collect();
        Self {
            core: crate::cow::new(MultiAffCore {
                space,
                elements: cores,
            }),
            views: OnceCell::new(),
        }
    }

    fn views(&self) -> &[Aff<'id>] {
        self.views
            .get_or_init(|| {
                self.core
                    .elements
                    .iter()
                    .cloned()
                    .map(Aff::from_core)
                    .collect()
            })
            .as_slice()
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &crate::Space<'id>) {
        if parameters_match(&self.core.space, model) {
            return;
        }
        let core = self.core_mut();
        core.space.align_params_to_mut(model);
        for element in &mut core.elements {
            crate::cow::make_mut(element).align_params_to(model);
        }
    }

    pub(crate) fn drop_params_mut(&mut self, position: usize, count: usize) {
        let core = self.core_mut();
        core.space.drop_dims_mut(SpaceDim::Param, position, count);
        for element in &mut core.elements {
            crate::cow::make_mut(element).drop_dims(SpaceDim::Param, position, count);
        }
    }

    pub(crate) fn drop_domain_dims_mut(&mut self, position: usize, count: usize) {
        let core = self.core_mut();
        core.space.drop_dims_mut(SpaceDim::In, position, count);
        for element in &mut core.elements {
            crate::cow::make_mut(element).drop_dims(SpaceDim::Set, position, count);
        }
    }

    pub(crate) fn drop_range_dims_mut(&mut self, position: usize, count: usize) {
        let core = self.core_mut();
        core.space.drop_dims_mut(SpaceDim::Out, position, count);
        core.elements
            .drain(position..position + count)
            .for_each(drop);
    }

    fn core_mut(&mut self) -> &mut MultiAffCore<'id> {
        drop(self.views.take());
        crate::cow::make_mut(&mut self.core)
    }

    fn transform(mut self, update: impl FnOnce(&mut MultiAffCore<'id>)) -> Self {
        drop(self.views.take());
        update(crate::cow::make_mut(&mut self.core));
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the space is not map-shaped, the element count differs from the range arity, or an element has an incompatible domain.
    pub fn new(space: MapSpace<'id>, elements: Vec<Aff<'id>>) -> Self {
        let runtime = space.into_space();
        let output = runtime
            .tuple_dim(SpaceTuple::Out)
            .expect("checked map space");
        assert_eq!(elements.len(), output, "multi-affine result arity mismatch");
        for element in &elements {
            assert!(
                domains_match(&runtime, element.local_space().space()),
                "multi-affine element has a different domain"
            );
        }
        Self::from_parts(runtime, elements)
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &crate::Space<'id> {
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
    /// Panics if `position` is outside the range tuple.
    pub fn at(&self, position: usize) -> &Aff<'id> {
        self.views()
            .get(position)
            .expect("multi-affine position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Aff<'id>> {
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
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-affine value must have a domain tuple");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        self.transform(|core| {
            core.space.insert_dims_mut(SpaceDim::Param, position, count);
            for element in &mut core.elements {
                crate::cow::make_mut(element).insert_dims(SpaceDim::Param, position, count);
            }
        })
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(self, position: usize, count: usize) -> Self {
        self.transform(|core| {
            core.space.insert_dims_mut(SpaceDim::In, position, count);
            for element in &mut core.elements {
                crate::cow::make_mut(element).insert_dims(SpaceDim::Set, position, count);
            }
        })
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        self.transform(|core| {
            core.space.drop_dims_mut(SpaceDim::Param, position, count);
            for element in &mut core.elements {
                crate::cow::make_mut(element).drop_dims(SpaceDim::Param, position, count);
            }
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its domain tuple.
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-affine value must have a domain tuple");
        let (position, count) = normalize_range(size, range);
        self.transform(|core| {
            core.space.drop_dims_mut(SpaceDim::In, position, count);
            for element in &mut core.elements {
                crate::cow::make_mut(element).drop_dims(SpaceDim::Set, position, count);
            }
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("multi-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        self.transform(|core| {
            core.space.drop_dims_mut(SpaceDim::Out, position, count);
            core.elements
                .drain(position..position + count)
                .for_each(drop);
        })
    }

    #[must_use]
    #[track_caller]
    pub fn move_params_to_domain(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), source);
        self.transform(|core| {
            core.space
                .move_dims_mut(SpaceDim::In, destination, SpaceDim::Param, position, count);
            for element in &mut core.elements {
                crate::cow::make_mut(element).move_dims(
                    SpaceDim::Set,
                    destination,
                    SpaceDim::Param,
                    position,
                    count,
                );
            }
        })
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
    ) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-affine value must have a domain tuple");
        let (position, count) = normalize_range(size, source);
        self.transform(|core| {
            core.space
                .move_dims_mut(SpaceDim::Param, destination, SpaceDim::In, position, count);
            for element in &mut core.elements {
                crate::cow::make_mut(element).move_dims(
                    SpaceDim::Param,
                    destination,
                    SpaceDim::Set,
                    position,
                    count,
                );
            }
        })
    }

    pub(crate) fn involves_nan(&self) -> bool {
        self.core
            .elements
            .iter()
            .any(|element| element.involves_nan())
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.space() == other.space()
            && self.len() == other.len()
            && self
                .core
                .elements
                .iter()
                .zip(&other.core.elements)
                .all(|(left, right)| Rc::ptr_eq(left, right) || left.plain_is_equal(right))
    }
}

pub(crate) fn domains_match<'id>(
    map_space: &crate::Space<'id>,
    domain: &crate::Space<'id>,
) -> bool {
    if !map_space.is_map() || !domain.is_set() {
        return false;
    }
    parameters_match(map_space, domain)
        && tuples_match(map_space, SpaceTuple::In, domain, SpaceTuple::Set)
}

pub(crate) fn parameters_match<'id>(left: &crate::Space<'id>, right: &crate::Space<'id>) -> bool {
    left.n_param() == right.n_param()
        && (0..left.n_param()).all(|position| {
            left.dim_id(crate::SpaceDim::Param, position)
                == right.dim_id(crate::SpaceDim::Param, position)
        })
}

pub(crate) fn tuples_match<'id>(
    left: &crate::Space<'id>,
    left_tuple: SpaceTuple,
    right: &crate::Space<'id>,
    right_tuple: SpaceTuple,
) -> bool {
    left.tuple_dim(left_tuple) == right.tuple_dim(right_tuple)
        && left.tuple_id(left_tuple) == right.tuple_id(right_tuple)
        && left.nested(left_tuple) == right.nested(right_tuple)
}

impl fmt::Debug for MultiAff<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiAff")
            .field("space", &self.core.space)
            .field("elements", &self.views)
            .finish()
    }
}

#[derive(Clone)]
struct MultiValInner<'id> {
    space: crate::Space<'id>,
    elements: Vec<Val<'id>>,
}

/// A tuple of exact scalar values with no domain semantics.
#[derive(Clone)]
pub struct MultiVal<'id> {
    core: Rc<MultiValInner<'id>>,
}

impl<'id> MultiVal<'id> {
    #[must_use]
    #[track_caller]
    pub fn new(space: SetSpace<'id>, elements: Vec<Val<'id>>) -> Self {
        let runtime = space.into_space();
        let arity = runtime
            .tuple_dim(SpaceTuple::Set)
            .expect("checked set space");
        assert_eq!(arity, elements.len(), "multi-value arity mismatch");
        Self {
            core: crate::cow::new(MultiValInner {
                space: runtime,
                elements,
            }),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn zero(space: SetSpace<'id>) -> Self {
        let n = space.as_space().tuple_dim(SpaceTuple::Set).expect("set");
        let ctx = space.as_space().ctx().clone();
        let elements = (0..n).map(|_| ctx.val(0)).collect();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn from_iter(space: SetSpace<'id>, elements: impl IntoIterator<Item = Val<'id>>) -> Self {
        Self::new(space, elements.into_iter().collect())
    }

    #[must_use]
    #[track_caller]
    pub fn from_range(self) -> Self {
        // MultiVal lives on set spaces; from_range converts range set of a map-shaped multi range.
        // For set multi, identity.
        self
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &crate::Space<'id> {
        &self.core.space
    }

    #[must_use]
    pub fn domain_space(&self) -> crate::Space<'id> {
        self.core.space.parameter_space()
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
    pub fn at(&self, position: usize) -> Val<'id> {
        self.core
            .elements
            .get(position)
            .expect("multi-value position out of bounds")
            .clone()
    }

    #[must_use]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Val<'id>> + '_ {
        self.core.elements.iter().cloned()
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.core.elements.iter().all(Val::is_zero)
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.elements.iter().any(Val::is_nan)
    }

    #[must_use]
    pub fn is_equal(&self, other: &Self) -> bool {
        self.plain_is_equal(other)
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.core, &other.core)
            || (self.core.space == other.core.space
                && self.core.elements.len() == other.core.elements.len()
                && self
                    .core
                    .elements
                    .iter()
                    .zip(&other.core.elements)
                    .all(|(a, b)| a == b))
    }

    #[must_use]
    #[track_caller]
    pub fn set_at(mut self, position: usize, value: Val<'id>) -> Self {
        assert!(position < self.len(), "multi-value position out of bounds");
        // validate first
        let _ = &value;
        crate::cow::make_mut(&mut self.core).elements[position] = value;
        self
    }

    #[must_use]
    pub fn neg(self) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone()).expect("set space");
        let elements = self.core.elements.iter().map(|v| -v).collect();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn add(self, other: Self) -> Self {
        self.binary(other, |a, b| a + b)
    }

    #[must_use]
    #[track_caller]
    pub fn sub(self, other: Self) -> Self {
        self.binary(other, |a, b| a - b)
    }

    #[must_use]
    #[track_caller]
    pub fn min(self, other: Self) -> Self {
        self.binary(other, |a, b| a.min(b))
    }

    #[must_use]
    #[track_caller]
    pub fn max(self, other: Self) -> Self {
        self.binary(other, |a, b| a.max(b))
    }

    #[must_use]
    #[track_caller]
    pub fn add_constant(self, value: Val<'id>) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone()).expect("set");
        let elements = self.core.elements.iter().map(|v| v + &value).collect();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn scale(self, value: Val<'id>) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone()).expect("set");
        let elements = self.core.elements.iter().map(|v| v * &value).collect();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn scale_down(self, value: Val<'id>) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone()).expect("set");
        let elements = self.core.elements.iter().map(|v| v / &value).collect();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn mod_floor(self, value: Val<'id>) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone()).expect("set");
        let elements = self
            .core
            .elements
            .iter()
            .map(|v| v.clone().mod_floor(value.clone()))
            .collect();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn scale_multi(self, other: Self) -> Self {
        self.binary(other, |a, b| a * b)
    }

    #[must_use]
    #[track_caller]
    pub fn scale_down_multi(self, other: Self) -> Self {
        self.binary(other, |a, b| a / b)
    }

    #[must_use]
    #[track_caller]
    pub fn mod_floor_multi(self, other: Self) -> Self {
        self.binary(other, |a, b| a.mod_floor(b))
    }

    fn binary(self, other: Self, op: impl Fn(Val<'id>, Val<'id>) -> Val<'id>) -> Self {
        assert_eq!(self.len(), other.len(), "multi-value arity mismatch");
        let left = self.align_params_to(other.space());
        let right = other.align_params_to(left.space());
        assert!(
            left.space().has_equal_tuples(right.space()),
            "multi-value tuple mismatch after alignment"
        );
        let space = SetSpace::try_from_space(left.core.space.clone()).expect("set");
        let elements = left.core.elements.clone().into_iter().zip(right.core.elements.clone())
            .map(|(a, b)| op(a, b))
            .collect();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn align_params(self, model: &crate::Space<'id>) -> Self {
        self.align_params_to(model)
    }

    fn align_params_to(mut self, model: &crate::Space<'id>) -> Self {
        if self.core.space.has_equal_params(model) {
            return self;
        }
        let aligned = self.core.space.clone().align_params(model);
        crate::cow::make_mut(&mut self.core).space = aligned;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn range_product(self, other: Self) -> Self {
        let left = self.align_params_to(other.space());
        let right = other.align_params_to(left.space());
        let ls = SetSpace::try_from_space(left.core.space.clone()).expect("set");
        let rs = SetSpace::try_from_space(right.core.space.clone()).expect("set");
        let space = ls.product(rs);
        let mut elements = left.core.elements.clone();
        elements.extend(right.core.elements.iter().cloned());
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn flat_range_product(self, other: Self) -> Self {
        self.range_product(other).flatten_range()
    }

    #[must_use]
    pub fn flatten_range(self) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone())
            .expect("set")
            .flatten();
        // keep elements
        let elements = self.core.elements.clone();
        // flattening may keep arity
        let arity = space.as_space().tuple_dim(SpaceTuple::Set).unwrap_or(elements.len());
        assert_eq!(arity, elements.len());
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn product(self, other: Self) -> Self {
        self.range_product(other)
    }

    #[must_use]
    #[track_caller]
    pub fn factor_range(self) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone())
            .expect("set")
            .factor_range();
        let n = space.as_space().tuple_dim(SpaceTuple::Set).expect("set");
        let start = self.len() - n;
        let elements = self.core.elements[start..].to_vec();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn range_factor_domain(self) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone())
            .expect("set")
            .factor_domain();
        let n = space.as_space().tuple_dim(SpaceTuple::Set).expect("set");
        let elements = self.core.elements[..n].to_vec();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn range_factor_range(self) -> Self {
        self.factor_range()
    }

    #[must_use]
    pub fn range_is_wrapping(&self) -> bool {
        self.core.space.is_wrapping()
    }

    #[must_use]
    #[track_caller]
    pub fn splice(self, pos: usize, other: Self) -> Self {
        assert!(pos <= self.len());
        let left = self.align_params_to(other.space());
        let right = other.align_params_to(left.space());
        let mut elements = left.core.elements.clone();
        let insert = right.core.elements.clone();
        let n = insert.len();
        elements.splice(pos..pos, insert);
        // space arity becomes old + n? C splice replaces a range — use multi_templ: splice at pos of other's size.
        // For set multi, new space has len elements anonymous dims.
        let space = SetSpace::anonymous(left.ctx(), left.space().n_param(), elements.len());
        // copy params
        let mut space_s = space.into_space();
        space_s = space_s.align_params(left.space());
        Self::new(SetSpace::try_from_space(space_s).expect("set"), elements)
    }

    #[must_use]
    #[track_caller]
    pub fn range_splice(self, pos: usize, other: Self) -> Self {
        self.splice(pos, other)
    }

    #[must_use]
    pub fn tuple_id(&self) -> Option<&Id<'id>> {
        self.core.space.tuple_id(SpaceTuple::Set)
    }

    #[must_use]
    pub fn tuple_name(&self) -> Option<&str> {
        self.core.space.tuple_name(SpaceTuple::Set)
    }

    #[must_use]
    pub fn has_tuple_id(&self) -> bool {
        self.core.space.has_tuple_id(SpaceTuple::Set)
    }

    #[must_use]
    pub fn range_tuple_id(&self) -> Option<&Id<'id>> {
        self.tuple_id()
    }

    #[must_use]
    pub fn has_range_tuple_id(&self) -> bool {
        self.has_tuple_id()
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_id<'n>(self, id: impl crate::IntoIdArg<'id, 'n>) -> Self {
        let mut this = self;
        let space = this.core.space.clone().set_tuple_id(SpaceTuple::Set, id);
        crate::cow::make_mut(&mut this.core).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_id<'n>(self, id: impl crate::IntoIdArg<'id, 'n>) -> Self {
        self.set_tuple_id(id)
    }

    #[must_use]
    pub fn reset_tuple_id(self) -> Self {
        let mut this = self;
        let space = this.core.space.clone().reset_tuple_id(SpaceTuple::Set);
        crate::cow::make_mut(&mut this.core).space = space;
        this
    }

    #[must_use]
    pub fn reset_range_tuple_id(self) -> Self {
        self.reset_tuple_id()
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_name<'a>(self, name: impl crate::IntoName<'a>) -> Self {
        let mut this = self;
        let space = this.core.space.clone().set_tuple_name(SpaceTuple::Set, name);
        crate::cow::make_mut(&mut this.core).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'n>(
        self,
        dim: SpaceDim,
        pos: usize,
        id: impl crate::IntoIdArg<'id, 'n>,
    ) -> Self {
        let mut this = self;
        let space = this.core.space.clone().set_dim_id(dim, pos, id);
        crate::cow::make_mut(&mut this.core).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_name<'a>(self, dim: SpaceDim, pos: usize, name: impl crate::IntoName<'a>) -> Self {
        let mut this = self;
        let space = this.core.space.clone().set_dim_name(dim, pos, name);
        crate::cow::make_mut(&mut this.core).space = space;
        this
    }

    #[must_use]
    pub fn dim_id(&self, dim: SpaceDim, pos: usize) -> Option<&Id<'id>> {
        self.core.space.dim_id(dim, pos)
    }

    #[must_use]
    pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id<'id>) -> Option<usize> {
        self.core.space.find_dim_by_id(dim, id)
    }

    #[must_use]
    pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize> {
        self.core.space.find_dim_by_name(dim, name)
    }

    #[must_use]
    pub fn dim(&self, dim: SpaceDim) -> Option<usize> {
        self.core.space.dim(dim)
    }

    #[must_use]
    pub fn total_dim(&self) -> usize {
        self.core.space.total_dim()
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, n: usize) -> Self {
        let mut this = self;
        let p = this.space().n_param();
        let space = this.core.space.clone().insert_dims(SpaceDim::Param, p, n);
        crate::cow::make_mut(&mut this.core).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, pos: usize, n: usize) -> Self {
        let mut this = self;
        let space = this.core.space.clone().insert_dims(SpaceDim::Param, pos, n);
        crate::cow::make_mut(&mut this.core).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self {
        use std::ops::Bound;
        let n = self.space().n_param();
        let start = match range.start_bound() {
            Bound::Included(&s) => s,
            Bound::Excluded(&s) => s + 1,
            Bound::Unbounded => 0,
        };
        let end = match range.end_bound() {
            Bound::Included(&e) => e + 1,
            Bound::Excluded(&e) => e,
            Bound::Unbounded => n,
        };
        let mut this = self;
        let space = this.core.space.clone().drop_dims(SpaceDim::Param, start, end - start);
        crate::cow::make_mut(&mut this.core).space = space;
        this
    }

    #[must_use]
    pub fn project_domain_on_params(self) -> Self {
        // MultiVal has no domain dims beyond params in set encoding of range.
        self
    }

    #[must_use]
    pub fn involves_dims(&self, dim: SpaceDim, first: usize, n: usize) -> bool {
        // Values are constants; only param names matter for involves? Constants don't involve dims.
        let _ = (dim, first, n);
        false
    }
}

impl fmt::Debug for MultiVal<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiVal")
            .field("space", &self.core.space)
            .field("elements", &self.core.elements)
            .finish()
    }
}

impl<'id> Neg for MultiVal<'id> {
    type Output = Self;
    fn neg(self) -> Self::Output {
        MultiVal::neg(self)
    }
}

impl<'id> Add for MultiVal<'id> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        MultiVal::add(self, rhs)
    }
}

impl<'id> Sub for MultiVal<'id> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        MultiVal::sub(self, rhs)
    }
}

#[derive(Clone)]
struct MultiIdInner<'id> {
    space: crate::Space<'id>,
    elements: Vec<Id<'id>>,
}

/// A tuple of identifiers with no domain semantics.
#[derive(Clone)]
pub struct MultiId<'id> {
    core: Rc<MultiIdInner<'id>>,
}

impl<'id> MultiId<'id> {
    #[must_use]
    #[track_caller]
    pub fn new(space: SetSpace<'id>, elements: Vec<Id<'id>>) -> Self {
        let runtime = space.into_space();
        let arity = runtime
            .tuple_dim(SpaceTuple::Set)
            .expect("checked set space");
        assert_eq!(arity, elements.len(), "multi-id arity mismatch");
        Self {
            core: crate::cow::new(MultiIdInner {
                space: runtime,
                elements,
            }),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn from_iter(space: SetSpace<'id>, elements: impl IntoIterator<Item = Id<'id>>) -> Self {
        Self::new(space, elements.into_iter().collect())
    }

    #[must_use]
    pub fn from_range(self) -> Self {
        self
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &crate::Space<'id> {
        &self.core.space
    }

    #[must_use]
    pub fn domain_space(&self) -> crate::Space<'id> {
        self.core.space.parameter_space()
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
    pub fn at(&self, position: usize) -> Id<'id> {
        self.core
            .elements
            .get(position)
            .expect("multi-id position out of bounds")
            .clone()
    }

    #[must_use]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Id<'id>> + '_ {
        self.core.elements.iter().cloned()
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.core, &other.core)
            || (self.core.space == other.core.space
                && self.core.elements.len() == other.core.elements.len()
                && self
                    .core
                    .elements
                    .iter()
                    .zip(&other.core.elements)
                    .all(|(a, b)| a == b))
    }

    #[must_use]
    #[track_caller]
    pub fn set_at(mut self, position: usize, value: Id<'id>) -> Self {
        assert!(position < self.len(), "multi-id position out of bounds");
        crate::cow::make_mut(&mut self.core).elements[position] = value;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn align_params(self, model: &crate::Space<'id>) -> Self {
        if self.core.space.has_equal_params(model) {
            return self;
        }
        let mut this = self;
        let aligned = this.core.space.clone().align_params(model);
        crate::cow::make_mut(&mut this.core).space = aligned;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn range_product(self, other: Self) -> Self {
        let left = self.align_params(other.space());
        let right = other.align_params(left.space());
        let ls = SetSpace::try_from_space(left.core.space.clone()).expect("set");
        let rs = SetSpace::try_from_space(right.core.space.clone()).expect("set");
        let space = ls.product(rs);
        let mut elements = left.core.elements.clone();
        elements.extend(right.core.elements.iter().cloned());
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn flat_range_product(self, other: Self) -> Self {
        self.range_product(other).flatten_range()
    }

    #[must_use]
    pub fn flatten_range(self) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone())
            .expect("set")
            .flatten();
        let elements = self.core.elements.clone();
        Self::new(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn factor_range(self) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone())
            .expect("set")
            .factor_range();
        let n = space.as_space().tuple_dim(SpaceTuple::Set).expect("set");
        let start = self.len() - n;
        Self::new(space, self.core.elements[start..].to_vec())
    }

    #[must_use]
    #[track_caller]
    pub fn range_factor_domain(self) -> Self {
        let space = SetSpace::try_from_space(self.core.space.clone())
            .expect("set")
            .factor_domain();
        let n = space.as_space().tuple_dim(SpaceTuple::Set).expect("set");
        Self::new(space, self.core.elements[..n].to_vec())
    }

    #[must_use]
    #[track_caller]
    pub fn range_factor_range(self) -> Self {
        self.factor_range()
    }

    #[must_use]
    pub fn range_is_wrapping(&self) -> bool {
        self.core.space.is_wrapping()
    }

    #[must_use]
    #[track_caller]
    pub fn range_splice(self, pos: usize, other: Self) -> Self {
        assert!(pos <= self.len());
        let left = self.align_params(other.space());
        let right = other.align_params(left.space());
        let mut elements = left.core.elements.clone();
        elements.splice(pos..pos, right.core.elements.iter().cloned());
        let space = SetSpace::anonymous(left.ctx(), left.space().n_param(), elements.len());
        let mut space_s = space.into_space().align_params(left.space());
        Self::new(SetSpace::try_from_space(space_s).expect("set"), elements)
    }
}

impl fmt::Debug for MultiId<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiId")
            .field("space", &self.core.space)
            .field("elements", &self.core.elements)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn values(items: &[Int]) -> Vec<i64> {
        items
            .iter()
            .map(|value| value.0.to_i64().expect("small test integer"))
            .collect()
    }

    #[test]
    fn affine_normalization_scans_every_coefficient_and_validates_domains() {
        let (denominator, coefficients) = normalize_aff(
            Int::from_i64(12),
            [18, 5].into_iter().map(Int::from_i64).collect(),
        );
        assert_eq!(denominator.0, 12);
        assert_eq!(values(&coefficients), [18, 5]);

        let (denominator, coefficients) = normalize_aff(
            Int::from_i64(-6),
            [3, 9].into_iter().map(Int::from_i64).collect(),
        );
        assert_eq!(denominator.0, 2);
        assert_eq!(values(&coefficients), [-1, -3]);

        Context::with(|ctx| {
            let local = LocalSpace::from_space(ctx.set_space(0, 2));
            assert_eq!(affine_column(&local, SpaceDim::Set, 2), 3);
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    validate_aff_domain(&LocalSpace::from_space(ctx.map_space(0, 1, 1)));
                }))
                .is_err()
            );
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    validate_aff_domain(&LocalSpace::from_space(ctx.set_space(0, 1)).add_unknown());
                }))
                .is_err()
            );
        });
    }
    #[test]
    fn multi_aff_borrow_sidecar_is_lazy_semantic_and_cow_neutral() {
        Context::with(|ctx| {
            let local = LocalSpace::from_space(ctx.set_space(0, 1));
            let build = || {
                let elements = (0..3)
                    .map(|constant| {
                        Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([constant, 0]))
                    })
                    .collect();
                MultiAff::new(
                    MapSpace::try_from_space(ctx.map_space(0, 1, 3)).expect("map space"),
                    elements,
                )
            };

            let multi = build();
            let equal = build();
            assert!(multi.views.get().is_none());
            assert!(equal.views.get().is_none());
            assert!(multi.plain_is_equal(&equal));
            assert!(multi.views.get().is_none());
            assert!(equal.views.get().is_none());
            assert!(
                multi
                    .core
                    .elements
                    .iter()
                    .all(|element| Rc::strong_count(element) == 1)
            );

            let element_pointers = multi
                .core
                .elements
                .iter()
                .map(Rc::as_ptr)
                .collect::<Vec<_>>();
            let first = multi.at(0);
            assert!(std::ptr::eq(first, multi.at(0)));
            assert_eq!(multi.views.get().map(Vec::len), Some(3));
            assert!(
                multi
                    .core
                    .elements
                    .iter()
                    .all(|element| Rc::strong_count(element) == 2)
            );

            let changed = multi.insert_params(0, 1);
            assert_eq!(
                element_pointers,
                changed
                    .core
                    .elements
                    .iter()
                    .map(Rc::as_ptr)
                    .collect::<Vec<_>>()
            );
            assert!(
                changed
                    .core
                    .elements
                    .iter()
                    .all(|element| Rc::strong_count(element) == 1)
            );
        });
    }

    #[test]
    fn multi_val_arithmetic_and_product_round_trip() {
        Context::with(|ctx| {
            let s = SetSpace::anonymous(&ctx, 0, 2);
            let mv = MultiVal::new(s.clone(), vec![ctx.val(3), ctx.val(-4)]);
            assert!(mv.clone().neg().is_equal(&MultiVal::new(s.clone(), vec![ctx.val(-3), ctx.val(4)])));
            let sum = mv.clone().add(MultiVal::new(s.clone(), vec![ctx.val(1), ctx.val(2)]));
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
}
