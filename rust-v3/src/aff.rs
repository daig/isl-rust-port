use crate::local_space::move_coefficients;
use crate::math::seq;
use crate::space::normalize_range;
use crate::storage::{CoeffCategory, Int, IntVec, realign_values};
use crate::{Context, Id, IntoVal, LocalSpace, MapSpace, SetSpace, SpaceDim, SpaceTuple, Val};
use core::fmt;
use core::ops::{Add, Mul, Neg, RangeBounds, Sub};
use std::cell::OnceCell;
use std::rc::Rc;

#[cfg(test)]
thread_local! {
    static MULTI_ELEMENT_ARRAY_CLONES: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn record_multi_element_array_clone() {
    MULTI_ELEMENT_ARRAY_CLONES.with(|clones| clones.set(clones.get() + 1));
}

#[cfg(test)]
fn reset_multi_element_array_clones() {
    MULTI_ELEMENT_ARRAY_CLONES.with(|clones| clones.set(0));
}

#[cfg(test)]
fn multi_element_array_clones() -> usize {
    MULTI_ELEMENT_ARRAY_CLONES.with(std::cell::Cell::get)
}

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
    /// Panics if `local_space` is not set-shaped or has unknown local divisions.
    pub fn nan_on_domain(local_space: LocalSpace<'id>) -> Self {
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
        seq::neg(&mut coefficients);
    }
    let divisor = seq::gcd_with(&denominator, &coefficients);
    if divisor.0 > 1 {
        seq::scale_down(std::slice::from_mut(&mut denominator), &divisor);
        seq::scale_down(&mut coefficients, &divisor);
    }
    (denominator, coefficients)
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
        ensure_expression_domain_tuple(&mut core.space);
        core.space.drop_dims_mut(SpaceDim::In, position, count);
        for element in &mut core.elements {
            crate::cow::make_mut(element).drop_dims(SpaceDim::Set, position, count);
        }
    }

    pub(crate) fn drop_range_dims_mut(&mut self, position: usize, count: usize) {
        let core = self.core_mut();
        let dimension = multi_result_dim(&core.space);
        core.space.drop_dims_mut(dimension, position, count);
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
    pub fn new_in_space(runtime: crate::Space<'id>, elements: Vec<Aff<'id>>) -> Self {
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
    /// Panics if the resulting dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self.space().dim(SpaceDim::In).unwrap_or(0);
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
            ensure_expression_domain_tuple(&mut core.space);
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
    /// Panics if `range` is outside its domain tuple.
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).unwrap_or(0);
        let (position, count) = normalize_range(size, range);
        self.transform(|core| {
            ensure_expression_domain_tuple(&mut core.space);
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
    /// Panics if `range` is outside its range tuple.
    pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(multi_result_dim(self.space()))
            .expect("multi-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        self.transform(|core| {
            let dimension = multi_result_dim(&core.space);
            core.space.drop_dims_mut(dimension, position, count);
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
            ensure_expression_domain_tuple(&mut core.space);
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
    /// Panics if either source or destination is out of bounds.
    pub fn move_domain_to_params(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let size = self.space().dim(SpaceDim::In).unwrap_or(0);
        let (position, count) = normalize_range(size, source);
        self.transform(|core| {
            ensure_expression_domain_tuple(&mut core.space);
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
    parameters_match(map_space, domain)
        && if map_space.is_map() {
            domain.is_set() && tuples_match(map_space, SpaceTuple::In, domain, SpaceTuple::Set)
        } else {
            domain.is_params()
        }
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
    left.tuple_is_equal(left_tuple, right, right_tuple)
}

/// The full space of a scalar expression has one result coordinate.
/// With an absent input tuple (parameter-only domain), it is set-shaped.
pub(crate) fn scalar_expression_space(domain: crate::Space<'_>) -> crate::Space<'_> {
    let space = domain.from_domain_raw();
    let dimension = multi_result_dim(&space);
    space.insert_dims(dimension, 0, 1)
}

/// Extract the domain of an expression, including parameter-only domains.
pub(crate) fn expression_domain_space<'id>(space: &crate::Space<'id>) -> crate::Space<'id> {
    if space.is_map() {
        space.clone().domain_raw()
    } else {
        space.clone().params()
    }
}

/// Domain-dimension surgery may introduce an input tuple into a set-shaped
/// expression; its existing set tuple becomes the output tuple.
pub(crate) fn ensure_expression_domain_tuple(space: &mut crate::Space<'_>) {
    if space.is_set() {
        if space.is_params() {
            *space = crate::SetSpace::set_from_params(space.clone()).into_space();
        }
        *space = space.clone().from_range_raw();
    }
}

impl fmt::Debug for MultiAff<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiAff")
            .field("space", &self.core.space)
            .field("elements", &self.views)
            .finish()
    }
}

pub(crate) fn multi_result_tuple(space: &crate::Space<'_>) -> SpaceTuple {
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

pub(crate) fn multi_result_dim(space: &crate::Space<'_>) -> SpaceDim {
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

fn multi_normalize_tuple(space: &crate::Space<'_>, tuple: SpaceTuple) -> SpaceTuple {
    match (space.is_set(), tuple) {
        (true, SpaceTuple::Out) => SpaceTuple::Set,
        (false, SpaceTuple::Set) if space.is_map() => SpaceTuple::Out,
        _ => tuple,
    }
}

fn multi_normalize_dim(space: &crate::Space<'_>, dim: SpaceDim) -> SpaceDim {
    match (space.is_set(), dim) {
        (true, SpaceDim::Out) => SpaceDim::Set,
        (false, SpaceDim::Set) if space.is_map() => SpaceDim::Out,
        _ => dim,
    }
}

fn multi_dim(space: &crate::Space<'_>, dim: SpaceDim) -> usize {
    let dim = multi_normalize_dim(space, dim);
    if space.is_set() && dim == SpaceDim::In {
        0
    } else {
        space
            .dim(dim)
            .expect("dimension category is invalid for this multi space")
    }
}

fn multi_result_len(space: &crate::Space<'_>) -> usize {
    multi_dim(space, multi_result_dim(space))
}

fn multi_domain_space<'id>(space: &crate::Space<'id>) -> crate::Space<'id> {
    if space.is_map() {
        space.clone().domain_raw()
    } else {
        assert!(
            space.is_set(),
            "multi space must be set-shaped or map-shaped"
        );
        space.clone().params()
    }
}

fn multi_range_product_space<'id>(
    left: crate::Space<'id>,
    right: crate::Space<'id>,
) -> crate::Space<'id> {
    assert_eq!(
        left.is_set(),
        right.is_set(),
        "range product requires two set spaces or two map spaces"
    );
    if left.is_set() {
        SetSpace::try_from_space(left)
            .expect("set space")
            .product(SetSpace::try_from_space(right).expect("set space"))
            .into_space()
    } else {
        MapSpace::try_from_space(left)
            .expect("map space")
            .range_product(MapSpace::try_from_space(right).expect("map space"))
            .into_space()
    }
}

fn multi_product_space<'id>(
    left: crate::Space<'id>,
    right: crate::Space<'id>,
) -> crate::Space<'id> {
    assert_eq!(
        left.is_set(),
        right.is_set(),
        "product requires two set spaces or two map spaces"
    );
    if left.is_set() {
        SetSpace::try_from_space(left)
            .expect("set space")
            .product(SetSpace::try_from_space(right).expect("set space"))
            .into_space()
    } else {
        MapSpace::try_from_space(left)
            .expect("map space")
            .product(MapSpace::try_from_space(right).expect("map space"))
            .into_space()
    }
}

fn multi_flatten_range_space(space: crate::Space<'_>) -> crate::Space<'_> {
    if space.is_set() {
        SetSpace::try_from_space(space)
            .expect("set space")
            .flatten()
            .into_space()
    } else {
        MapSpace::try_from_space(space)
            .expect("map space")
            .flatten_range()
            .into_space()
    }
}

fn multi_factor_range_space(space: crate::Space<'_>) -> crate::Space<'_> {
    assert!(
        space.is_set(),
        "factor_range requires a wrapped set result space"
    );
    SetSpace::try_from_space(space)
        .expect("set space")
        .factor_range()
        .into_space()
}

fn multi_range_factor_domain_space(space: crate::Space<'_>) -> crate::Space<'_> {
    assert!(
        space.is_map(),
        "range_factor_domain requires a map result space"
    );
    MapSpace::try_from_space(space)
        .expect("map space")
        .range_factor_domain()
        .into_space()
}

fn multi_range_factor_range_space(space: crate::Space<'_>) -> crate::Space<'_> {
    assert!(
        space.is_map(),
        "range_factor_range requires a map result space"
    );
    MapSpace::try_from_space(space)
        .expect("map space")
        .range_factor_range()
        .into_space()
}

fn multi_range_is_wrapping(space: &crate::Space<'_>) -> bool {
    space.is_map() && space.range_is_wrapping()
}

fn multi_insert_domain_space(
    mut space: crate::Space<'_>,
    position: usize,
    count: usize,
    force_map: bool,
) -> crate::Space<'_> {
    if count == 0 {
        if space.is_map()
            && !space.has_tuple_id(SpaceTuple::In)
            && space.nested(SpaceTuple::In).is_none()
        {
            return space;
        }
    } else {
        let current = multi_dim(&space, SpaceDim::In);
        assert!(position <= current, "dimension position out of bounds");
    }
    if space.is_set() && (force_map || count != 0) {
        space = space.from_range_raw();
    }
    if space.is_set() {
        space
    } else {
        space.insert_dims(SpaceDim::In, position, count)
    }
}

struct MultiValInner<'id> {
    space: crate::Space<'id>,
    elements: Vec<Val<'id>>,
}

impl Clone for MultiValInner<'_> {
    fn clone(&self) -> Self {
        #[cfg(test)]
        record_multi_element_array_clone();
        Self {
            space: self.space.clone(),
            elements: self.elements.clone(),
        }
    }
}

/// A tuple of exact scalar values with no domain semantics.
#[derive(Clone)]
pub struct MultiVal<'id> {
    core: Rc<MultiValInner<'id>>,
}

impl<'id> MultiVal<'id> {
    fn from_parts(space: crate::Space<'id>, elements: Vec<Val<'id>>) -> Self {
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
            core: crate::cow::new(MultiValInner { space, elements }),
        }
    }

    fn into_parts(self) -> (crate::Space<'id>, Vec<Val<'id>>) {
        let inner = match Rc::try_unwrap(self.core) {
            Ok(inner) => inner,
            Err(shared) => (*shared).clone(),
        };
        (inner.space, inner.elements)
    }

    fn map_elements(mut self, op: impl FnMut(Val<'id>) -> Val<'id>) -> Self {
        let inner = crate::cow::make_mut(&mut self.core);
        let elements = core::mem::take(&mut inner.elements);
        inner.elements = elements.into_iter().map(op).collect();
        self
    }

    #[must_use]
    #[track_caller]
    pub fn new(space: SetSpace<'id>, elements: Vec<Val<'id>>) -> Self {
        Self::from_parts(space.into_space(), elements)
    }

    #[must_use]
    #[track_caller]
    pub fn zero(space: SetSpace<'id>) -> Self {
        let n = multi_result_len(space.as_space());
        let ctx = space.as_space().ctx().clone();
        Self::new(space, (0..n).map(|_| ctx.val(0)).collect())
    }

    #[must_use]
    #[track_caller]
    pub fn from_iter(space: SetSpace<'id>, elements: impl IntoIterator<Item = Val<'id>>) -> Self {
        Self::new(space, elements.into_iter().collect())
    }

    #[must_use]
    #[track_caller]
    pub fn from_range(mut self) -> Self {
        assert!(
            self.core.space.is_set(),
            "from_range requires a set multi-value"
        );
        let space = self.core.space.clone().from_range_raw();
        crate::cow::make_mut(&mut self.core).space = space;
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
        multi_domain_space(&self.core.space)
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
        if Rc::ptr_eq(&self.core, &other.core) {
            return !self.involves_nan();
        }
        self.core.space == other.core.space
            && self.core.elements.len() == other.core.elements.len()
            && self
                .core
                .elements
                .iter()
                .zip(&other.core.elements)
                .all(|(a, b)| a == b)
    }

    #[must_use]
    #[track_caller]
    pub fn set_at(mut self, position: usize, value: impl IntoVal<'id>) -> Self {
        assert!(position < self.len(), "multi-value position out of bounds");
        let value = value.into_val(self.ctx());
        crate::cow::make_mut(&mut self.core).elements[position] = value;
        self
    }

    #[must_use]
    pub fn neg(self) -> Self {
        self.map_elements(Neg::neg)
    }

    #[must_use]
    #[track_caller]
    pub fn add(self, other: Self) -> Self {
        self.binary(other, Add::add)
    }

    #[must_use]
    #[track_caller]
    pub fn sub(self, other: Self) -> Self {
        self.binary(other, Sub::sub)
    }

    #[must_use]
    #[track_caller]
    pub fn min(self, other: Self) -> Self {
        self.binary(other, Val::min)
    }

    #[must_use]
    #[track_caller]
    pub fn max(self, other: Self) -> Self {
        self.binary(other, Val::max)
    }

    #[must_use]
    #[track_caller]
    pub fn add_constant(self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx());
        self.map_elements(|element| element + &value)
    }

    #[must_use]
    #[track_caller]
    pub fn scale(self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx());
        self.map_elements(|element| element * &value)
    }

    #[must_use]
    #[track_caller]
    pub fn scale_down(self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx());
        self.map_elements(|element| element / &value)
    }

    #[must_use]
    #[track_caller]
    pub fn mod_floor(self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx());
        self.map_elements(|element| element.mod_floor(value.clone()))
    }

    #[must_use]
    #[track_caller]
    pub fn scale_multi(self, other: Self) -> Self {
        self.binary(other, Mul::mul)
    }

    #[must_use]
    #[track_caller]
    pub fn scale_down_multi(self, other: Self) -> Self {
        self.binary(other, core::ops::Div::div)
    }

    #[must_use]
    #[track_caller]
    pub fn mod_floor_multi(self, other: Self) -> Self {
        self.binary(other, Val::mod_floor)
    }

    fn binary(mut self, other: Self, op: impl Fn(Val<'id>, Val<'id>) -> Val<'id>) -> Self {
        assert_eq!(self.len(), other.len(), "multi-value arity mismatch");
        self = self.align_params_to(other.space());
        let other = other.align_params_to(self.space());
        assert_eq!(
            self.core.space, other.core.space,
            "multi-value spaces differ after alignment"
        );
        let (_, right) = other.into_parts();
        let inner = crate::cow::make_mut(&mut self.core);
        let left = core::mem::take(&mut inner.elements);
        inner.elements = left
            .into_iter()
            .zip(right)
            .map(|(left, right)| op(left, right))
            .collect();
        self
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
        let result_dim = multi_result_dim(&self.core.space);
        let aligned = self
            .core
            .space
            .clone()
            .align_params(model)
            .reset_dim_ids(result_dim);
        crate::cow::make_mut(&mut self.core).space = aligned;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn range_product(self, other: Self) -> Self {
        let left = self.align_params_to(other.space());
        let right = other.align_params_to(left.space());
        let space = multi_range_product_space(left.space().clone(), right.space().clone());
        let (_, mut elements) = left.into_parts();
        let (_, right_elements) = right.into_parts();
        elements.extend(right_elements);
        Self::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn flat_range_product(self, other: Self) -> Self {
        self.range_product(other).flatten_range()
    }

    #[must_use]
    pub fn flatten_range(self) -> Self {
        let (space, elements) = self.into_parts();
        Self::from_parts(multi_flatten_range_space(space), elements)
    }

    #[must_use]
    #[track_caller]
    pub fn product(self, other: Self) -> Self {
        let left = self.align_params_to(other.space());
        let right = other.align_params_to(left.space());
        let space = multi_product_space(left.space().clone(), right.space().clone());
        let (_, mut elements) = left.into_parts();
        let (_, right_elements) = right.into_parts();
        elements.extend(right_elements);
        Self::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn factor_range(self) -> Self {
        let (space, mut elements) = self.into_parts();
        let space = multi_factor_range_space(space);
        let keep = multi_result_len(&space);
        let start = elements.len() - keep;
        drop(elements.drain(..start));
        Self::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn range_factor_domain(self) -> Self {
        let (space, mut elements) = self.into_parts();
        let space = multi_range_factor_domain_space(space);
        let keep = multi_result_len(&space);
        elements.truncate(keep);
        Self::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn range_factor_range(self) -> Self {
        let (space, mut elements) = self.into_parts();
        let space = multi_range_factor_range_space(space);
        let keep = multi_result_len(&space);
        let start = elements.len() - keep;
        drop(elements.drain(..start));
        Self::from_parts(space, elements)
    }

    #[must_use]
    pub fn range_is_wrapping(&self) -> bool {
        multi_range_is_wrapping(&self.core.space)
    }

    #[must_use]
    #[track_caller]
    pub fn range_splice(self, position: usize, other: Self) -> Self {
        assert!(
            position <= self.len(),
            "range splice position out of bounds"
        );
        let (space, mut prefix_elements) = self.into_parts();
        let result_dim = multi_result_dim(&space);
        let len = prefix_elements.len();
        let prefix_space = space
            .clone()
            .drop_dims(result_dim, position, len - position);
        let suffix_space = space.drop_dims(result_dim, 0, position);
        let suffix_elements = prefix_elements.split_off(position);
        Self::from_parts(prefix_space, prefix_elements)
            .flat_range_product(other)
            .flat_range_product(Self::from_parts(suffix_space, suffix_elements))
    }

    #[must_use]
    #[track_caller]
    pub fn splice(self, domain_position: usize, range_position: usize, other: Self) -> Self {
        let left_domain = multi_dim(self.space(), SpaceDim::In);
        let right_domain = multi_dim(other.space(), SpaceDim::In);
        assert!(
            domain_position <= left_domain,
            "domain splice position out of bounds"
        );
        assert!(
            range_position <= self.len(),
            "range splice position out of bounds"
        );
        let left_space =
            multi_insert_domain_space(self.space().clone(), domain_position, right_domain, true);
        let right_space = multi_insert_domain_space(
            other.space().clone(),
            right_domain,
            left_domain - domain_position,
            true,
        );
        let right_space = multi_insert_domain_space(right_space, 0, domain_position, true);
        let (_, left_elements) = self.into_parts();
        let (_, right_elements) = other.into_parts();
        Self::from_parts(left_space, left_elements).range_splice(
            range_position,
            Self::from_parts(right_space, right_elements),
        )
    }

    #[must_use]
    pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id<'id>> {
        self.core
            .space
            .tuple_id(multi_normalize_tuple(&self.core.space, tuple))
    }

    #[must_use]
    pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.core
            .space
            .tuple_name(multi_normalize_tuple(&self.core.space, tuple))
    }

    #[must_use]
    pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool {
        self.tuple_id(tuple).is_some()
    }

    #[must_use]
    pub fn range_tuple_id(&self) -> Option<&Id<'id>> {
        self.core
            .space
            .tuple_id(multi_result_tuple(&self.core.space))
    }

    #[must_use]
    pub fn has_range_tuple_id(&self) -> bool {
        self.range_tuple_id().is_some()
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_id<'n>(
        mut self,
        tuple: SpaceTuple,
        id: impl crate::IntoIdArg<'id, 'n>,
    ) -> Self {
        let tuple = multi_normalize_tuple(&self.core.space, tuple);
        let space = self.core.space.clone().set_tuple_id(tuple, id);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_id<'n>(mut self, id: impl crate::IntoIdArg<'id, 'n>) -> Self {
        let tuple = multi_result_tuple(&self.core.space);
        let space = self.core.space.clone().set_tuple_id(tuple, id);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn reset_tuple_id(mut self, tuple: SpaceTuple) -> Self {
        let tuple = multi_normalize_tuple(&self.core.space, tuple);
        let space = self.core.space.clone().reset_tuple_id(tuple);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    pub fn reset_range_tuple_id(mut self) -> Self {
        let tuple = multi_result_tuple(&self.core.space);
        let space = self.core.space.clone().reset_tuple_id(tuple);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_name<'a>(mut self, tuple: SpaceTuple, name: impl crate::IntoName<'a>) -> Self {
        let tuple = multi_normalize_tuple(&self.core.space, tuple);
        let space = self.core.space.clone().set_tuple_name(tuple, name);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'n>(
        mut self,
        dim: SpaceDim,
        position: usize,
        id: impl crate::IntoIdArg<'id, 'n>,
    ) -> Self {
        let dim = multi_normalize_dim(&self.core.space, dim);
        let space = self.core.space.clone().set_dim_id(dim, position, id);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_name<'a>(
        mut self,
        dim: SpaceDim,
        position: usize,
        name: impl crate::IntoName<'a>,
    ) -> Self {
        let dim = multi_normalize_dim(&self.core.space, dim);
        let space = self.core.space.clone().set_dim_name(dim, position, name);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    pub fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id<'id>> {
        self.core
            .space
            .dim_id(multi_normalize_dim(&self.core.space, dim), position)
    }

    #[must_use]
    pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id<'id>) -> Option<usize> {
        self.core
            .space
            .find_dim_by_id(multi_normalize_dim(&self.core.space, dim), id)
    }

    #[must_use]
    pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize> {
        self.core
            .space
            .find_dim_by_name(multi_normalize_dim(&self.core.space, dim), name)
    }

    #[must_use]
    pub fn dim(&self, dim: SpaceDim) -> usize {
        multi_dim(&self.core.space, dim)
    }

    #[must_use]
    pub fn total_dim(&self) -> usize {
        self.core.space.total_dim()
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.core.space.n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(mut self, position: usize, count: usize) -> Self {
        let space = self
            .core
            .space
            .clone()
            .insert_dims(SpaceDim::Param, position, count);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = multi_dim(&self.core.space, SpaceDim::In);
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(mut self, position: usize, count: usize) -> Self {
        let space = multi_insert_domain_space(self.core.space.clone(), position, count, true);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.core.space.n_param(), range);
        let space = self
            .core
            .space
            .clone()
            .drop_dims(SpaceDim::Param, position, count);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_domain(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = multi_dim(&self.core.space, SpaceDim::In);
        let (position, count) = normalize_range(size, range);
        if self.core.space.is_set() {
            return self;
        }
        let space = self
            .core
            .space
            .clone()
            .drop_dims(SpaceDim::In, position, count);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_range(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.len(), range);
        let result_dim = multi_result_dim(&self.core.space);
        let space = self
            .core
            .space
            .clone()
            .drop_dims(result_dim, position, count);
        let inner = crate::cow::make_mut(&mut self.core);
        inner.space = space;
        inner
            .elements
            .drain(position..position + count)
            .for_each(drop);
        self
    }

    #[must_use]
    pub fn project_domain_on_params(mut self) -> Self {
        if self.core.space.is_set() {
            return self;
        }
        let space = self
            .core
            .space
            .clone()
            .range_raw()
            .reset_dim_ids(SpaceDim::Set);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn involves_dims(&self, dim: SpaceDim, range: impl RangeBounds<usize>) -> bool {
        let _ = normalize_range(multi_dim(&self.core.space, dim), range);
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

struct MultiIdInner<'id> {
    space: crate::Space<'id>,
    elements: Vec<Id<'id>>,
}

impl Clone for MultiIdInner<'_> {
    fn clone(&self) -> Self {
        #[cfg(test)]
        record_multi_element_array_clone();
        Self {
            space: self.space.clone(),
            elements: self.elements.clone(),
        }
    }
}

/// A tuple of identifiers with no domain semantics.
#[derive(Clone)]
pub struct MultiId<'id> {
    core: Rc<MultiIdInner<'id>>,
}

impl<'id> MultiId<'id> {
    fn from_parts(space: crate::Space<'id>, elements: Vec<Id<'id>>) -> Self {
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
            core: crate::cow::new(MultiIdInner { space, elements }),
        }
    }

    fn into_parts(self) -> (crate::Space<'id>, Vec<Id<'id>>) {
        let inner = match Rc::try_unwrap(self.core) {
            Ok(inner) => inner,
            Err(shared) => (*shared).clone(),
        };
        (inner.space, inner.elements)
    }

    #[must_use]
    #[track_caller]
    pub fn new(space: SetSpace<'id>, elements: Vec<Id<'id>>) -> Self {
        Self::from_parts(space.into_space(), elements)
    }

    #[must_use]
    #[track_caller]
    pub fn from_iter(space: SetSpace<'id>, elements: impl IntoIterator<Item = Id<'id>>) -> Self {
        Self::new(space, elements.into_iter().collect())
    }

    #[must_use]
    #[track_caller]
    pub fn from_range(mut self) -> Self {
        assert!(
            self.core.space.is_set(),
            "from_range requires a set multi-id"
        );
        let space = self.core.space.clone().from_range_raw();
        crate::cow::make_mut(&mut self.core).space = space;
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
        multi_domain_space(&self.core.space)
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
    pub fn align_params(mut self, model: &crate::Space<'id>) -> Self {
        if self.core.space.has_equal_params(model) {
            return self;
        }
        let result_dim = multi_result_dim(&self.core.space);
        let aligned = self
            .core
            .space
            .clone()
            .align_params(model)
            .reset_dim_ids(result_dim);
        crate::cow::make_mut(&mut self.core).space = aligned;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn range_product(self, other: Self) -> Self {
        let left = self.align_params(other.space());
        let right = other.align_params(left.space());
        let space = multi_range_product_space(left.space().clone(), right.space().clone());
        let (_, mut elements) = left.into_parts();
        let (_, right_elements) = right.into_parts();
        elements.extend(right_elements);
        Self::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn flat_range_product(self, other: Self) -> Self {
        self.range_product(other).flatten_range()
    }

    #[must_use]
    pub fn flatten_range(self) -> Self {
        let (space, elements) = self.into_parts();
        Self::from_parts(multi_flatten_range_space(space), elements)
    }

    #[must_use]
    #[track_caller]
    pub fn factor_range(self) -> Self {
        let (space, mut elements) = self.into_parts();
        let space = multi_factor_range_space(space);
        let keep = multi_result_len(&space);
        let start = elements.len() - keep;
        drop(elements.drain(..start));
        Self::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn range_factor_domain(self) -> Self {
        let (space, mut elements) = self.into_parts();
        let space = multi_range_factor_domain_space(space);
        let keep = multi_result_len(&space);
        elements.truncate(keep);
        Self::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn range_factor_range(self) -> Self {
        let (space, mut elements) = self.into_parts();
        let space = multi_range_factor_range_space(space);
        let keep = multi_result_len(&space);
        let start = elements.len() - keep;
        drop(elements.drain(..start));
        Self::from_parts(space, elements)
    }

    #[must_use]
    pub fn range_is_wrapping(&self) -> bool {
        multi_range_is_wrapping(&self.core.space)
    }

    #[must_use]
    #[track_caller]
    pub fn range_splice(self, position: usize, other: Self) -> Self {
        assert!(
            position <= self.len(),
            "range splice position out of bounds"
        );
        let (space, mut prefix_elements) = self.into_parts();
        let result_dim = multi_result_dim(&space);
        let len = prefix_elements.len();
        let prefix_space = space
            .clone()
            .drop_dims(result_dim, position, len - position);
        let suffix_space = space.drop_dims(result_dim, 0, position);
        let suffix_elements = prefix_elements.split_off(position);
        Self::from_parts(prefix_space, prefix_elements)
            .flat_range_product(other)
            .flat_range_product(Self::from_parts(suffix_space, suffix_elements))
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
            let local = LocalSpace::from(ctx.set_space(0, 2));
            assert_eq!(affine_column(&local, SpaceDim::Set, 2), 3);
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    validate_aff_domain(&LocalSpace::from(ctx.map_space(0, 1, 1)));
                }))
                .is_err()
            );
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    validate_aff_domain(&LocalSpace::from(ctx.set_space(0, 1)).add_unknown());
                }))
                .is_err()
            );
        });
    }

    #[test]
    fn nan_affine_requires_known_local_divisions() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let unknown = local.clone().add_unknown();
            let unknown_chain = unknown.clone().add_division(3_i64, ctx.int_vec([0, 0, 1]));
            for invalid in [unknown, unknown_chain] {
                assert!(
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        Aff::nan_on_domain(invalid)
                    }))
                    .is_err()
                );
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
    fn multi_aff_borrow_sidecar_is_lazy_semantic_and_cow_neutral() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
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
    fn multi_from_range_preserves_result_metadata_and_cow_siblings() {
        Context::with(|ctx| {
            let parameter = ctx.id("p");
            let first = ctx.id("x");
            let range = SetSpace::try_from_space(
                ctx.set_space(1, 2)
                    .set_dim_id(SpaceDim::Param, 0, parameter.clone())
                    .set_tuple_name(SpaceTuple::Set, "R")
                    .set_dim_id(SpaceDim::Set, 0, first.clone())
                    .set_dim_name(SpaceDim::Set, 1, "y"),
            )
            .expect("set range");
            let source = MultiVal::new(range.clone(), vec![ctx.val(3), ctx.val(5)]);
            let shared_core = Rc::as_ptr(&source.core);
            let retained = source.clone();
            let converted = source.from_range();
            assert_eq!(Rc::as_ptr(&retained.core), shared_core);
            assert_ne!(Rc::as_ptr(&converted.core), shared_core);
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
            let tail_range = SetSpace::try_from_space(
                ctx.set_space(1, 1)
                    .set_dim_id(SpaceDim::Param, 0, parameter.clone())
                    .set_tuple_name(SpaceTuple::Set, "T"),
            )
            .expect("tail range");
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
            let unique_core = Rc::as_ptr(&unique.core);
            let unique = unique.from_range();
            assert_eq!(Rc::as_ptr(&unique.core), unique_core);

            let ids = MultiId::new(range.clone(), vec![ctx.id("a"), ctx.id("b")]);
            let ids_shared_core = Rc::as_ptr(&ids.core);
            let ids_retained = ids.clone();
            let ids = ids.from_range();
            assert_eq!(Rc::as_ptr(&ids_retained.core), ids_shared_core);
            assert_ne!(Rc::as_ptr(&ids.core), ids_shared_core);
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
            let unique_ids_core = Rc::as_ptr(&unique_ids.core);
            let unique_ids = unique_ids.from_range();
            assert_eq!(Rc::as_ptr(&unique_ids.core), unique_ids_core);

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
                    .is_equal(&MultiVal::new(s.clone(), vec![ctx.val(-3), ctx.val(4)]))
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
            assert!(finite.is_equal(&finite.clone()));

            let nan = MultiVal::new(space, vec![ctx.val_nan()]);
            assert!(!nan.plain_is_equal(&nan.clone()));
            assert!(!nan.is_equal(&nan.clone()));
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
            let unique_core = Rc::as_ptr(&unique.core);
            let unique_elements = unique.core.elements.as_ptr();

            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            let unique = unique.set_at(1, replacement.clone());
            assert_eq!(Rc::as_ptr(&unique.core), unique_core);
            assert_eq!(unique.core.elements.as_ptr(), unique_elements);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(unique.at(1).to_i64(), Some(9));

            let shared = MultiVal::new(value_space.clone(), vec![ctx.val(3), ctx.val(4)]);
            let retained = shared.clone();
            let retained_core = Rc::as_ptr(&retained.core);
            let retained_elements = retained.core.elements.as_ptr();
            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            let changed = shared.set_at(0, replacement);
            assert_eq!(Rc::as_ptr(&retained.core), retained_core);
            assert_ne!(Rc::as_ptr(&changed.core), retained_core);
            assert_eq!(retained.core.elements.as_ptr(), retained_elements);
            assert_ne!(changed.core.elements.as_ptr(), retained_elements);
            assert_eq!(crate::cow::outer_allocations(), 1);
            assert_eq!(multi_element_array_clones(), 1);
            assert_eq!(retained.at(0).to_i64(), Some(3));
            assert_eq!(changed.at(0).to_i64(), Some(9));

            let replacement_id = ctx.id("replacement");
            let unique_ids = MultiId::new(value_space.clone(), vec![ctx.id("u0"), ctx.id("u1")]);
            let unique_core = Rc::as_ptr(&unique_ids.core);
            let unique_elements = unique_ids.core.elements.as_ptr();
            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            let unique_ids = unique_ids.set_at(1, replacement_id.clone());
            assert_eq!(Rc::as_ptr(&unique_ids.core), unique_core);
            assert_eq!(unique_ids.core.elements.as_ptr(), unique_elements);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(multi_element_array_clones(), 0);

            let shared_ids = MultiId::new(value_space, vec![ctx.id("s0"), ctx.id("s1")]);
            let retained_ids = shared_ids.clone();
            let retained_core = Rc::as_ptr(&retained_ids.core);
            let retained_elements = retained_ids.core.elements.as_ptr();
            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            let changed_ids = shared_ids.set_at(0, replacement_id);
            assert_eq!(Rc::as_ptr(&retained_ids.core), retained_core);
            assert_ne!(Rc::as_ptr(&changed_ids.core), retained_core);
            assert_eq!(retained_ids.core.elements.as_ptr(), retained_elements);
            assert_ne!(changed_ids.core.elements.as_ptr(), retained_elements);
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
            let elements = product.core.elements.as_ptr();
            reset_multi_element_array_clones();
            let factor = product.factor_range();
            assert_eq!(factor.core.elements.as_ptr(), elements);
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
            let elements = map_product.core.elements.as_ptr();
            reset_multi_element_array_clones();
            let factor = map_product.range_factor_domain();
            assert_eq!(factor.core.elements.as_ptr(), elements);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(factor.len(), 2);

            let shared = make_value_product();
            let retained = shared.clone();
            let retained_elements = retained.core.elements.as_ptr();
            reset_multi_element_array_clones();
            let factor = shared.factor_range();
            assert_eq!(multi_element_array_clones(), 1);
            assert_eq!(retained.core.elements.as_ptr(), retained_elements);
            assert_ne!(factor.core.elements.as_ptr(), retained_elements);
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
            let elements = id_product.core.elements.as_ptr();
            reset_multi_element_array_clones();
            let factor = id_product.factor_range();
            assert_eq!(factor.core.elements.as_ptr(), elements);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(factor.at(0), ctx.id("c"));

            let mut left_values = Vec::with_capacity(16);
            left_values.extend([ctx.val(1), ctx.val(2), ctx.val(3)]);
            let left = MultiVal::new(SetSpace::anonymous(&ctx, 0, 3), left_values);
            let elements = left.core.elements.as_ptr();
            reset_multi_element_array_clones();
            let spliced = left.range_splice(
                1,
                MultiVal::new(
                    SetSpace::anonymous(&ctx, 0, 2),
                    vec![ctx.val(10), ctx.val(11)],
                ),
            );
            assert_eq!(spliced.core.elements.as_ptr(), elements);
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
            let retained_core = Rc::as_ptr(&retained.core);
            let retained_elements = retained.core.elements.as_ptr();
            crate::cow::reset_outer_allocations();
            reset_multi_element_array_clones();
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = source.set_at(2, 99_i64);
                }))
                .is_err()
            );
            assert_eq!(Rc::as_ptr(&retained.core), retained_core);
            assert_eq!(retained.core.elements.as_ptr(), retained_elements);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(retained.at(0).to_i64(), Some(3));
            assert_eq!(retained.at(1).to_i64(), Some(5));

            let source = MultiVal::new(space.clone(), vec![ctx.val(7), ctx.val(11)]);
            let retained = source.clone();
            let token = ctx.cancel_token();
            token.cancel();
            let cancelled = ctx.with_cancellation(&token, |_| source.set_at(0, 99_i64));
            assert!(cancelled.is_err());
            assert_eq!(retained.at(0).to_i64(), Some(7));
            assert_eq!(retained.at(1).to_i64(), Some(11));

            let left_space =
                SetSpace::try_from_space(ctx.set_space(1, 2).set_dim_name(SpaceDim::Param, 0, "p"))
                    .expect("set space");
            let right_space = SetSpace::try_from_space(ctx.set_space(2, 1)).expect("set space");
            let left = MultiVal::new(left_space, vec![ctx.val(1), ctx.val(2)]);
            let right = MultiVal::new(right_space, vec![ctx.val(10)]);
            let retained_left = left.clone();
            let retained_right = right.clone();
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = left.range_splice(1, right);
                }))
                .is_err()
            );
            assert_eq!(retained_left.len(), 2);
            assert_eq!(retained_left.at(0).to_i64(), Some(1));
            assert_eq!(retained_right.len(), 1);
            assert_eq!(retained_right.at(0).to_i64(), Some(10));

            let ids = MultiId::new(space, vec![ctx.id("left"), ctx.id("right")]);
            let retained_ids = ids.clone();
            reset_multi_element_array_clones();
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = ids.set_at(2, ctx.id("replacement"));
                }))
                .is_err()
            );
            assert_eq!(multi_element_array_clones(), 0);
            assert_eq!(retained_ids.at(0), ctx.id("left"));
            assert_eq!(retained_ids.at(1), ctx.id("right"));
        });
    }
}
