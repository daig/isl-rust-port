use crate::local_space::move_coefficients;
use crate::space::normalize_range;
use crate::storage::{CoeffCategory, Int, IntVec};
use crate::{
    Context, Dyn, Id, IntoVal, LocalSpace, MapSpace, SetSpace, SpaceDim, SpaceTuple, TupleSpec, Val,
};
use core::fmt;
use core::marker::PhantomData;
use core::ops::RangeBounds;
use rug::Integer;
use std::cell::OnceCell;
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

/// A low-level affine equality or nonnegative inequality.
#[derive(Clone)]
pub struct Constraint(Rc<ConstraintInner>);

impl Constraint {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the vector belongs to another context or its width does not match the local space.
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
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.0.kind == other.0.kind
            && self.0.local_space.plain_is_equal(&other.0.local_space)
            && self.0.coefficients == other.0.coefficients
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

/// An exact affine expression over a set-shaped local space.
pub struct Aff<D = Dyn> {
    pub(crate) core: Rc<AffInner>,
    marker: PhantomData<fn() -> D>,
}

impl<D> Clone for Aff<D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}

impl<D> Aff<D> {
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
            marker: PhantomData,
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `local_space` is not set-shaped.
    pub fn nan_on_domain(local_space: LocalSpace) -> Self {
        assert!(local_space.is_set(), "affine domain must be set-shaped");
        Self {
            core: crate::cow::new(AffInner {
                local_space,
                repr: AffRepr::NaN,
            }),
            marker: PhantomData,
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
        validate_aff_domain(&local_space);
        local_space.ctx().assert_same(coefficients.ctx());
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
            marker: PhantomData,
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
                Some(Val::from_integer(self.ctx(), denominator.0.clone()))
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
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        if !self.local_space().plain_is_equal(other.local_space()) {
            return false;
        }
        match (&self.core.repr, &other.core.repr) {
            (AffRepr::NaN, _) | (_, AffRepr::NaN) => false,
            (
                AffRepr::Finite {
                    denominator: left_denominator,
                    coefficients: left_coefficients,
                },
                AffRepr::Finite {
                    denominator: right_denominator,
                    coefficients: right_coefficients,
                },
            ) => left_denominator == right_denominator && left_coefficients == right_coefficients,
        }
    }

    #[must_use]
    pub fn erase(self) -> Aff<Dyn> {
        Aff {
            core: self.core,
            marker: PhantomData,
        }
    }

    /// # Errors
    ///
    /// Returns `self` when its runtime set tuple does not match `S`.
    pub fn try_refine<S: TupleSpec>(self) -> Result<Aff<S>, Self> {
        if S::matches(self.local_space().space(), SpaceTuple::Set) {
            Ok(Aff {
                core: self.core,
                marker: PhantomData,
            })
        } else {
            Err(self)
        }
    }

    pub(crate) fn from_core(core: Rc<AffInner>) -> Self {
        Self {
            core,
            marker: PhantomData,
        }
    }
}

impl<S: TupleSpec> Aff<S> {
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
    pub fn add_domain_dims(self, count: usize) -> Aff<S::Weakened> {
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
    pub fn insert_domain_dims(self, at: usize, count: usize) -> Aff<S::Weakened> {
        self.insert_coordinate_dims(SpaceDim::Set, at, count)
            .retype()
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
        let local_space = self.local_space().clone().insert_local_divs(at, count);
        self.with_surgery(local_space, |coefficients| {
            coefficients
                .splice(column..column, std::iter::repeat_n(Int::zero(), count))
                .for_each(drop);
        })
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
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Aff<S::Weakened> {
        let size = self
            .local_space()
            .space()
            .dim(SpaceDim::Set)
            .expect("affine domain must be set-shaped");
        let (position, count) = normalize_range(size, range);
        self.drop_coordinate_dims(SpaceDim::Set, position, count)
            .retype()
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
        let local_space = self.local_space().clone().drop_local_divs(position, count);
        self.with_surgery(local_space, |coefficients| {
            coefficients.drain(column..column + count).for_each(drop);
        })
    }

    #[must_use]
    #[track_caller]
    pub fn move_params_to_domain(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Aff<S::Weakened> {
        let (source, count) = normalize_range(self.local_space().space().n_param(), source);
        self.move_coordinate_dims(SpaceDim::Set, destination, SpaceDim::Param, source, count)
            .retype()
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
    ) -> Aff<S::Weakened> {
        let size = self
            .local_space()
            .space()
            .dim(SpaceDim::Set)
            .expect("affine domain must be set-shaped");
        let (source, count) = normalize_range(size, source);
        self.move_coordinate_dims(SpaceDim::Param, destination, SpaceDim::Set, source, count)
            .retype()
    }

    fn insert_coordinate_dims(self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        if count == 0 {
            let local_space = self
                .local_space()
                .clone()
                .insert_dims(dimension, position, count);
            return self.with_surgery(local_space, |_| {});
        }
        let column = affine_column(self.local_space(), dimension, position);
        let local_space = self
            .local_space()
            .clone()
            .insert_dims(dimension, position, count);
        self.with_surgery(local_space, |coefficients| {
            coefficients
                .splice(column..column, std::iter::repeat_n(Int::zero(), count))
                .for_each(drop);
        })
    }

    fn drop_coordinate_dims(self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        if count == 0 {
            let local_space = self
                .local_space()
                .clone()
                .drop_dims(dimension, position, count);
            return self.with_surgery(local_space, |_| {});
        }
        let column = affine_column(self.local_space(), dimension, position);
        let local_space = self
            .local_space()
            .clone()
            .drop_dims(dimension, position, count);
        self.with_surgery(local_space, |coefficients| {
            coefficients.drain(column..column + count).for_each(drop);
        })
    }

    fn move_coordinate_dims(
        self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) -> Self {
        if count == 0 {
            let local_space = self.local_space().clone().move_dims(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
            return self.with_surgery(local_space, |_| {});
        }
        let source_column = affine_column(self.local_space(), source, source_position);
        let destination_column =
            affine_column(self.local_space(), destination, destination_position);
        let local_space = self.local_space().clone().move_dims(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        self.with_surgery(local_space, |coefficients| {
            move_coefficients(coefficients, destination_column, source_column, count);
        })
    }

    fn with_surgery(mut self, local_space: LocalSpace, update: impl FnOnce(&mut Vec<Int>)) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        if let AffRepr::Finite { coefficients, .. } = &mut core.repr {
            update(coefficients);
        }
        core.local_space = local_space;
        self
    }

    pub(crate) fn retype<T>(self) -> Aff<T> {
        Aff {
            core: self.core,
            marker: PhantomData,
        }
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

impl<D> fmt::Debug for Aff<D> {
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
struct MultiAffCore {
    space: crate::Space,
    elements: Vec<Rc<AffInner>>,
}

/// A tuple of affine expressions sharing one domain.
pub struct MultiAff<D = Dyn, R = Dyn> {
    core: Rc<MultiAffCore>,
    views: OnceCell<Vec<Aff<D>>>,
    marker: PhantomData<fn() -> R>,
}

impl<D, R> Clone for MultiAff<D, R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
            marker: PhantomData,
        }
    }
}
impl<D, R> MultiAff<D, R> {
    fn from_parts(space: crate::Space, elements: Vec<Aff<D>>) -> Self {
        let cores = elements
            .iter()
            .map(|element| Rc::clone(&element.core))
            .collect();
        Self {
            core: crate::cow::new(MultiAffCore {
                space,
                elements: cores,
            }),
            views: OnceCell::from(elements),
            marker: PhantomData,
        }
    }

    fn views(&self) -> &[Aff<D>] {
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

    fn into_parts(self) -> (crate::Space, Vec<Aff<D>>) {
        let cached = self.views.into_inner();
        match Rc::try_unwrap(self.core) {
            Ok(core) => {
                let MultiAffCore {
                    space,
                    elements: cores,
                } = core;
                let elements =
                    cached.unwrap_or_else(|| cores.into_iter().map(Aff::from_core).collect());
                (space, elements)
            }
            Err(shared) => {
                let elements = cached.unwrap_or_else(|| {
                    shared
                        .elements
                        .iter()
                        .cloned()
                        .map(Aff::from_core)
                        .collect()
                });
                (shared.space.clone(), elements)
            }
        }
    }
    pub(crate) fn retype<T, U>(self) -> MultiAff<T, U> {
        MultiAff {
            core: self.core,
            views: OnceCell::new(),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> MultiAff<D, R> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the space is not map-shaped, the element count differs from the range arity, or an element has an incompatible context or domain.
    pub fn new(space: MapSpace<D, R>, elements: Vec<Aff<D>>) -> Self {
        let runtime = space.into_space();
        let output = runtime
            .tuple_dim(SpaceTuple::Out)
            .expect("checked map space");
        assert_eq!(elements.len(), output, "multi-affine result arity mismatch");
        for element in &elements {
            runtime.ctx().assert_same(element.ctx());
            assert!(
                domains_match(&runtime, element.local_space().space()),
                "multi-affine element has a different domain"
            );
        }
        Self::from_parts(runtime, elements)
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &crate::Space {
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
    pub fn at(&self, position: usize) -> &Aff<D> {
        self.views()
            .get(position)
            .expect("multi-affine position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Aff<D>> {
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
    pub fn add_domain_dims(self, count: usize) -> MultiAff<D::Weakened, R> {
        let position = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-affine value must have a domain tuple");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        let (space, elements) = self.into_parts();
        let space = space.insert_dims(SpaceDim::Param, position, count);
        let elements = elements
            .into_iter()
            .map(|element| element.insert_params(position, count))
            .collect();
        MultiAff::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(self, position: usize, count: usize) -> MultiAff<D::Weakened, R> {
        let (space, elements) = self.into_parts();
        let space = space.insert_dims(SpaceDim::In, position, count);
        let elements = elements
            .into_iter()
            .map(|element| element.insert_domain_dims(position, count))
            .collect();
        MultiAff::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        let end = position + count;
        let (space, elements) = self.into_parts();
        let space = space.drop_dims(SpaceDim::Param, position, count);
        let elements = elements
            .into_iter()
            .map(|element| element.drop_params(position..end))
            .collect();
        MultiAff::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its domain tuple.
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> MultiAff<D::Weakened, R> {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-affine value must have a domain tuple");
        let (position, count) = normalize_range(size, range);
        let end = position + count;
        let (space, elements) = self.into_parts();
        let space = space.drop_dims(SpaceDim::In, position, count);
        let elements = elements
            .into_iter()
            .map(|element| element.drop_domain_dims(position..end))
            .collect();
        MultiAff::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> MultiAff<D, R::Weakened> {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("multi-affine value must have a range tuple");
        let (position, count) = normalize_range(size, range);
        let (space, mut elements) = self.into_parts();
        let space = space.drop_dims(SpaceDim::Out, position, count);
        elements.drain(position..position + count).for_each(drop);
        MultiAff::from_parts(space, elements)
    }

    #[must_use]
    #[track_caller]
    pub fn move_params_to_domain(
        self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> MultiAff<D::Weakened, R> {
        let (position, count) = normalize_range(self.space().n_param(), source);
        let end = position + count;
        let (space, elements) = self.into_parts();
        let space = space.move_dims(SpaceDim::In, destination, SpaceDim::Param, position, count);
        let elements = elements
            .into_iter()
            .map(|element| element.move_params_to_domain(destination, position..end))
            .collect();
        MultiAff::from_parts(space, elements)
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
    ) -> MultiAff<D::Weakened, R> {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("multi-affine value must have a domain tuple");
        let (position, count) = normalize_range(size, source);
        let end = position + count;
        let (space, elements) = self.into_parts();
        let space = space.move_dims(SpaceDim::Param, destination, SpaceDim::In, position, count);
        let elements = elements
            .into_iter()
            .map(|element| element.move_domain_to_params(destination, position..end))
            .collect();
        MultiAff::from_parts(space, elements)
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.space() == other.space()
            && self.len() == other.len()
            && self
                .iter()
                .zip(other.iter())
                .all(|(left, right)| left.plain_is_equal(right))
    }

    #[must_use]
    pub fn erase(self) -> MultiAff<Dyn, Dyn> {
        MultiAff {
            core: self.core,
            views: OnceCell::new(),
            marker: PhantomData,
        }
    }
}

pub(crate) fn domains_match(map_space: &crate::Space, domain: &crate::Space) -> bool {
    if !map_space.is_map() || !domain.is_set() {
        return false;
    }
    parameters_match(map_space, domain)
        && tuples_match(map_space, SpaceTuple::In, domain, SpaceTuple::Set)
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
    left.tuple_dim(left_tuple) == right.tuple_dim(right_tuple)
        && left.tuple_id(left_tuple) == right.tuple_id(right_tuple)
        && left.nested(left_tuple) == right.nested(right_tuple)
}

impl<D, R> fmt::Debug for MultiAff<D, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiAff")
            .field("space", &self.core.space)
            .field("elements", &self.views)
            .finish()
    }
}

#[derive(Clone)]
struct MultiValInner {
    space: crate::Space,
    elements: Vec<Val>,
}

/// A tuple of exact scalar values with no domain semantics.
pub struct MultiVal<R = Dyn> {
    core: Rc<MultiValInner>,
    marker: PhantomData<fn() -> R>,
}

impl<R> Clone for MultiVal<R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}

impl<R: TupleSpec> MultiVal<R> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the element count differs from the set arity or an element belongs to another context.
    pub fn new(space: SetSpace<R>, elements: Vec<Val>) -> Self {
        let runtime = space.into_space();
        let arity = runtime
            .tuple_dim(SpaceTuple::Set)
            .expect("checked set space");
        assert_eq!(arity, elements.len(), "multi-value arity mismatch");
        for element in &elements {
            runtime.ctx().assert_same(element.ctx());
        }
        Self {
            core: crate::cow::new(MultiValInner {
                space: runtime,
                elements,
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &crate::Space {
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
    /// Panics if `position` is outside the tuple.
    pub fn at(&self, position: usize) -> Val {
        self.core
            .elements
            .get(position)
            .expect("multi-value position out of bounds")
            .clone()
    }

    #[must_use]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Val> + '_ {
        self.core.elements.iter().cloned()
    }
}

impl<R> fmt::Debug for MultiVal<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiVal")
            .field("space", &self.core.space)
            .field("elements", &self.core.elements)
            .finish()
    }
}

#[derive(Clone)]
struct MultiIdInner {
    space: crate::Space,
    elements: Vec<Id>,
}

/// A tuple of identifiers with no domain semantics.
pub struct MultiId<R = Dyn> {
    core: Rc<MultiIdInner>,
    marker: PhantomData<fn() -> R>,
}

impl<R> Clone for MultiId<R> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}

impl<R: TupleSpec> MultiId<R> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the element count differs from the set arity or an identifier belongs to another context.
    pub fn new(space: SetSpace<R>, elements: Vec<Id>) -> Self {
        let runtime = space.into_space();
        let arity = runtime
            .tuple_dim(SpaceTuple::Set)
            .expect("checked set space");
        assert_eq!(arity, elements.len(), "multi-id arity mismatch");
        for element in &elements {
            runtime.ctx().assert_same(element.ctx());
        }
        Self {
            core: crate::cow::new(MultiIdInner {
                space: runtime,
                elements,
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &crate::Space {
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
    /// Panics if `position` is outside the tuple.
    pub fn at(&self, position: usize) -> Id {
        self.core
            .elements
            .get(position)
            .expect("multi-id position out of bounds")
            .clone()
    }

    #[must_use]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Id> + '_ {
        self.core.elements.iter().cloned()
    }
}

impl<R> fmt::Debug for MultiId<R> {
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
    use crate::Space;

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

        let ctx = Context::new();
        let local = LocalSpace::from_space(Space::set(&ctx, 0, 2));
        assert_eq!(affine_column(&local, SpaceDim::Set, 2), 3);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                validate_aff_domain(&LocalSpace::from_space(Space::map(&ctx, 0, 1, 1)));
            }))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                validate_aff_domain(&LocalSpace::from_space(Space::set(&ctx, 0, 1)).add_unknown());
            }))
            .is_err()
        );
    }
}
