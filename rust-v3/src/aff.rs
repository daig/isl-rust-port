use crate::local_space::move_coefficients;
use crate::space::normalize_range;
use crate::storage::{CoeffCategory, Int, IntMat, IntVec, realign_values};
use crate::{
    AffCoeffDim, BasicMap, BasicSet, CompatibilityError, CompatibilityKind, Context, Id, IntoIdArg,
    IntoName, IntoVal, LocalSpace, LocalSpaceDim, MapSpace, Point, Set, SetDim, SetSpace, Space,
    SpaceDim, SpaceTuple, Val,
};
use core::cmp::Ordering;
use core::fmt;
use core::ops::{Add, Mul, Neg, RangeBounds, Sub};
use rug::Integer;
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
    #[track_caller]
    pub fn equality_from_aff(aff: Aff<'id>) -> Self {
        Self::from_aff(aff, ConstraintKind::Equality)
    }

    #[must_use]
    #[track_caller]
    pub fn inequality_from_aff(aff: Aff<'id>) -> Self {
        Self::from_aff(aff, ConstraintKind::Inequality)
    }

    fn from_aff(aff: Aff<'id>, kind: ConstraintKind) -> Self {
        let inner = Rc::try_unwrap(aff.core).unwrap_or_else(|shared| (*shared).clone());
        let AffRepr::Finite { coefficients, .. } = inner.repr else {
            panic!("cannot construct a constraint from NaN");
        };
        Self(crate::cow::new(ConstraintInner {
            local_space: inner.local_space,
            kind,
            coefficients,
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.local_space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        self.local_space().space()
    }

    #[must_use]
    pub fn dim(&self, dimension: LocalSpaceDim) -> usize {
        self.local_space().dim(dimension)
    }

    #[must_use]
    pub fn total_dim(&self) -> usize {
        self.space()
            .total_dim()
            .checked_add(self.local_space().n_div())
            .expect("constraint dimension count overflow")
    }

    #[must_use]
    pub fn dim_name(&self, dimension: LocalSpaceDim, position: usize) -> Option<&str> {
        self.local_space().dim_name(dimension, position)
    }

    #[must_use]
    pub fn constant(&self) -> Val<'id> {
        Val::from_integer(self.ctx(), self.0.coefficients[0].0.clone())
    }

    #[must_use]
    pub fn coefficient(&self, dimension: LocalSpaceDim, position: usize) -> Val<'id> {
        let column = constraint_column(self.local_space(), dimension, position);
        Val::from_integer(self.ctx(), self.0.coefficients[column].0.clone())
    }

    #[must_use]
    pub fn local_div(&self, position: usize) -> Aff<'id> {
        self.local_space().div(position)
    }

    #[must_use]
    #[track_caller]
    pub fn aff(&self) -> Aff<'id> {
        assert!(
            self.local_space().is_set(),
            "constraint affine expression requires a set-shaped local space"
        );
        Aff::from_finite_parts(
            self.local_space().clone(),
            Int::one(),
            self.0.coefficients.clone(),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn bound(&self, dimension: LocalSpaceDim, position: usize) -> Aff<'id> {
        assert!(
            self.local_space().is_set(),
            "constraint bound requires a set-shaped local space"
        );
        let column = constraint_column(self.local_space(), dimension, position);
        let target = self.0.coefficients[column].0.clone();
        assert_ne!(target, 0, "constraint does not define a bound");
        let mut coefficients = self.0.coefficients.clone();
        if target > 0 {
            for coefficient in &mut coefficients {
                coefficient.0 = -coefficient.0.clone();
            }
        }
        coefficients[column] = Int::zero();
        Aff::from_finite_parts(
            self.local_space().clone(),
            Int::from_integer(target.abs()),
            coefficients,
        )
    }

    #[must_use]
    pub fn set_constant(mut self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx()).into_storage_integer();
        crate::cow::make_mut(&mut self.0).coefficients[0] = Int::from_integer(value);
        self
    }

    #[must_use]
    pub fn set_coefficient(
        mut self,
        dimension: LocalSpaceDim,
        position: usize,
        value: impl IntoVal<'id>,
    ) -> Self {
        let column = constraint_column(self.local_space(), dimension, position);
        let value = value.into_val(self.ctx()).into_storage_integer();
        crate::cow::make_mut(&mut self.0).coefficients[column] = Int::from_integer(value);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn negate(mut self) -> Self {
        assert!(
            self.kind() == ConstraintKind::Inequality,
            "cannot negate an equality constraint"
        );
        let coefficients = &mut crate::cow::make_mut(&mut self.0).coefficients;
        for coefficient in coefficients.iter_mut() {
            coefficient.0 = -coefficient.0.clone();
        }
        coefficients[0].0 -= 1;
        self
    }

    #[must_use]
    pub fn involves_dims(&self, dimension: LocalSpaceDim, range: impl RangeBounds<usize>) -> bool {
        let (position, count) = normalize_range(self.dim(dimension), range);
        if count == 0 {
            return false;
        }
        let start = constraint_column(self.local_space(), dimension, position) - 1;
        let active = self.local_space().active_coefficients(&self.0.coefficients);
        active[start..start + count].iter().any(|value| *value)
    }

    #[must_use]
    pub fn is_equality(&self) -> bool {
        self.kind() == ConstraintKind::Equality
    }

    #[must_use]
    pub fn is_div_constraint(&self) -> bool {
        !self.is_equality()
            && (0..self.local_space().n_div()).any(|div| {
                self.local_space()
                    .row_is_div_constraint(&self.0.coefficients, div)
            })
    }

    #[must_use]
    pub fn is_lower_bound(&self, dimension: LocalSpaceDim, position: usize) -> bool {
        self.0.coefficients[constraint_column(self.local_space(), dimension, position)].0 > 0
    }

    #[must_use]
    pub fn is_upper_bound(&self, dimension: LocalSpaceDim, position: usize) -> bool {
        self.0.coefficients[constraint_column(self.local_space(), dimension, position)].0 < 0
    }

    #[must_use]
    #[track_caller]
    pub fn plain_cmp(&self, other: &Self) -> Ordering {
        assert!(
            self.local_space().plain_is_equal(other.local_space()),
            "constraint local spaces are incompatible"
        );
        let left_last = last_nonzero_variable(&self.0.coefficients);
        let right_last = last_nonzero_variable(&other.0.coefficients);
        left_last
            .cmp(&right_last)
            .then_with(|| compare_int_slices(&self.0.coefficients, &other.0.coefficients))
    }

    #[must_use]
    #[track_caller]
    pub fn cmp_last_non_zero(&self, other: &Self) -> Ordering {
        assert!(
            self.local_space().plain_is_equal(other.local_space()),
            "constraint local spaces are incompatible"
        );
        let left_last = last_nonzero_variable(&self.0.coefficients);
        let right_last = last_nonzero_variable(&other.0.coefficients);
        left_last.cmp(&right_last).then_with(|| match left_last {
            Some(position) => self.0.coefficients[1 + position]
                .0
                .clone()
                .abs()
                .cmp(&other.0.coefficients[1 + position].0.clone().abs()),
            None => Ordering::Equal,
        })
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

    pub fn is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.kind == other.0.kind
                && self.0.local_space.is_equal(&other.0.local_space)
                && self.0.coefficients == other.0.coefficients)
    }

    pub(crate) fn into_parts(self) -> (LocalSpace<'id>, ConstraintKind, Vec<Int>) {
        let inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        (inner.local_space, inner.kind, inner.coefficients)
    }
}

fn constraint_column(
    local_space: &LocalSpace<'_>,
    dimension: LocalSpaceDim,
    position: usize,
) -> usize {
    let category = match dimension {
        LocalSpaceDim::Param => CoeffCategory::Param,
        LocalSpaceDim::Set | LocalSpaceDim::Out => CoeffCategory::Out,
        LocalSpaceDim::In => CoeffCategory::In,
        LocalSpaceDim::Div => CoeffCategory::Local,
    };
    let range = local_space.layout().range(category, 1);
    assert!(
        position < range.len(),
        "constraint dimension position out of bounds"
    );
    range.start + position
}

fn last_nonzero_variable(coefficients: &[Int]) -> Option<usize> {
    coefficients[1..]
        .iter()
        .rposition(|coefficient| !coefficient.is_zero())
}

fn compare_int_slices(left: &[Int], right: &[Int]) -> Ordering {
    left.iter()
        .zip(right)
        .find_map(|(left, right)| {
            let ordering = left.0.cmp(&right.0);
            (ordering != Ordering::Equal).then_some(ordering)
        })
        .unwrap_or_else(|| left.len().cmp(&right.len()))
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
        self.local_space.is_equal(&other.local_space)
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
    pub fn constant_on_domain(local_space: LocalSpace<'id>, value: impl IntoVal<'id>) -> Self {
        assert!(local_space.is_set(), "affine domain must be set-shaped");
        let value = value.into_val(local_space.ctx());
        if value.is_nan() {
            return Self::nan_on_domain(local_space);
        }
        let Some((numerator, denominator)) = value.finite_parts() else {
            panic!("affine constant must be rational or NaN");
        };
        let mut coefficients = vec![Int::zero(); local_space.layout().constraint_width()];
        coefficients[0] = Int::from_integer(numerator.clone());
        Self::from_finite_parts(
            local_space,
            Int::from_integer(denominator.clone()),
            coefficients,
        )
    }

    #[must_use]
    #[track_caller]
    pub fn variable_on_domain(
        local_space: LocalSpace<'id>,
        dimension: AffCoeffDim,
        position: usize,
    ) -> Self {
        let column = aff_coefficient_column(&local_space, dimension, position);
        let mut result = Self::zero_on_domain(local_space);
        let AffRepr::Finite { coefficients, .. } = &mut crate::cow::make_mut(&mut result.core).repr
        else {
            unreachable!("zero affine is finite");
        };
        coefficients[column] = Int::one();
        result
    }

    #[must_use]
    #[track_caller]
    pub fn param_on_domain<'name>(space: SetSpace<'id>, id: impl IntoIdArg<'id, 'name>) -> Self {
        let id = id.into_id_arg().resolve(space.ctx());
        let runtime = space.into_space();
        let position = runtime
            .find_dim_by_id(SpaceDim::Param, &id)
            .expect("parameter not found in affine domain space");
        Self::variable_on_domain(LocalSpace::from(runtime), AffCoeffDim::Param, position)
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

    fn from_finite_parts(
        local_space: LocalSpace<'id>,
        denominator: Int,
        coefficients: Vec<Int>,
    ) -> Self {
        assert!(local_space.is_set(), "affine domain must be set-shaped");
        assert_ne!(denominator.0, 0, "affine denominator must be nonzero");
        assert_eq!(
            coefficients.len(),
            local_space.layout().constraint_width(),
            "affine coefficient width mismatch"
        );
        let (denominator, coefficients) = normalize_aff(denominator, coefficients);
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
    pub(crate) fn into_finite_parts(self) -> Option<(LocalSpace<'id>, Int, Vec<Int>)> {
        let inner = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        match inner.repr {
            AffRepr::NaN => None,
            AffRepr::Finite {
                denominator,
                coefficients,
            } => Some((inner.local_space, denominator, coefficients)),
        }
    }

    #[must_use]
    pub fn domain_space(&self) -> SetSpace<'id> {
        SetSpace::try_from_space(self.local_space().space().clone())
            .expect("affine domain must be set-shaped")
    }

    #[must_use]
    pub fn function_space(&self) -> MapSpace<'id> {
        let domain = self.domain_space();
        let range = SetSpace::set_from_params(domain.clone().params()).insert_set_dims(0, 1);
        MapSpace::from_domain_and_range(domain, range)
    }

    #[must_use]
    pub fn function_local_space(&self) -> LocalSpace<'id> {
        self.local_space()
            .clone()
            .from_domain()
            .insert_dims(LocalSpaceDim::Out, 0, 1)
    }

    #[must_use]
    pub fn dim(&self, dimension: AffCoeffDim) -> usize {
        match dimension {
            AffCoeffDim::Constant => 1,
            AffCoeffDim::Param => self.local_space().dim(LocalSpaceDim::Param),
            AffCoeffDim::In => self.local_space().dim(LocalSpaceDim::Set),
            AffCoeffDim::Div => self.local_space().dim(LocalSpaceDim::Div),
        }
    }

    #[must_use]
    pub fn total_dim(&self) -> usize {
        self.dim(AffCoeffDim::Param)
            .checked_add(self.dim(AffCoeffDim::In))
            .and_then(|total| total.checked_add(self.dim(AffCoeffDim::Div)))
            .expect("affine dimension count overflow")
    }

    #[must_use]
    #[track_caller]
    pub fn dim_name(&self, dimension: AffCoeffDim, position: usize) -> Option<&str> {
        match dimension {
            AffCoeffDim::Constant => {
                assert_eq!(position, 0, "constant position out of bounds");
                None
            }
            AffCoeffDim::Param => self.local_space().dim_name(LocalSpaceDim::Param, position),
            AffCoeffDim::In => self.local_space().dim_name(LocalSpaceDim::Set, position),
            AffCoeffDim::Div => self.local_space().dim_name(LocalSpaceDim::Div, position),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn find_dim_by_name(&self, dimension: AffCoeffDim, name: &str) -> Option<usize> {
        match dimension {
            AffCoeffDim::Constant => None,
            AffCoeffDim::Param => self
                .local_space()
                .find_dim_by_name(LocalSpaceDim::Param, name),
            AffCoeffDim::In => self
                .local_space()
                .find_dim_by_name(LocalSpaceDim::Set, name),
            AffCoeffDim::Div => None,
        }
    }

    #[must_use]
    pub fn is_nan(&self) -> bool {
        matches!(self.core.repr, AffRepr::NaN)
    }

    #[must_use]
    pub fn denominator(&self) -> Val<'id> {
        match &self.core.repr {
            AffRepr::NaN => Val::nan(self.ctx()),
            AffRepr::Finite { denominator, .. } => {
                Val::from_integer(self.ctx(), denominator.0.clone())
            }
        }
    }

    #[must_use]
    pub fn constant(&self) -> Val<'id> {
        self.coefficient(AffCoeffDim::Constant, 0)
    }

    #[must_use]
    pub fn coefficient(&self, dimension: AffCoeffDim, position: usize) -> Val<'id> {
        let column = aff_coefficient_column(self.local_space(), dimension, position);
        match &self.core.repr {
            AffRepr::NaN => Val::nan(self.ctx()),
            AffRepr::Finite {
                denominator,
                coefficients,
            } => Val::from_integers(
                self.ctx(),
                coefficients[column].0.clone(),
                denominator.0.clone(),
            ),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn coefficient_sign(&self, dimension: AffCoeffDim, position: usize) -> Ordering {
        let column = aff_coefficient_column(self.local_space(), dimension, position);
        let AffRepr::Finite { coefficients, .. } = &self.core.repr else {
            panic!("cannot get the coefficient sign of NaN");
        };
        coefficients[column].0.cmp0()
    }

    #[must_use]
    pub fn local_div(&self, position: usize) -> Aff<'id> {
        self.local_space().div(position)
    }

    #[must_use]
    pub fn involves_dims(&self, dimension: AffCoeffDim, range: impl RangeBounds<usize>) -> bool {
        assert!(
            dimension != AffCoeffDim::Constant,
            "constant is not a dimension selector"
        );
        let (position, count) = normalize_range(self.dim(dimension), range);
        if count == 0 || self.is_nan() {
            return false;
        }
        let start = aff_coefficient_column(self.local_space(), dimension, position) - 1;
        let AffRepr::Finite { coefficients, .. } = &self.core.repr else {
            unreachable!();
        };
        let active = self.local_space().active_coefficients(coefficients);
        active[start..start + count].iter().any(|value| *value)
    }

    #[must_use]
    pub fn involves_locals(&self) -> bool {
        self.local_space().n_div() != 0
    }

    #[must_use]
    pub fn is_constant(&self) -> bool {
        match &self.core.repr {
            AffRepr::NaN => true,
            AffRepr::Finite { coefficients, .. } => coefficients[1..].iter().all(Int::is_zero),
        }
    }

    #[must_use]
    pub fn plain_is_zero(&self) -> bool {
        matches!(
            &self.core.repr,
            AffRepr::Finite { coefficients, .. }
                if coefficients.iter().all(Int::is_zero)
        )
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
    pub fn set_constant(self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx());
        self.set_term(AffCoeffDim::Constant, 0, value, false, false)
    }

    #[must_use]
    pub fn set_coefficient(
        self,
        dimension: AffCoeffDim,
        position: usize,
        value: impl IntoVal<'id>,
    ) -> Self {
        let _ = aff_coefficient_column(self.local_space(), dimension, position);
        let value = value.into_val(self.ctx());
        self.set_term(dimension, position, value, false, false)
    }

    #[must_use]
    pub fn add_constant(self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx());
        self.set_term(AffCoeffDim::Constant, 0, value, true, true)
    }

    #[must_use]
    pub fn add_coefficient(
        self,
        dimension: AffCoeffDim,
        position: usize,
        value: impl IntoVal<'id>,
    ) -> Self {
        let _ = aff_coefficient_column(self.local_space(), dimension, position);
        let value = value.into_val(self.ctx());
        self.set_term(dimension, position, value, true, false)
    }

    fn set_term(
        mut self,
        dimension: AffCoeffDim,
        position: usize,
        value: Val<'id>,
        add: bool,
        nan_addition: bool,
    ) -> Self {
        let column = aff_coefficient_column(self.local_space(), dimension, position);
        if add && value.is_zero() {
            return self;
        }
        if self.is_nan() {
            return self;
        }
        if value.is_nan() && add && nan_addition {
            crate::cow::make_mut(&mut self.core).repr = AffRepr::NaN;
            return self;
        }
        let Some((value_numerator, value_denominator)) = value.finite_parts() else {
            panic!("affine coefficient must be rational");
        };
        let value_numerator = value_numerator.clone();
        let value_denominator = value_denominator.clone();

        if !add
            && let AffRepr::Finite {
                denominator,
                coefficients,
            } = &self.core.repr
            && denominator.0 == value_denominator
            && coefficients[column].0 == value_numerator
        {
            return self;
        }

        let core = crate::cow::make_mut(&mut self.core);
        let AffRepr::Finite {
            denominator,
            coefficients,
        } = &mut core.repr
        else {
            unreachable!();
        };
        let normalize = if add {
            if value_denominator == 1 {
                coefficients[column].0 += Integer::from(&denominator.0 * &value_numerator);
                false
            } else if denominator.0 == value_denominator {
                coefficients[column].0 += value_numerator;
                true
            } else {
                let old_denominator = denominator.0.clone();
                for coefficient in coefficients.iter_mut() {
                    coefficient.0 *= &value_denominator;
                }
                coefficients[column].0 += old_denominator * value_numerator;
                denominator.0 *= value_denominator;
                true
            }
        } else if denominator.0 == value_denominator {
            coefficients[column].0 = value_numerator;
            false
        } else if value_denominator == 1 {
            coefficients[column].0 = Integer::from(&denominator.0 * &value_numerator);
            false
        } else {
            let old_denominator = denominator.0.clone();
            for coefficient in coefficients.iter_mut() {
                coefficient.0 *= &value_denominator;
            }
            coefficients[column].0 = old_denominator * value_numerator;
            denominator.0 *= value_denominator;
            true
        };
        if normalize {
            let (normalized_denominator, normalized_coefficients) =
                normalize_aff(denominator.clone(), core::mem::take(coefficients));
            *denominator = normalized_denominator;
            *coefficients = normalized_coefficients;
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'name>(
        mut self,
        dimension: AffCoeffDim,
        position: usize,
        id: impl IntoIdArg<'id, 'name>,
    ) -> Self {
        let local_dimension = aff_metadata_dimension(dimension);
        let local_space = self
            .local_space()
            .clone()
            .set_dim_id(local_dimension, position, id);
        crate::cow::make_mut(&mut self.core).local_space = local_space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_name<'name>(
        mut self,
        dimension: AffCoeffDim,
        position: usize,
        name: impl IntoName<'name>,
    ) -> Self {
        let local_dimension = aff_metadata_dimension(dimension);
        let local_space = self
            .local_space()
            .clone()
            .set_dim_name(local_dimension, position, name);
        crate::cow::make_mut(&mut self.core).local_space = local_space;
        self
    }

    #[must_use]
    #[track_caller]
    pub fn set_domain_tuple_id<'name>(mut self, id: impl IntoIdArg<'id, 'name>) -> Self {
        let local_space = self.local_space().clone().set_tuple_id(SpaceTuple::Set, id);
        crate::cow::make_mut(&mut self.core).local_space = local_space;
        self
    }

    pub fn align_params(mut self, model: &Space<'id>) -> Result<Self, CompatibilityError<'id>> {
        let Some(alignment) =
            crate::space::parameter_alignment_model(self.local_space().space(), model)?
        else {
            return Ok(self);
        };
        self.align_params_to_mut(&alignment);
        Ok(self)
    }

    pub fn add(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (mut left, mut right) = align_aff_operands(self, other)?;
        if left.is_nan() {
            return Ok(left);
        }
        if right.is_nan() {
            return Ok(right);
        }
        merge_aff_local_divisions(&mut left, &mut right);
        let right_repr = right.core.repr.clone();
        let AffRepr::Finite {
            denominator: right_denominator,
            coefficients: right_coefficients,
        } = right_repr
        else {
            unreachable!();
        };
        let core = crate::cow::make_mut(&mut left.core);
        let AffRepr::Finite {
            denominator: left_denominator,
            coefficients: left_coefficients,
        } = &mut core.repr
        else {
            unreachable!();
        };
        let gcd = integer_gcd(left_denominator.0.clone(), right_denominator.0.clone());
        let left_factor = Integer::from(&right_denominator.0 / &gcd);
        let right_factor = Integer::from(&left_denominator.0 / &gcd);
        for (left, right) in left_coefficients.iter_mut().zip(right_coefficients) {
            left.0 *= &left_factor;
            left.0 += right_factor.clone() * right.0;
        }
        left_denominator.0 *= left_factor;
        let (denominator, coefficients) =
            normalize_aff(left_denominator.clone(), core::mem::take(left_coefficients));
        *left_denominator = denominator;
        *left_coefficients = coefficients;
        Ok(normalize_affine_representation(left))
    }

    pub fn sub(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        self.add(other.neg())
    }

    pub fn mul(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (mut left, mut right) = align_aff_operands(self, other)?;
        if left.is_nan() {
            return Ok(left);
        }
        if right.is_nan() {
            return Ok(right);
        }
        if !right.is_constant() && left.is_constant() {
            core::mem::swap(&mut left, &mut right);
        }
        assert!(
            right.is_constant(),
            "affine multiplication requires at least one constant operand"
        );
        let factor = right.constant();
        Ok(left.scale(factor))
    }

    pub fn div(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (mut left, right) = align_aff_operands(self, other)?;
        if left.is_nan() {
            return Ok(left);
        }
        if right.is_nan() {
            return Ok(right);
        }
        assert!(
            right.is_constant(),
            "affine division requires a constant divisor"
        );
        let AffRepr::Finite {
            denominator,
            coefficients,
        } = &right.core.repr
        else {
            unreachable!();
        };
        let numerator = coefficients[0].0.clone();
        if numerator == 0 {
            crate::cow::make_mut(&mut left.core).repr = AffRepr::NaN;
            return Ok(left);
        }
        Ok(left.scale_finite(denominator.0.clone(), numerator))
    }

    #[must_use]
    pub fn neg(mut self) -> Self {
        if let AffRepr::Finite { coefficients, .. } = &mut crate::cow::make_mut(&mut self.core).repr
        {
            for coefficient in coefficients {
                coefficient.0 = -coefficient.0.clone();
            }
        }
        self
    }

    #[must_use]
    #[track_caller]
    pub fn scale(self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx());
        let Some((numerator, denominator)) = value.finite_parts() else {
            panic!("affine scale factor must be rational");
        };
        self.scale_finite(numerator.clone(), denominator.clone())
    }

    #[must_use]
    #[track_caller]
    pub fn scale_down(self, value: impl IntoVal<'id>) -> Self {
        let value = value.into_val(self.ctx());
        let Some((numerator, denominator)) = value.finite_parts() else {
            panic!("affine scale-down factor must be rational");
        };
        assert!(numerator > &0, "affine scale-down factor must be positive");
        self.scale_finite(denominator.clone(), numerator.clone())
    }

    fn scale_finite(mut self, numerator: Integer, denominator: Integer) -> Self {
        debug_assert_ne!(denominator, 0);
        if self.is_nan() {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        let AffRepr::Finite {
            denominator: affine_denominator,
            coefficients,
        } = &mut core.repr
        else {
            unreachable!();
        };
        for coefficient in coefficients.iter_mut() {
            coefficient.0 *= &numerator;
        }
        affine_denominator.0 *= denominator;
        let (normalized_denominator, normalized_coefficients) =
            normalize_aff(affine_denominator.clone(), core::mem::take(coefficients));
        *affine_denominator = normalized_denominator;
        *coefficients = normalized_coefficients;
        self
    }

    #[must_use]
    pub fn floor(mut self) -> Self {
        let AffRepr::Finite {
            denominator,
            coefficients,
        } = &self.core.repr
        else {
            return self;
        };
        if denominator.0 == 1 {
            return self;
        }
        if coefficients[1..].iter().all(Int::is_zero) {
            let quotient = integer_floor_div(&coefficients[0].0, &denominator.0);
            let core = crate::cow::make_mut(&mut self.core);
            core.repr = AffRepr::Finite {
                denominator: Int::one(),
                coefficients: {
                    let mut result =
                        vec![Int::zero(); core.local_space.layout().constraint_width()];
                    result[0] = Int::from_integer(quotient);
                    result
                },
            };
            return self;
        }

        let modulus = denominator.0.clone();
        let half = integer_floor_div(&modulus, &Integer::from(2));
        let mut quotient = Vec::with_capacity(coefficients.len() + 1);
        let mut remainder = Vec::with_capacity(coefficients.len());
        for coefficient in coefficients {
            let q = integer_floor_div(&coefficient.0, &modulus);
            let mut r = coefficient.0.clone() - Integer::from(&q * &modulus);
            let mut q = q;
            if r > half {
                r -= &modulus;
                q += 1;
            }
            quotient.push(Int::from_integer(q));
            remainder.push(Int::from_integer(r));
        }
        let local_space = self.local_space().clone().add_division(
            Val::from_integer(self.ctx(), modulus),
            IntVec::from_ints(self.ctx(), remainder),
        );
        quotient.push(Int::one());
        let core = crate::cow::make_mut(&mut self.core);
        core.local_space = local_space;
        core.repr = AffRepr::Finite {
            denominator: Int::one(),
            coefficients: quotient,
        };
        normalize_affine_representation(self)
    }

    #[must_use]
    pub fn ceil(mut self) -> Self {
        if let AffRepr::Finite {
            denominator,
            coefficients,
        } = &mut crate::cow::make_mut(&mut self.core).repr
        {
            if denominator.0 != 1 {
                coefficients[0].0 += &denominator.0;
                coefficients[0].0 -= 1;
            }
        }
        self.floor()
    }

    #[must_use]
    #[track_caller]
    pub fn mod_floor(self, modulus: impl IntoVal<'id>) -> Self {
        let modulus = modulus.into_val(self.ctx());
        let Some((numerator, denominator)) = modulus.finite_parts() else {
            panic!("affine modulus must be a positive integer");
        };
        assert!(
            denominator == &1 && numerator > &0,
            "affine modulus must be a positive integer"
        );
        let original = self.clone();
        let multiple = self.scale_down(modulus.clone()).floor().scale(modulus);
        original
            .sub(multiple)
            .unwrap_or_else(|_| unreachable!("derived affine spaces must remain compatible"))
    }

    pub fn eq_set(self, other: Self) -> Result<Set<'id>, CompatibilityError<'id>> {
        affine_comparison_set(self, other, AffineComparison::Equal)
    }

    pub fn ne_set(self, other: Self) -> Result<Set<'id>, CompatibilityError<'id>> {
        let less = self.clone().lt_set(other.clone())?;
        let greater = self.gt_set(other)?;
        Ok(less.append_same_space(greater).mark_disjoint())
    }

    pub fn le_set(self, other: Self) -> Result<Set<'id>, CompatibilityError<'id>> {
        affine_comparison_set(other, self, AffineComparison::NonNegative)
    }

    pub fn lt_set(self, other: Self) -> Result<Set<'id>, CompatibilityError<'id>> {
        affine_comparison_set(other, self, AffineComparison::Positive)
    }

    pub fn ge_set(self, other: Self) -> Result<Set<'id>, CompatibilityError<'id>> {
        affine_comparison_set(self, other, AffineComparison::NonNegative)
    }

    pub fn gt_set(self, other: Self) -> Result<Set<'id>, CompatibilityError<'id>> {
        affine_comparison_set(self, other, AffineComparison::Positive)
    }

    pub fn eval(&self, point: &Point<'id>) -> Result<Val<'id>, CompatibilityError<'id>> {
        let original_affine_space = self.local_space().space().clone();
        let original_point_space = point.space().clone();
        let mut affine = self.clone();
        let mut point = point.clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(affine.local_space().space(), point.space())?
        {
            affine.align_params_to_mut(&model);
            point = point.align_params(&model);
        }
        if !tuples_match(
            affine.local_space().space(),
            SpaceTuple::Set,
            point.space(),
            SpaceTuple::Set,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                original_affine_space,
                original_point_space,
            ));
        }
        if affine.is_nan() || point.is_void() {
            return Ok(Val::nan(affine.ctx()));
        }
        Ok(evaluate_affine_at_point(&affine, &point))
    }

    pub fn gist(mut self, mut context: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        let aff_diagnostic = self.local_space().space().clone();
        let context_diagnostic = context.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.local_space().space(), context.space())?
        {
            self.align_params_to_mut(&model);
            context = context.align_params_to(&model);
        }
        if !tuples_match(
            self.local_space().space(),
            SpaceTuple::Set,
            context.space(),
            SpaceTuple::Set,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                aff_diagnostic,
                context_diagnostic,
            ));
        }
        Ok(gist_affine_with_context_equalities(self, &context))
    }

    pub fn gist_params(mut self, mut context: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        let aff_diagnostic = self.local_space().space().clone();
        let context_diagnostic = context.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.local_space().space(), context.space())?
        {
            self.align_params_to_mut(&model);
            context = context.align_params_to(&model);
        }
        if context.space().dim(SpaceDim::Set) != Some(0) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                aff_diagnostic,
                context_diagnostic,
            ));
        }
        let domain = Set::universe(self.domain_space());
        let domain_context = domain.intersect_params(context)?;
        self.gist(domain_context)
    }

    pub fn pullback_aff(self, function: Aff<'id>) -> Result<Self, CompatibilityError<'id>> {
        let space = function.function_space();
        self.pullback(MultiAff::new(space, vec![function]))
    }

    pub fn pullback(
        mut self,
        mut function: MultiAff<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let aff_diagnostic = self.local_space().space().clone();
        let function_diagnostic = function.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.local_space().space(), function.space())?
        {
            self.align_params_to_mut(&model);
            function.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.local_space().space(),
            SpaceTuple::Set,
            function.space(),
            SpaceTuple::Out,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                aff_diagnostic,
                function_diagnostic,
            ));
        }
        Ok(pullback_affine_aligned(&self, &function))
    }

    #[must_use]
    #[track_caller]
    pub fn project_domain_on_params(self) -> Self {
        let count = self
            .local_space()
            .space()
            .dim(SpaceDim::Set)
            .expect("affine set domain");
        assert!(
            !self.involves_dims(AffCoeffDim::In, 0..count)
                && !self
                    .local_space()
                    .divs_involving(LocalSpaceDim::Set, 0, count)
                    .into_iter()
                    .any(core::convert::identity),
            "affine expression involves domain dimensions"
        );
        let mut result = self.drop_domain_dims(0..count);
        let params = result.domain_space().params();
        let domain = SetSpace::set_from_params(params).into_space();
        crate::cow::make_mut(&mut result.core)
            .local_space
            .reset_space_mut(domain);
        result
    }

    #[must_use]
    #[track_caller]
    pub fn domain_reverse(mut self) -> Self {
        let nested = self
            .local_space()
            .space()
            .nested(SpaceTuple::Set)
            .expect("domain_reverse requires a wrapped map domain");
        let n_domain = nested.dim(SpaceDim::In).expect("nested map domain");
        let n_range = nested.dim(SpaceDim::Out).expect("nested map range");
        let start = 1 + self.local_space().space().n_param();
        let local_space = self.local_space().clone().wrapped_domain_reverse();
        let core = crate::cow::make_mut(&mut self.core);
        core.local_space = local_space;
        if let AffRepr::Finite { coefficients, .. } = &mut core.repr {
            move_coefficients(coefficients, start + n_domain + n_range, start, n_domain);
        }
        self
    }

    pub fn try_into_basic_map(self) -> Result<BasicMap<'id>, Self> {
        let AffRepr::Finite {
            denominator,
            coefficients,
        } = &self.core.repr
        else {
            return Err(self);
        };
        let function_local_space = self.function_local_space();
        let output_column = function_local_space
            .layout()
            .range(CoeffCategory::Out, 1)
            .start;
        let mut equality = coefficients.clone();
        equality.insert(output_column, Int::from_integer(-denominator.0.clone()));
        let constraint = Constraint::equality(
            function_local_space.clone(),
            IntVec::from_ints(self.ctx(), equality),
        );
        Ok(BasicMap::from_constraints(
            function_local_space,
            vec![constraint],
        ))
    }
    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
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
        assert!(
            at <= self.local_space().n_div(),
            "local division position out of bounds"
        );
        if count == 0 {
            return self;
        }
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
        let column = affine_column(self.local_space(), dimension, position);
        if count == 0 && !self.local_space().space().is_named_or_nested(dimension) {
            return self;
        }
        let column = (count != 0).then_some(column);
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
        let column = affine_column(self.local_space(), dimension, position);
        if count == 0 && !self.local_space().space().is_named_or_nested(dimension) {
            return self;
        }
        let column = (count != 0).then_some(column);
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
        let columns = (
            affine_column(self.local_space(), destination, destination_position),
            affine_column(self.local_space(), source, source_position),
        );
        if count == 0
            && !self.local_space().space().is_named_or_nested(destination)
            && !self.local_space().space().is_named_or_nested(source)
        {
            return self;
        }
        let columns = (count != 0).then_some(columns);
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

impl<'id> Neg for Aff<'id> {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Aff::neg(self)
    }
}

fn aff_coefficient_column(
    local_space: &LocalSpace<'_>,
    dimension: AffCoeffDim,
    position: usize,
) -> usize {
    if dimension == AffCoeffDim::Constant {
        assert_eq!(position, 0, "constant position out of bounds");
        return 0;
    }
    let category = match dimension {
        AffCoeffDim::Constant => unreachable!(),
        AffCoeffDim::Param => CoeffCategory::Param,
        AffCoeffDim::In => CoeffCategory::Out,
        AffCoeffDim::Div => CoeffCategory::Local,
    };
    let range = local_space.layout().range(category, 1);
    assert!(
        position < range.len(),
        "affine dimension position out of bounds"
    );
    range.start + position
}

fn aff_metadata_dimension(dimension: AffCoeffDim) -> LocalSpaceDim {
    match dimension {
        AffCoeffDim::Constant => panic!("constant coefficient has no metadata"),
        AffCoeffDim::Param => LocalSpaceDim::Param,
        AffCoeffDim::In => LocalSpaceDim::Set,
        AffCoeffDim::Div => panic!("local divisions do not carry metadata"),
    }
}

fn align_aff_operands<'id>(
    mut left: Aff<'id>,
    mut right: Aff<'id>,
) -> Result<(Aff<'id>, Aff<'id>), CompatibilityError<'id>> {
    let left_diagnostic = left.local_space().space().clone();
    let right_diagnostic = right.local_space().space().clone();
    if let Some(model) = crate::space::parameter_alignment_model(
        left.local_space().space(),
        right.local_space().space(),
    )? {
        left.align_params_to_mut(&model);
        right.align_params_to_mut(&model);
    }
    if left.local_space().space() != right.local_space().space() {
        return Err(CompatibilityError::new(
            CompatibilityKind::Space,
            left_diagnostic,
            right_diagnostic,
        ));
    }
    Ok((left, right))
}

fn merge_aff_local_divisions<'id>(left: &mut Aff<'id>, right: &mut Aff<'id>) {
    if left.local_space().is_equal(right.local_space()) {
        return;
    }
    let left_count = left.local_space().n_div();
    let right_count = right.local_space().n_div();
    let (merged, left_expansion, right_expansion) =
        left.local_space().merge_for_aff(right.local_space());
    expand_aff_local_divisions(left, merged.clone(), left_count, &left_expansion);
    expand_aff_local_divisions(right, merged, right_count, &right_expansion);
}

fn expand_aff_local_divisions<'id>(
    aff: &mut Aff<'id>,
    local_space: LocalSpace<'id>,
    source_count: usize,
    expansion: &[usize],
) {
    let core = crate::cow::make_mut(&mut aff.core);
    if let AffRepr::Finite { coefficients, .. } = &mut core.repr {
        let non_local = coefficients.len() - source_count;
        let mut expanded = vec![Int::zero(); non_local + local_space.n_div()];
        expanded[..non_local].clone_from_slice(&coefficients[..non_local]);
        for (source, destination) in expansion.iter().copied().enumerate() {
            expanded[non_local + destination] = coefficients[non_local + source].clone();
        }
        *coefficients = expanded;
    }
    core.local_space = local_space;
}

fn aligned_multi_aff_elements<'id>(function: &MultiAff<'id>) -> (LocalSpace<'id>, Vec<Aff<'id>>) {
    let domain = MapSpace::try_from_space(function.space().clone())
        .expect("multi-affine map space")
        .domain()
        .into_space();
    let mut elements = Vec::with_capacity(function.len());
    let mut merged = LocalSpace::from(domain);
    for mut element in function.iter().cloned() {
        if elements.is_empty() {
            merged = element.local_space().clone();
            elements.push(element);
            continue;
        }
        let old_count = merged.n_div();
        let element_count = element.local_space().n_div();
        let (next, old_expansion, element_expansion) = merged.merge_for_aff(element.local_space());
        for existing in &mut elements {
            expand_aff_local_divisions(existing, next.clone(), old_count, &old_expansion);
        }
        expand_aff_local_divisions(
            &mut element,
            next.clone(),
            element_count,
            &element_expansion,
        );
        merged = next;
        elements.push(element);
    }
    (merged, elements)
}

fn integer_lcm(left: &Integer, right: &Integer) -> Integer {
    if left == &0 || right == &0 {
        return Integer::from(0);
    }
    let divisor = integer_gcd(left.clone(), right.clone());
    let mut result = Integer::from(left / divisor);
    result *= right;
    result.abs_mut();
    result
}

fn substitute_affine_coefficients(
    source: &[Int],
    source_params: usize,
    source_domain: usize,
    source_locals: usize,
    retained_source_locals: usize,
    functions: &[Aff<'_>],
    function_local_space: &LocalSpace<'_>,
) -> (Integer, Vec<Int>) {
    assert_eq!(functions.len(), source_domain, "pullback arity mismatch");
    assert_eq!(
        source.len(),
        1 + source_params + source_domain + source_locals,
        "source affine width mismatch"
    );
    assert!(
        retained_source_locals <= source_locals,
        "retained local count out of bounds"
    );
    let mut scale = Integer::from(1);
    for (position, function) in functions.iter().enumerate() {
        if source[1 + source_params + position].is_zero() {
            continue;
        }
        let AffRepr::Finite { denominator, .. } = &function.core.repr else {
            continue;
        };
        scale = integer_lcm(&scale, &denominator.0);
    }

    let function_width = function_local_space.layout().constraint_width();
    let function_locals = function_local_space.n_div();
    let mut result = vec![Int::zero(); function_width + retained_source_locals];
    result[0].0 = Integer::from(&source[0].0 * &scale);
    for parameter in 0..source_params {
        result[1 + parameter].0 = Integer::from(&source[1 + parameter].0 * &scale);
    }
    for (position, function) in functions.iter().enumerate() {
        let source_coefficient = &source[1 + source_params + position].0;
        if source_coefficient == &0 {
            continue;
        }
        let AffRepr::Finite {
            denominator,
            coefficients,
        } = &function.core.repr
        else {
            continue;
        };
        let factor = Integer::from(&scale / &denominator.0);
        let factor = Integer::from(factor * source_coefficient);
        for (target, coefficient) in result[..function_width].iter_mut().zip(coefficients) {
            target.0 += Integer::from(&coefficient.0 * &factor);
        }
    }
    let source_local_start = 1 + source_params + source_domain;
    let target_local_start = function_local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start;
    for local in 0..retained_source_locals {
        result[target_local_start + function_locals + local].0 =
            Integer::from(&source[source_local_start + local].0 * &scale);
    }
    (scale, result)
}

fn pullback_affine_aligned<'id>(source: &Aff<'id>, function: &MultiAff<'id>) -> Aff<'id> {
    let source_params = source.local_space().space().n_param();
    let source_domain = source
        .local_space()
        .space()
        .dim(SpaceDim::Set)
        .expect("affine set domain");
    let source_locals = source.local_space().n_div();
    let (function_local_space, functions) = aligned_multi_aff_elements(function);
    let mut result_local_space = function_local_space.clone();

    for local in 0..source_locals {
        if let Some((denominator, coefficients)) = source.local_space().raw_division_row(local) {
            let (scale, transformed) = substitute_affine_coefficients(
                &coefficients,
                source_params,
                source_domain,
                source_locals,
                local,
                &functions,
                &function_local_space,
            );
            let denominator = Int::from_integer(Integer::from(denominator.0 * scale));
            result_local_space = result_local_space.add_division(
                Val::from_integer(source.ctx(), denominator.0),
                IntVec::from_ints(source.ctx(), transformed),
            );
        } else {
            result_local_space = result_local_space.add_unknown();
        }
    }

    let AffRepr::Finite {
        denominator,
        coefficients,
    } = &source.core.repr
    else {
        return Aff::nan_on_domain(result_local_space);
    };
    if functions.iter().any(Aff::is_nan) {
        return Aff::nan_on_domain(result_local_space);
    }
    let (scale, transformed) = substitute_affine_coefficients(
        coefficients,
        source_params,
        source_domain,
        source_locals,
        source_locals,
        &functions,
        &function_local_space,
    );
    Aff::from_coefficients(
        result_local_space,
        Val::from_integer(source.ctx(), Integer::from(&denominator.0 * scale)),
        IntVec::from_ints(source.ctx(), transformed),
    )
}

#[derive(Clone, Copy)]
enum AffineComparison {
    Equal,
    NonNegative,
    Positive,
}

fn affine_comparison_set<'id>(
    left: Aff<'id>,
    right: Aff<'id>,
    comparison: AffineComparison,
) -> Result<Set<'id>, CompatibilityError<'id>> {
    let mut difference = left.sub(right)?;
    if difference.is_nan() {
        return Ok(Set::from_basic_set(crate::BasicSet::empty(
            difference.domain_space(),
        )));
    }
    if matches!(comparison, AffineComparison::Positive) {
        let AffRepr::Finite { coefficients, .. } =
            &mut crate::cow::make_mut(&mut difference.core).repr
        else {
            unreachable!();
        };
        coefficients[0].0 -= 1;
    }
    let local_space = difference.local_space().clone();
    let constraint = match comparison {
        AffineComparison::Equal => Constraint::equality_from_aff(difference),
        AffineComparison::NonNegative | AffineComparison::Positive => {
            Constraint::inequality_from_aff(difference)
        }
    };
    Ok(Set::from_basic_set(crate::BasicSet::from_constraints(
        local_space,
        vec![constraint],
    )))
}

fn evaluate_affine_at_point<'id>(affine: &Aff<'id>, point: &Point<'id>) -> Val<'id> {
    let AffRepr::Finite {
        denominator,
        coefficients,
    } = &affine.core.repr
    else {
        return Val::nan(affine.ctx());
    };
    let mut cache = vec![None; affine.local_space().n_div()];
    let numerator =
        evaluate_integer_expression(affine.local_space(), coefficients, point, None, &mut cache);
    numerator / Val::from_integer(affine.ctx(), denominator.0.clone())
}

fn evaluate_integer_expression<'id>(
    local_space: &LocalSpace<'id>,
    coefficients: &[Int],
    point: &Point<'id>,
    omitted_div: Option<usize>,
    cache: &mut [Option<Val<'id>>],
) -> Val<'id> {
    let mut result = Val::from_integer(point.ctx(), coefficients[0].0.clone());
    let n_param = local_space.space().n_param();
    let n_set = local_space
        .space()
        .dim(SpaceDim::Set)
        .expect("affine domain set");
    for position in 0..n_param {
        let coefficient = &coefficients[1 + position];
        if !coefficient.is_zero() {
            result = result
                + Val::from_integer(point.ctx(), coefficient.0.clone())
                    * point.coordinate(SetDim::Param, position);
        }
    }
    for position in 0..n_set {
        let coefficient = &coefficients[1 + n_param + position];
        if !coefficient.is_zero() {
            result = result
                + Val::from_integer(point.ctx(), coefficient.0.clone())
                    * point.coordinate(SetDim::Set, position);
        }
    }
    let local_start = 1 + n_param + n_set;
    for div in 0..local_space.n_div() {
        if omitted_div == Some(div) {
            continue;
        }
        let compact_div = omitted_div.map_or(div, |omitted| div - usize::from(div > omitted));
        let coefficient = &coefficients[local_start + compact_div];
        if coefficient.is_zero() {
            continue;
        }
        let value = evaluate_local_div(local_space, div, point, cache);
        result = result + Val::from_integer(point.ctx(), coefficient.0.clone()) * value;
    }
    result
}

fn evaluate_local_div<'id>(
    local_space: &LocalSpace<'id>,
    position: usize,
    point: &Point<'id>,
    cache: &mut [Option<Val<'id>>],
) -> Val<'id> {
    if let Some(value) = &cache[position] {
        return value.clone();
    }
    let Some((denominator, coefficients)) = local_space.division(position) else {
        panic!("cannot evaluate an active unknown local division");
    };
    let numerator = evaluate_integer_expression(
        local_space,
        &coefficients.into_values(),
        point,
        Some(position),
        cache,
    );
    let value = (numerator / denominator).floor();
    cache[position] = Some(value.clone());
    value
}

fn integer_floor_div(value: &Integer, positive_divisor: &Integer) -> Integer {
    debug_assert!(positive_divisor > &0);
    let mut quotient = Integer::from(value / positive_divisor);
    let remainder = Integer::from(value % positive_divisor);
    if value < &0 && remainder != 0 {
        quotient -= 1;
    }
    quotient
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
        "affine local space must have only known divisions"
    );
}

fn constraint_integer(value: Val<'_>) -> Integer {
    let Some((numerator, denominator)) = value.finite_parts() else {
        unreachable!("constraint coefficients are finite integers");
    };
    debug_assert_eq!(denominator, &1);
    numerator.clone()
}

fn common_context_equalities<'id>(
    context: &Set<'id>,
    affine_local_space: &LocalSpace<'id>,
) -> Vec<Vec<Integer>> {
    let n_affine_div = affine_local_space.n_div();
    let lifted_affine = BasicSet::from_local_space(affine_local_space.clone()).lift();
    let columns = affine_local_space.layout().constraint_width();
    let mut common = None::<Vec<Vec<Integer>>>;
    for basic in context.basic_sets() {
        if basic.is_empty() {
            continue;
        }
        let lifted_context = basic.add_set_dims(n_affine_div);
        let basic = lifted_context
            .intersect(lifted_affine.clone())
            .unwrap_or_else(|_| {
                unreachable!("aligned affine context spaces must remain compatible")
            })
            .remove_divs()
            .detect_equalities();
        let mut rows = Vec::<Vec<Integer>>::new();
        for constraint in basic.constraints() {
            if !constraint.is_equality() {
                continue;
            }
            let mut row = vec![constraint_integer(constraint.constant())];
            row.extend((0..constraint.dim(LocalSpaceDim::Param)).map(|position| {
                constraint_integer(constraint.coefficient(LocalSpaceDim::Param, position))
            }));
            row.extend((0..constraint.dim(LocalSpaceDim::Set)).map(|position| {
                constraint_integer(constraint.coefficient(LocalSpaceDim::Set, position))
            }));
            if !rows.contains(&row) {
                rows.push(row);
            }
        }
        common = Some(match common {
            Some(common) => intersect_integer_row_spaces(context.ctx(), common, rows, columns),
            None => rows,
        });
        if common.as_ref().is_some_and(Vec::is_empty) {
            break;
        }
    }
    common.unwrap_or_default()
}

fn integer_matrix_from_rows<'id>(
    ctx: &Context<'id>,
    rows: Vec<Vec<Integer>>,
    columns: usize,
) -> IntMat<'id> {
    assert!(
        rows.iter().all(|row| row.len() == columns),
        "integer row-space width mismatch"
    );
    let row_count = rows.len();
    let mut matrix = IntMat::zero(ctx, row_count, columns);
    for (row, values) in rows.into_iter().enumerate() {
        for (column, value) in values.into_iter().enumerate() {
            matrix = matrix.set_element(row, column, Val::from_integer(ctx, value));
        }
    }
    matrix
}

fn integer_rows_from_matrix(matrix: &IntMat<'_>) -> Vec<Vec<Integer>> {
    (0..matrix.rows())
        .map(|row| {
            (0..matrix.cols())
                .map(|column| matrix.element(row, column).into_integer())
                .collect()
        })
        .collect()
}

fn intersect_integer_row_spaces<'id>(
    ctx: &Context<'id>,
    left: Vec<Vec<Integer>>,
    right: Vec<Vec<Integer>>,
    columns: usize,
) -> Vec<Vec<Integer>> {
    if left.is_empty() || right.is_empty() {
        return Vec::new();
    }
    let left_rows = left.len();
    let right_rows = right.len();
    let left_matrix = integer_matrix_from_rows(ctx, left.clone(), columns);
    let mut equation_system = IntMat::zero(ctx, columns, left_rows + right_rows);
    for (row, values) in left.into_iter().enumerate() {
        for (column, value) in values.into_iter().enumerate() {
            equation_system =
                equation_system.set_element(column, row, Val::from_integer(ctx, value));
        }
    }
    for (row, values) in right.into_iter().enumerate() {
        for (column, value) in values.into_iter().enumerate() {
            let value = -value;
            equation_system =
                equation_system.set_element(column, left_rows + row, Val::from_integer(ctx, value));
        }
    }

    let kernel = equation_system.right_kernel();
    if kernel.cols() == 0 {
        return Vec::new();
    }
    let left_coefficients = kernel.drop_rows(left_rows..left_rows + right_rows);
    let intersection = left_coefficients
        .transpose()
        .product(left_matrix)
        .row_basis();
    integer_rows_from_matrix(&intersection)
}

fn normalize_affine_representation<'id>(mut affine: Aff<'id>) -> Aff<'id> {
    let core = crate::cow::make_mut(&mut affine.core);
    let AffInner { local_space, repr } = core;
    if let AffRepr::Finite { coefficients, .. } = repr {
        local_space.normalize_affine_divisions(coefficients);
    }
    drop_inactive_affine_divisions(affine)
}

fn drop_inactive_affine_divisions(mut affine: Aff<'_>) -> Aff<'_> {
    loop {
        let Some(position) = (0..affine.local_space().n_div()).rev().find(|position| {
            let AffRepr::Finite { coefficients, .. } = &affine.core.repr else {
                return false;
            };
            let local_start = affine
                .local_space()
                .layout()
                .range(CoeffCategory::Local, 1)
                .start;
            coefficients[local_start + position].is_zero()
                && !affine
                    .local_space()
                    .divs_involving(LocalSpaceDim::Div, *position, 1)
                    .into_iter()
                    .any(core::convert::identity)
        }) else {
            return affine;
        };
        affine = affine.drop_local_divs(position..position + 1);
    }
}

fn gist_affine_with_context_equalities<'id>(mut affine: Aff<'id>, context: &Set<'id>) -> Aff<'id> {
    if affine.is_nan() || context.is_empty() {
        return affine;
    }
    let equalities = common_context_equalities(context, affine.local_space());
    let AffRepr::Finite {
        denominator,
        coefficients,
    } = &affine.core.repr
    else {
        return affine;
    };
    let mut next_denominator = denominator.clone();
    let mut next_coefficients = coefficients.clone();
    let mut changed = false;
    for equality in equalities {
        let Some(pivot) = (1..equality.len())
            .rev()
            .find(|position| equality[*position] != 0)
        else {
            continue;
        };
        let target = next_coefficients[pivot].0.clone();
        if target == 0 {
            continue;
        }
        let mut factor = equality[pivot].clone();
        let sign = if factor < 0 {
            factor = -factor;
            Integer::from(-1)
        } else {
            Integer::from(1)
        };
        let signed_target = Integer::from(&sign * &target);
        for (position, coefficient) in next_coefficients.iter_mut().enumerate() {
            let equality_coefficient = equality.get(position).cloned().unwrap_or_else(Integer::new);
            coefficient.0 = Integer::from(&coefficient.0 * &factor)
                - Integer::from(equality_coefficient * &signed_target);
        }
        next_denominator.0 *= &factor;
        changed = true;
    }
    if !changed {
        return affine;
    }
    let (denominator, coefficients) = normalize_aff(next_denominator, next_coefficients);
    crate::cow::make_mut(&mut affine.core).repr = AffRepr::Finite {
        denominator,
        coefficients,
    };
    drop_inactive_affine_divisions(affine)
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
    left.tuple_is_equal(left_tuple, right, right_tuple)
}

impl fmt::Debug for MultiAff<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiAff")
            .field("space", &self.core.space)
            .field("elements", &self.views)
            .finish()
    }
}

fn multi_result_tuple(space: &crate::Space<'_>) -> SpaceTuple {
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

fn multi_result_dim(space: &crate::Space<'_>) -> SpaceDim {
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
    let current = if space.is_map() {
        multi_dim(&space, SpaceDim::In)
    } else {
        assert!(space.is_set(), "multi value must have a set or map space");
        0
    };
    assert!(position <= current, "dimension position out of bounds");
    if count == 0
        && space.is_map()
        && !space.has_tuple_id(SpaceTuple::In)
        && space.nested(SpaceTuple::In).is_none()
    {
        return space;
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
    fn affine_coefficient_sign_rejects_nan_and_constraint_ordering_accepts_shared_unknowns() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1)).add_unknown();
            let nan = Aff::nan_on_domain(local.clone());
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    nan.coefficient_sign(AffCoeffDim::In, 0)
                }))
                .is_err()
            );

            let left = Constraint::inequality(local.clone(), ctx.int_vec([1, 2, 0]));
            let right = Constraint::inequality(local, ctx.int_vec([1, -3, 0]));
            assert_eq!(left.plain_cmp(&right), Ordering::Greater);
            assert_eq!(left.cmp_last_non_zero(&right), Ordering::Less);
        });
    }

    #[test]
    fn affine_and_constraint_updates_preserve_cow_and_strong_failure() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 2));
            let seven = ctx.val(7);
            let eleven = ctx.val(11);
            let five = ctx.val(5);
            let negative_four = ctx.val(-4);

            let unique = Aff::variable_on_domain(local.clone(), AffCoeffDim::In, 0);
            let unique_core = Rc::as_ptr(&unique.core);
            crate::cow::reset_outer_allocations();
            let unique = unique.set_constant(seven);
            assert_eq!(Rc::as_ptr(&unique.core), unique_core);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(unique.constant().to_i64(), Some(7));

            let shared = Aff::variable_on_domain(local.clone(), AffCoeffDim::In, 0);
            let retained = shared.clone();
            let retained_core = Rc::as_ptr(&retained.core);
            crate::cow::reset_outer_allocations();
            let changed = shared.set_constant(eleven);
            assert_eq!(Rc::as_ptr(&retained.core), retained_core);
            assert_ne!(Rc::as_ptr(&changed.core), retained_core);
            assert_eq!(crate::cow::outer_allocations(), 1);
            assert_eq!(retained.constant().to_i64(), Some(0));
            assert_eq!(changed.constant().to_i64(), Some(11));

            let source = Aff::variable_on_domain(local.clone(), AffCoeffDim::In, 0);
            let retained = source.clone();
            let retained_core = Rc::as_ptr(&retained.core);
            crate::cow::reset_outer_allocations();
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = source.set_coefficient(AffCoeffDim::In, 2, 9);
                }))
                .is_err()
            );
            assert_eq!(Rc::as_ptr(&retained.core), retained_core);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(retained.coefficient(AffCoeffDim::In, 0).to_i64(), Some(1));

            let unique = Constraint::inequality(local.clone(), ctx.int_vec([1, 2, 3]));
            let unique_core = Rc::as_ptr(&unique.0);
            crate::cow::reset_outer_allocations();
            let unique = unique.set_constant(five);
            assert_eq!(Rc::as_ptr(&unique.0), unique_core);
            assert_eq!(crate::cow::outer_allocations(), 0);
            assert_eq!(unique.constant().to_i64(), Some(5));

            let shared = Constraint::inequality(local, ctx.int_vec([1, 2, 3]));
            let retained = shared.clone();
            let retained_core = Rc::as_ptr(&retained.0);
            crate::cow::reset_outer_allocations();
            let changed = shared.set_coefficient(LocalSpaceDim::Set, 1, negative_four);
            assert_eq!(Rc::as_ptr(&retained.0), retained_core);
            assert_ne!(Rc::as_ptr(&changed.0), retained_core);
            assert_eq!(crate::cow::outer_allocations(), 1);
            assert_eq!(
                retained.coefficient(LocalSpaceDim::Set, 1).to_i64(),
                Some(3)
            );
            assert_eq!(
                changed.coefficient(LocalSpaceDim::Set, 1).to_i64(),
                Some(-4)
            );
        });
    }

    #[test]
    fn affine_dimension_edits_validate_zero_width_boundaries_before_cow() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(1, 2));
            let operations: Vec<Box<dyn FnOnce()>> = vec![
                {
                    let aff = Aff::zero_on_domain(local.clone());
                    Box::new(move || {
                        let _ = aff.insert_params(2, 0);
                    })
                },
                {
                    let aff = Aff::zero_on_domain(local.clone());
                    Box::new(move || {
                        let _ = aff.drop_domain_dims(3..3);
                    })
                },
                {
                    let aff = Aff::zero_on_domain(local.clone());
                    Box::new(move || {
                        let _ = aff.move_params_to_domain(3, 1..1);
                    })
                },
                {
                    let aff = Aff::zero_on_domain(local);
                    Box::new(move || {
                        let _ = aff.move_domain_to_params(2, 2..2);
                    })
                },
            ];

            for operation in operations {
                crate::cow::reset_outer_allocations();
                assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(operation)).is_err());
                assert_eq!(
                    crate::cow::outer_allocations(),
                    0,
                    "invalid zero-width edit must fail before cloning"
                );
            }
        });
    }

    #[test]
    fn affine_nan_and_arbitrary_precision_rationals_are_exact() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let huge =
                ctx.val_from_chunks(1, &[0x7b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
            let rational = huge.clone() / ctx.val(3);
            let affine = Aff::constant_on_domain(local.clone(), rational.clone());
            assert_eq!(affine.constant(), rational);
            assert_eq!(affine.scale(3).constant(), huge);

            let nan = Aff::nan_on_domain(local.clone());
            let finite = Aff::variable_on_domain(local, AffCoeffDim::In, 0);
            assert!(nan.clone().add(finite.clone()).unwrap().is_nan());
            assert!(finite.add(nan.clone()).unwrap().is_nan());
            assert!(nan.clone().neg().is_nan());
            assert!(nan.floor().is_nan());
        });
    }

    #[test]
    fn finite_affine_graph_preserves_local_division_semantics() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let x = Aff::variable_on_domain(local.clone(), AffCoeffDim::In, 0);
            let floored = x.scale_down(2).floor();
            assert_eq!(floored.local_space().n_div(), 1);

            let graph = floored
                .try_into_basic_map()
                .expect("finite affine converts to a basic map");
            assert_eq!(graph.space().dim(SpaceDim::In), Some(1));
            assert_eq!(graph.space().dim(SpaceDim::Out), Some(1));

            let rows = graph
                .constraints()
                .into_iter()
                .map(|constraint| {
                    let coefficients = constraint.coefficients();
                    (
                        constraint.kind(),
                        (0..coefficients.len())
                            .map(|position| coefficients.element(position).to_i64().unwrap())
                            .collect::<Vec<_>>(),
                    )
                })
                .collect::<Vec<_>>();
            assert_eq!(
                rows,
                [
                    (ConstraintKind::Inequality, vec![0, 1, -2]),
                    (ConstraintKind::Inequality, vec![1, -1, 2]),
                ]
            );

            let nan = Aff::nan_on_domain(local);
            let returned = nan
                .try_into_basic_map()
                .expect_err("NaN cannot convert to a basic map");
            assert!(returned.is_nan());
        });
    }

    #[test]
    fn affine_parameter_alignment_preserves_metadata_and_merges_divisions() {
        Context::with(|ctx| {
            let p = ctx.id("p");
            let q = ctx.id("q");
            let tuple = ctx.id("S");
            let coordinate = ctx.id("x");
            let left_space = SetSpace::try_from_space(
                ctx.set_space(2, 1)
                    .set_dim_id(SpaceDim::Param, 0, p.clone())
                    .set_dim_id(SpaceDim::Param, 1, q.clone())
                    .set_tuple_id(SpaceTuple::Set, tuple.clone())
                    .set_dim_id(SpaceDim::Set, 0, coordinate.clone()),
            )
            .expect("set space");
            let right_space = SetSpace::try_from_space(
                ctx.set_space(2, 1)
                    .set_dim_id(SpaceDim::Param, 0, q.clone())
                    .set_dim_id(SpaceDim::Param, 1, p.clone())
                    .set_tuple_id(SpaceTuple::Set, tuple)
                    .set_dim_id(SpaceDim::Set, 0, coordinate),
            )
            .expect("set space");

            let left = Aff::param_on_domain(left_space, &p).scale_down(2).floor();
            let right = Aff::param_on_domain(right_space, &p).scale_down(2).floor();
            let sum = left.add(right).expect("named parameters align");

            assert_eq!(
                sum.local_space().space().dim_id(SpaceDim::Param, 0),
                Some(&q)
            );
            assert_eq!(
                sum.local_space().space().dim_id(SpaceDim::Param, 1),
                Some(&p)
            );
            assert_eq!(sum.local_space().n_div(), 1);
            assert_eq!(sum.coefficient(AffCoeffDim::Div, 0).to_i64(), Some(2));
            let (denominator, coefficients) = sum
                .local_space()
                .division(0)
                .expect("known merged division");
            assert_eq!(denominator.to_i64(), Some(2));
            assert_eq!(
                (0..coefficients.len())
                    .map(|position| coefficients.element(position).to_i64().unwrap())
                    .collect::<Vec<_>>(),
                [0, 0, 1, 0]
            );
        });
    }

    #[test]
    fn affine_compatibility_failures_are_classified_without_mutating_siblings() {
        Context::with(|ctx| {
            let unnamed_left = Aff::zero_on_domain(LocalSpace::from(ctx.set_space(1, 1)));
            let unnamed_right = Aff::zero_on_domain(LocalSpace::from(ctx.set_space(2, 1)));
            let retained_left = unnamed_left.clone();
            let retained_right = unnamed_right.clone();
            let left_core = Rc::as_ptr(&retained_left.core);
            let right_core = Rc::as_ptr(&retained_right.core);
            crate::cow::reset_outer_allocations();
            let error = unnamed_left
                .add(unnamed_right)
                .expect_err("unnamed parameter mismatch must fail");
            assert_eq!(error.kind(), CompatibilityKind::ParameterAlignment);
            assert_eq!(Rc::as_ptr(&retained_left.core), left_core);
            assert_eq!(Rc::as_ptr(&retained_right.core), right_core);
            assert_eq!(crate::cow::outer_allocations(), 0);

            let tuple_left = ctx.id("left");
            let tuple_right = ctx.id("right");
            let left = Aff::zero_on_domain(LocalSpace::from(
                ctx.set_space(0, 1)
                    .set_tuple_id(SpaceTuple::Set, tuple_left),
            ));
            let right = Aff::zero_on_domain(LocalSpace::from(
                ctx.set_space(0, 1)
                    .set_tuple_id(SpaceTuple::Set, tuple_right),
            ));
            let retained_left = left.clone();
            let retained_right = right.clone();
            let error = left
                .add(right)
                .expect_err("distinct tuple identities must fail");
            assert_eq!(error.kind(), CompatibilityKind::Space);
            assert_eq!(
                retained_left
                    .local_space()
                    .space()
                    .tuple_name(SpaceTuple::Set),
                Some("left")
            );
            assert_eq!(
                retained_right
                    .local_space()
                    .space()
                    .tuple_name(SpaceTuple::Set),
                Some("right")
            );
        });
    }

    #[test]
    fn affine_add_and_floor_apply_c_structural_division_normalization() {
        Context::with(|ctx| {
            let vector_values = |vector: &IntVec<'_>| {
                (0..vector.len())
                    .map(|position| {
                        vector
                            .element(position)
                            .to_i64()
                            .expect("small test integer")
                    })
                    .collect::<Vec<_>>()
            };
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let x = Aff::variable_on_domain(local.clone(), AffCoeffDim::In, 0);
            let half = x.clone().scale_down(2_i64).floor();

            let unused = half.clone().set_coefficient(AffCoeffDim::Div, 0, 0_i64);
            let sum = unused
                .add(Aff::zero_on_domain(local))
                .expect("equal affine spaces");
            assert_eq!(sum.local_space().n_div(), 0);

            let quarter = x.scale_down(4_i64).floor();
            let nested = half
                .add(quarter)
                .expect("equal affine spaces")
                .scale_down(3_i64)
                .floor();
            assert_eq!(nested.local_space().n_div(), 2);
            let (first_denominator, first_coefficients) =
                nested.local_space().division(0).expect("known first div");
            let (second_denominator, second_coefficients) =
                nested.local_space().division(1).expect("known second div");
            assert_eq!(first_denominator.to_i64(), Some(4));
            assert_eq!(vector_values(&first_coefficients), [0, 1, 0]);
            assert_eq!(second_denominator.to_i64(), Some(6));
            assert_eq!(vector_values(&second_coefficients), [0, 1, 2]);
            assert_eq!(
                vector_values(&nested.coefficients().expect("finite affine")),
                [0, 0, 0, 1]
            );
        });
    }
    #[test]
    fn affine_gist_uses_the_affine_hull_across_disjuncts() {
        Context::with(|ctx| {
            let point = |x: i64, y: i64| {
                let local_space = LocalSpace::from(ctx.set_space(0, 2));
                BasicSet::from_constraints(
                    local_space.clone(),
                    vec![
                        Constraint::equality(local_space.clone(), ctx.int_vec([-x, 1, 0])),
                        Constraint::equality(local_space.clone(), ctx.int_vec([-y, 0, 1])),
                    ],
                )
            };
            let local_space = LocalSpace::from(ctx.set_space(0, 2));
            let x = Aff::variable_on_domain(local_space.clone(), AffCoeffDim::In, 0);
            let y = Aff::variable_on_domain(local_space, AffCoeffDim::In, 1);
            let diagonal = point(0, 0)
                .union(point(1, 1))
                .expect("point spaces are compatible");
            let gist = x
                .sub(y)
                .expect("affine spaces are compatible")
                .gist(diagonal)
                .expect("gist context is compatible");
            assert!(gist.is_constant());
            assert_eq!(gist.constant().to_i64(), Some(0));
            assert_eq!(gist.coefficient(AffCoeffDim::In, 0).to_i64(), Some(0));
            assert_eq!(gist.coefficient(AffCoeffDim::In, 1).to_i64(), Some(0));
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
