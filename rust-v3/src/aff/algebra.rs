//! Arithmetic, substitution, evaluation, and comparison of affine expressions.

use super::{
    Aff, Constraint, ConstraintKind, IntoVal, LocalSpace, MapSpace, MultiAff, SetSpace, Val,
    expression_domain_space, multi_result_tuple, scalar_expression_space,
};
use crate::int::Int;
use crate::local_space::merge_divisions;
use crate::math::{seq, simplify, subtract::operation};
use crate::relation::{BasicRelationData, RelationCore, check_named_alignment};
use crate::storage::{DenseRows, IntVec};
use crate::{BasicSet, IslError, IslResult, Point, Set, SetDim, Space, SpaceDim, SpaceTuple};

fn invalid(message: &str) -> IslError {
    IslError::Invalid(message.into())
}

fn finite(local: LocalSpace, denominator: Int, coefficients: Vec<Int>) -> Aff {
    let denominator = Val::from_integer(local.ctx(), denominator);
    let coefficients = IntVec::from_ints(local.ctx(), coefficients);
    Aff::from_coefficients(local, denominator, coefficients)
}

fn normalized(
    space: Space,
    denominator: Int,
    mut coefficients: Vec<Int>,
    mut divisions: DenseRows,
) -> IslResult<Aff> {
    let first_local = 1 + space.total_dim();
    let mut i = 0;
    while i < divisions.rows() {
        space.ctx().check_tick()?;
        simplify::normalize_div_expression(divisions.row_mut(i));
        let row = divisions.row(i);
        let always_integral = row[0] == 1 || !seq::any_non_zero(&row[2..]);
        let column = first_local + i;
        if always_integral {
            let mut definition = row[1..].to_vec();
            definition[0] = definition[0].div_floor(&row[0]);
            let multiplier = std::mem::replace(&mut coefficients[column], Int::zero());
            seq::addmul(&mut coefficients, &multiplier, &definition);
            for j in i + 1..divisions.rows() {
                space.ctx().check_tick()?;
                let row = &mut divisions.row_mut(j)[1..];
                let multiplier = std::mem::replace(&mut row[column], Int::zero());
                seq::addmul(row, &multiplier, &definition);
            }
            coefficients.remove(column);
            divisions.drop_rows(i, 1);
            divisions.drop_columns(column + 1, 1);
        } else {
            i += 1;
        }
    }
    for i in 1..divisions.rows() {
        for j in 0..i {
            space.ctx().check_tick()?;
            let col_j = 1 + first_local + j;
            if divisions.row(i)[col_j] == 1 {
                let src = divisions.row(j).to_vec();
                let dst = divisions.row_mut(i);
                dst[col_j] = Int::zero();
                let scale = src[0].clone();
                for value in dst.iter_mut() {
                    *value *= &scale;
                }
                seq::addmul(&mut dst[1..], &Int::one(), &src[1..]);
                simplify::normalize_div_expression(dst);
            }
        }
    }
    for i in 1..divisions.rows() {
        for j in (0..i).rev() {
            space.ctx().check_tick()?;
            let a = divisions.row(j);
            let b = divisions.row(j + 1);
            let cmp = seq::last_non_zero(a)
                .cmp(&seq::last_non_zero(b))
                .then_with(|| seq::cmp(a, b));
            match cmp {
                std::cmp::Ordering::Less => break,
                std::cmp::Ordering::Equal => {
                    let col_a = first_local + j;
                    let col_b = col_a + 1;
                    let added = std::mem::replace(&mut coefficients[col_b], Int::zero());
                    coefficients[col_a] += &added;
                    for k in j + 2..divisions.rows() {
                        let row = divisions.row_mut(k);
                        let added = std::mem::replace(&mut row[1 + col_b], Int::zero());
                        row[1 + col_a] += &added;
                    }
                }
                std::cmp::Ordering::Greater => {
                    divisions.swap_rows(j, j + 1);
                    let col_a = first_local + j;
                    coefficients.swap(col_a, col_a + 1);
                    for k in 0..divisions.rows() {
                        divisions.row_mut(k).swap(1 + col_a, 2 + col_a);
                    }
                }
            }
        }
    }
    for i in (0..divisions.rows()).rev() {
        space.ctx().check_tick()?;
        let column = first_local + i;
        if coefficients[column].is_zero()
            && (i + 1..divisions.rows()).all(|j| divisions.row(j)[column + 1].is_zero())
        {
            coefficients.remove(column);
            divisions.drop_rows(i, 1);
            divisions.drop_columns(column + 1, 1);
        }
    }
    Ok(finite(
        LocalSpace::from_parts(space, divisions),
        denominator,
        coefficients,
    ))
}

fn set_space(space: &Space) -> SetSpace {
    SetSpace::try_from_space(space.clone()).expect("set-shaped space")
}

fn align_affines(mut left: Aff, mut right: Aff) -> IslResult<(Aff, Aff)> {
    let l = left.local_space().space();
    let r = right.local_space().space();
    check_named_alignment(l, r)?;
    if !l.has_equal_tuples(r) {
        return Err(invalid("affine domain tuples differ"));
    }
    left.align_params_to_mut(right.local_space().space());
    right.align_params_to_mut(left.local_space().space());
    Ok((left, right))
}

fn align_multis(left: MultiAff, right: MultiAff) -> IslResult<(MultiAff, MultiAff)> {
    check_named_alignment(left.space(), right.space())?;
    let left = left.align_params(right.space());
    let right = right.align_params(left.space());
    Ok((left, right))
}

fn domain_dim(dim: SetDim) -> SpaceDim {
    match dim {
        SetDim::Param => SpaceDim::Param,
        SetDim::Set => SpaceDim::Set,
    }
}

macro_rules! value_operation {
    ($name:ident, $fallible:ident) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the value is invalid, belongs to a foreign context, or the context interrupts the operation.
        #[must_use]
        #[track_caller]
        pub fn $name(self, value: impl IntoVal) -> Self {
            self.$fallible(value)
                .expect(concat!(stringify!($name), " failed"))
        }
    };
}

macro_rules! affine_comparison {
    ($name:ident, $fallible:ident, $bound:ident, $reverse:literal) => {
        operation!($name, $fallible, BasicSet, other: impl std::borrow::Borrow<Self>);

        #[doc = concat!("Construct the points satisfying `", stringify!($name), "`.")]
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if operands belong to different contexts.
        pub fn $fallible(self, other: impl std::borrow::Borrow<Self>) -> IslResult<BasicSet> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            let difference = if $reverse { other.try_sub(self)? } else { self.try_sub(other)? };
            difference.$bound()
        }
    };
}

macro_rules! set_comparison {
    ($name:ident, $fallible:ident, $basic:ident) => {
        operation!($name, $fallible, Set, other: impl std::borrow::Borrow<Self>);

        #[doc = concat!("Construct the points satisfying `", stringify!($name), "`.")]
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if operands belong to different contexts.
        pub fn $fallible(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Set> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            self.$basic(other).map(Set::from_basic_set)
        }
    };
}

impl Constraint {
    pub(crate) fn involves_column(&self, column: usize) -> IslResult<bool> {
        self.ctx().check_tick()?;
        let row = &self.0.coefficients;
        if !row[column].is_zero() {
            return Ok(true);
        }
        let local = self.local_space();
        let Some(last) = row[1 + local.space().total_dim()..]
            .iter()
            .rposition(|c| !c.is_zero())
        else {
            return Ok(false);
        };
        let first_local = 1 + local.space().total_dim();
        let mut active: Vec<_> = row[first_local..].iter().map(|c| !c.is_zero()).collect();
        for i in (0..=last).rev() {
            self.ctx().check_tick()?;
            if active[i] {
                let definition = local.divisions().row(i);
                if !definition[1 + column].is_zero() {
                    return Ok(true);
                }
                for (used, coefficient) in
                    active[..i].iter_mut().zip(&definition[1 + first_local..])
                {
                    *used |= !coefficient.is_zero();
                }
            }
        }
        Ok(false)
    }
}

impl Aff {
    pub(crate) fn try_normalize(&self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let Some((denominator, coefficients)) = self.finite_parts() else {
            return Ok(self.clone());
        };
        normalized(
            self.local_space().space().clone(),
            denominator.clone(),
            coefficients.to_vec(),
            self.local_space().divisions().clone(),
        )
    }

    /// Construct an affine constant.
    ///
    /// # Panics
    ///
    /// Panics if the local domain or the constant is invalid.
    #[must_use]
    pub fn val_on_domain(local: LocalSpace, value: impl IntoVal) -> Self {
        let value = value.into_val(local.ctx());
        if value.is_nan() {
            return Self::nan_on_domain(local);
        }
        let (numerator, denominator) = value
            .finite_parts()
            .expect("affine constant must be rational");
        let mut row = vec![Int::zero(); local.layout().constraint_width()];
        row[0] = numerator.clone();
        finite(local, denominator.clone(), row)
    }

    /// Construct the affine coordinate at the given position.
    ///
    /// # Panics
    ///
    /// Panics if the coordinate or the local domain is invalid or the context interrupts the operation.
    #[must_use]
    pub fn var_on_domain(local: LocalSpace, dim: SetDim, position: usize) -> Self {
        Self::try_var_on_domain(local, dim, position).expect("invalid affine coordinate")
    }

    /// Construct the affine coordinate at the given position.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid coordinate, local domain or interruption.
    pub fn try_var_on_domain(local: LocalSpace, dim: SetDim, position: usize) -> IslResult<Self> {
        local.ctx().check_tick()?;
        let dim = domain_dim(dim);
        if !local.is_set()
            || !local.divs_known()
            || local.space().dim(dim).is_none_or(|n| position >= n)
        {
            return Err(invalid("invalid affine coordinate"));
        }
        let mut row = vec![Int::zero(); local.layout().constraint_width()];
        row[super::affine_column(&local, dim, position)] = Int::one();
        Ok(finite(local, Int::one(), row))
    }

    /// Whether the affine expression is constant.
    #[must_use]
    pub fn is_cst(&self) -> bool {
        self.finite_parts()
            .is_none_or(|(_, row)| !seq::any_non_zero(&row[1..]))
    }

    /// Whether the expression is identically zero by inspection.
    #[must_use]
    pub fn plain_is_zero(&self) -> bool {
        self.finite_parts()
            .is_some_and(|(_, row)| !seq::any_non_zero(row))
    }

    /// Whether the expression uses any local division.
    #[must_use]
    pub fn involves_locals(&self) -> bool {
        self.finite_parts().is_some_and(|(_, row)| {
            seq::any_non_zero(&row[1 + self.local_space().space().total_dim()..])
        })
    }

    /// Whether any coordinate in the range affects the expression.
    ///
    /// # Panics
    ///
    /// Panics if the range is invalid or the context interrupts the operation.
    #[must_use]
    pub fn involves_dims(&self, dim: SetDim, first: usize, count: usize) -> bool {
        self.try_involves_dims(dim, first, count)
            .expect("invalid affine dimension range")
    }

    /// Check direct and transitive dependence on a range of coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid range or interruption.
    pub fn try_involves_dims(&self, dim: SetDim, first: usize, count: usize) -> IslResult<bool> {
        self.ctx().check_tick()?;
        let dim = domain_dim(dim);
        let local = self.local_space();
        let n = local.space().dim(dim).unwrap_or(0);
        if first > n || count > n - first {
            return Err(invalid("affine dimension range out of bounds"));
        }
        if count == 0 {
            return Ok(false);
        }
        let Some((_, row)) = self.finite_parts() else {
            return Ok(false);
        };
        let range = super::affine_column(local, dim, first)
            ..super::affine_column(local, dim, first) + count;
        let first_local = 1 + local.space().total_dim();
        let mut used: Vec<_> = row.iter().map(|c| !c.is_zero()).collect();
        for i in (0..local.n_div()).rev() {
            self.ctx().check_tick()?;
            if used[first_local + i] {
                for (mark, value) in used.iter_mut().zip(&local.divisions().row(i)[1..]) {
                    *mark |= !value.is_zero();
                }
            }
        }
        Ok(used[range].iter().any(|&mark| mark))
    }

    /// Extract a local division definition.
    ///
    /// # Panics
    ///
    /// Panics if the index is invalid or the context interrupts the operation.
    #[must_use]
    pub fn div(&self, position: usize) -> Self {
        self.try_div(position)
            .expect("invalid affine division index")
    }

    /// Extract a local division definition.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid index or interruption.
    pub fn try_div(&self, position: usize) -> IslResult<Self> {
        self.ctx().check_tick()?;
        if position >= self.local_space().n_div() {
            return Err(invalid("affine division index out of bounds"));
        }
        Ok(self.local_space().div(position))
    }

    /// Evaluate the expression at a point.
    ///
    /// # Panics
    ///
    /// Panics if spaces are incompatible or the context interrupts evaluation.
    #[must_use]
    pub fn eval(&self, point: &Point) -> Val {
        self.try_eval(point).expect("affine evaluation failed")
    }

    /// Evaluate the expression at a point.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_eval(&self, point: &Point) -> IslResult<Val> {
        self.ctx().assert_same(point.ctx());
        self.ctx().check_tick()?;
        if self.local_space().space() != point.space() {
            return Err(invalid("point and affine domain spaces differ"));
        }
        let (Some((denominator, coefficients)), Some((scale, points))) =
            (self.finite_parts(), point.rational_coordinates())
        else {
            return Ok(self.ctx().val_nan());
        };
        let mut values: Vec<_> = std::iter::once(scale).chain(points).cloned().collect();
        let divisions = self.local_space().divisions();
        if divisions.rows() != 0 && scale != &1 {
            return Err(invalid(
                "affine division evaluation requires an integer point",
            ));
        }
        for i in 0..divisions.rows() {
            self.ctx().check_tick()?;
            let row = divisions.row(i);
            let numerator = seq::inner_product(&row[1..=values.len()], &values);
            values.push(numerator.div_floor(&row[0]));
        }
        Ok(Val::from_integers(
            self.ctx(),
            seq::inner_product(coefficients, &values),
            denominator * scale,
        ))
    }

    /// Negate the expression.
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn neg(self) -> Self {
        let Some((denominator, row)) = self.finite_parts() else {
            return self;
        };
        finite(
            self.local_space().clone(),
            denominator.clone(),
            row.iter().map(std::ops::Neg::neg).collect(),
        )
    }

    operation!(add, try_add, Self, other: impl std::borrow::Borrow<Self>);
    operation!(sub, try_sub, Self, other: impl std::borrow::Borrow<Self>);

    /// Add two affine expressions.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_add(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        let (mut left, mut right) = align_affines(self, other)?;
        if left.is_nan() {
            return Ok(left);
        }
        if right.is_nan() {
            return Ok(right);
        }
        let (divisions, l, r) = merge_divisions(
            left.local_space().divisions(),
            right.local_space().divisions(),
        );
        left.expand_divs(divisions.clone(), &l);
        right.expand_divs(divisions, &r);
        let (d1, a) = left.finite_parts().expect("finite affine expression");
        let (d2, b) = right.finite_parts().expect("finite affine expression");
        let mut row = Vec::with_capacity(a.len());
        for (a, b) in a.iter().zip(b) {
            left.ctx().check_tick()?;
            row.push(&(a * d2) + &(b * d1));
        }
        normalized(
            left.local_space().space().clone(),
            d1 * d2,
            row,
            left.local_space().divisions().clone(),
        )
    }

    /// Subtract the second expression from the first.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_sub(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.try_add(other.neg())
    }

    value_operation!(add_constant_val, try_add_constant_val);
    value_operation!(scale_val, try_scale_val);
    value_operation!(scale_down_val, try_scale_down_val);
    value_operation!(mod_val, try_mod_val);

    /// Add a scalar constant.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid value or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to a different context.
    pub fn try_add_constant_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if value.finite_parts().is_none() && !value.is_nan() {
            return Err(invalid("affine constant must be rational"));
        }
        let constant = Self::val_on_domain(self.local_space().clone(), value);
        self.try_add(constant)
    }

    /// Multiply by a scalar.
    ///
    /// # Errors
    ///
    /// Returns an error for a nonrational value or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to a different context.
    pub fn try_scale_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        let (numerator, denominator) = value
            .finite_parts()
            .ok_or_else(|| invalid("affine scale must be rational"))?;
        self.scaled(numerator, denominator)
    }

    /// Divide by a scalar.
    ///
    /// # Errors
    ///
    /// Returns an error for a zero or nonrational value or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to a different context.
    pub fn try_scale_down_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        let (numerator, denominator) = value
            .finite_parts()
            .ok_or_else(|| invalid("affine scale must be rational"))?;
        if numerator <= &0 {
            return Err(invalid("affine scale divisor must be positive"));
        }
        self.scaled(denominator, numerator)
    }

    fn scaled(self, numerator: &Int, denominator: &Int) -> IslResult<Self> {
        let Some((old, coefficients)) = self.finite_parts() else {
            return Ok(self);
        };
        let mut row = Vec::with_capacity(coefficients.len());
        for coefficient in coefficients {
            self.ctx().check_tick()?;
            row.push(coefficient * numerator);
        }
        Ok(finite(self.local_space().clone(), old * denominator, row))
    }

    operation!(floor, try_floor, Self);
    operation!(ceil, try_ceil, Self);

    /// Round down to an integer.
    ///
    /// # Errors
    ///
    /// Returns an error if rounding is interrupted.
    pub fn try_floor(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let Some((denominator, row)) = self.finite_parts() else {
            return Ok(self);
        };
        if denominator == &1 {
            return Ok(self);
        }
        let mut quotient = Vec::with_capacity(row.len() + 1);
        let mut remainders = Vec::with_capacity(row.len());
        let half = denominator.div_floor(&Int::from(2));
        for coefficient in row {
            self.ctx().check_tick()?;
            let (mut q, mut r) = (
                coefficient.div_floor(denominator),
                coefficient.mod_floor(denominator),
            );
            if r > half {
                q += &Int::one();
                r -= denominator;
            }
            quotient.push(q);
            remainders.push(r);
        }
        if !seq::any_non_zero(&row[1..]) {
            quotient[0] = row[0].div_floor(denominator);
            return Ok(finite(self.local_space().clone(), Int::one(), quotient));
        }
        let ctx = self.ctx();
        let local = self.local_space().clone().add_division(
            Val::from_integer(ctx, denominator.clone()),
            IntVec::from_ints(ctx, remainders),
        );
        quotient.push(Int::one());
        normalized(
            local.space().clone(),
            Int::one(),
            quotient,
            local.divisions().clone(),
        )
    }

    /// Round up to an integer.
    ///
    /// # Errors
    ///
    /// Returns an error if rounding is interrupted.
    pub fn try_ceil(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let Some((denominator, row)) = self.finite_parts() else {
            return Ok(self);
        };
        if denominator == &1 {
            return Ok(self);
        }
        let mut shifted = row.to_vec();
        shifted[0] += denominator;
        shifted[0] -= &Int::one();
        finite(self.local_space().clone(), denominator.clone(), shifted).try_floor()
    }

    /// Take the floor remainder modulo an integer.
    ///
    /// # Errors
    ///
    /// Returns an error for a zero or noninteger modulus or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to a different context.
    pub fn try_mod_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if !value.is_integer() || !value.is_positive() {
            return Err(invalid("affine modulus must be a positive integer"));
        }
        let divided = self.clone().try_scale_down_val(&value)?.try_floor()?;
        self.try_sub(divided.try_scale_val(value)?)
    }

    operation!(pullback_aff, try_pullback_aff, Self, other: impl std::borrow::Borrow<Self>);
    operation!(pullback_multi_aff, try_pullback_multi_aff, Self, other: impl std::borrow::Borrow<MultiAff>);
    operation!(gist, try_gist, Self, context: impl std::borrow::Borrow<Set>);
    operation!(gist_params, try_gist_params, Self, context: impl std::borrow::Borrow<Set>);

    /// Substitute a scalar affine mapping.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_pullback_aff(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.try_pullback_multi_aff(MultiAff::from_aff(other))
    }

    /// Substitute a tuple of affine expressions.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_pullback_multi_aff(
        mut self,
        other: impl std::borrow::Borrow<MultiAff>,
    ) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        check_named_alignment(self.local_space().space(), other.space())?;
        self.align_params_to_mut(other.space());
        let other = other.align_params(self.local_space().space()).align_divs();
        if !self.local_space().space().tuple_is_equal(
            SpaceTuple::Set,
            other.space(),
            multi_result_tuple(other.space()),
        ) {
            return Err(invalid("pullback tuples differ"));
        }
        if other.involves_nan() {
            return Ok(Self::nan_on_domain(LocalSpace::from(
                expression_domain_space(other.space()),
            )));
        }
        crate::relation::algebra::pullback_aff(&self, &other, &mut || ctx.check_tick())
    }

    /// Simplify the expression using equalities that hold on a context.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_gist(mut self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.local_space().space(), context.space())?;
        self.align_params_to_mut(context.space());
        let context = context.align_params_to(self.local_space().space());
        if self.local_space().space() != context.space() {
            return Err(invalid("affine gist spaces differ"));
        }
        let Some((denominator, coefficients)) = self.finite_parts() else {
            return Ok(self);
        };
        let mut denominator = denominator.clone();
        let mut coefficients = coefficients.to_vec();
        let mut divisions = self.local_space().divisions().clone();
        let lifted = if divisions.rows() == 0 {
            context
        } else {
            let domain = context.add_set_dims(divisions.rows());
            let data = BasicRelationData::new(self.local_space().layout(), divisions.clone());
            let local = LocalSpace::from(domain.space().clone());
            let mut constraints = Vec::with_capacity(2 * data.div.rows());
            for i in 0..data.div.rows() {
                self.ctx().check_tick()?;
                for sign in [-1, 1] {
                    let row = simplify::div_constraint(&data, i, sign);
                    constraints.push(Constraint::inequality(
                        local.clone(),
                        IntVec::from_ints(self.ctx(), row),
                    ));
                }
            }
            let floor = BasicSet::from_constraints(local, constraints);
            domain.try_intersect(Set::from_basic_set(floor))?
        };
        let hull = lifted.try_affine_hull()?.into_core();
        let equalities = &hull.data().eq;
        let width = coefficients.len();
        let first_local = 1 + self.local_space().space().total_dim();
        for i in 0..equalities.rows() {
            self.ctx().check_tick()?;
            let eq = equalities.row(i);
            let Some(position) = seq::last_non_zero(eq) else {
                continue;
            };
            if position == 0 || position >= width {
                continue;
            }
            seq::elim(
                &mut coefficients,
                &eq[..width],
                position,
                Some(&mut denominator),
            );
            let start = position.saturating_sub(first_local - 1);
            for i in start..divisions.rows() {
                self.ctx().check_tick()?;
                let row = divisions.row_mut(i);
                if !row[1 + position].is_zero() {
                    let (den, row) = row.split_first_mut().expect("division denominator");
                    seq::elim(row, &eq[..width], position, Some(den));
                    simplify::normalize_div_expression(divisions.row_mut(i));
                }
            }
        }
        normalized(
            self.local_space().space().clone(),
            denominator,
            coefficients,
            divisions,
        )
    }

    pub(crate) fn substitute_nonlocal_equalities(&self, equalities: &DenseRows) -> IslResult<Self> {
        let Some((denominator, coefficients)) = self.finite_parts() else {
            return Ok(self.clone());
        };
        let space = self.local_space().space();
        let mut denominator = denominator.clone();
        let mut coefficients = coefficients.to_vec();
        let mut divisions = self.local_space().divisions().clone();
        let first_local = 1 + space.total_dim();
        for i in 0..equalities.rows() {
            self.ctx().check_tick()?;
            let eq = equalities.row(i);
            let Some(position) = seq::last_non_zero(eq).filter(|&p| p > 0 && p < first_local)
            else {
                continue;
            };
            let mut row = vec![Int::zero(); coefficients.len()];
            row[..first_local].clone_from_slice(&eq[..first_local]);
            seq::elim(&mut coefficients, &row, position, Some(&mut denominator));
            for j in 0..divisions.rows() {
                self.ctx().check_tick()?;
                let (den, coeffs) = divisions
                    .row_mut(j)
                    .split_first_mut()
                    .expect("division denominator");
                seq::elim(coeffs, &row, position, Some(den));
            }
        }
        normalized(space.clone(), denominator, coefficients, divisions)
    }

    /// Simplify using a parameter context.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_gist_params(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        let domain =
            Set::universe(set_space(self.local_space().space())).try_intersect_params(context)?;
        self.try_gist(domain)
    }

    pub(crate) fn try_relation(
        self,
        kind: ConstraintKind,
        strict: bool,
        rational: bool,
    ) -> IslResult<BasicSet> {
        self.ctx().check_tick()?;
        let local = self.local_space().clone();
        let Some((_, row)) = self.finite_parts() else {
            return Ok(BasicSet::empty(set_space(local.space())));
        };
        let mut data = BasicRelationData::new(local.layout(), local.divisions().clone());
        if rational {
            data.set_flags(crate::relation::BasicMapFlags::RATIONAL);
        }
        let mut row = row.to_vec();
        if strict {
            row[0] -= &Int::one();
        }
        match kind {
            ConstraintKind::Equality => data.eq.push(row),
            ConstraintKind::Inequality => data.ineq.push(row),
        }
        let tick = &mut || self.ctx().check_tick();
        simplify::add_known_div_constraints(&mut data, &mut *tick)?;
        simplify::simplify(&mut data, tick)?;
        simplify::finalize(&mut data, tick)?;
        Ok(BasicSet::from_core(RelationCore::from_data(
            local.space().clone(),
            data,
        )))
    }

    operation!(zero_basic_set, try_zero_basic_set, BasicSet);
    operation!(neg_basic_set, try_neg_basic_set, BasicSet);
    operation!(nonneg_basic_set, try_nonneg_basic_set, BasicSet);
    operation!(pos_basic_set, try_pos_basic_set, BasicSet);

    /// Return points where the expression vanishes.
    ///
    /// # Errors
    ///
    /// Returns an error if interrupted.
    pub fn try_zero_basic_set(self) -> IslResult<BasicSet> {
        self.try_relation(ConstraintKind::Equality, false, false)
    }

    /// Return points where the expression is negative.
    ///
    /// # Errors
    ///
    /// Returns an error if interrupted.
    pub fn try_neg_basic_set(self) -> IslResult<BasicSet> {
        self.neg().try_pos_basic_set()
    }

    /// Return points where the expression is nonnegative.
    ///
    /// # Errors
    ///
    /// Returns an error if interrupted.
    pub fn try_nonneg_basic_set(self) -> IslResult<BasicSet> {
        self.try_relation(ConstraintKind::Inequality, false, false)
    }

    /// Return points where the expression is positive.
    ///
    /// # Errors
    ///
    /// Returns an error if interrupted.
    pub fn try_pos_basic_set(self) -> IslResult<BasicSet> {
        self.try_relation(ConstraintKind::Inequality, true, false)
    }

    affine_comparison!(eq_basic_set, try_eq_basic_set, try_zero_basic_set, false);
    affine_comparison!(le_basic_set, try_le_basic_set, try_nonneg_basic_set, true);
    affine_comparison!(lt_basic_set, try_lt_basic_set, try_pos_basic_set, true);
    affine_comparison!(ge_basic_set, try_ge_basic_set, try_nonneg_basic_set, false);
    affine_comparison!(gt_basic_set, try_gt_basic_set, try_pos_basic_set, false);

    set_comparison!(eq_set, try_eq_set, try_eq_basic_set);
    set_comparison!(le_set, try_le_set, try_le_basic_set);
    set_comparison!(lt_set, try_lt_set, try_lt_basic_set);
    set_comparison!(ge_set, try_ge_set, try_ge_basic_set);
    set_comparison!(gt_set, try_gt_set, try_gt_basic_set);
    operation!(ne_set, try_ne_set, Set, other: impl std::borrow::Borrow<Self>);

    /// Return points where the expressions have unequal finite values.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_ne_set(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Set> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        let diff = self.try_sub(other)?;
        Set::from_basic_set(diff.clone().try_pos_basic_set()?)
            .try_union(Set::from_basic_set(diff.try_neg_basic_set()?))
    }
}

macro_rules! multi_comparison {
    ($name:ident, $fallible:ident, $reverse:literal, $strict:literal) => {
        operation!($name, $fallible, Set, other: impl std::borrow::Borrow<Self>);

        #[doc = concat!("Construct the lexicographic comparison set for `", stringify!($name), "`.")]
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn $fallible(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Set> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            if $reverse { other.lex_compare(self, $strict) } else { self.lex_compare(other, $strict) }
        }
    };
}

impl MultiAff {
    /// Construct a zero expression on the given space.
    ///
    /// # Panics
    ///
    /// Panics if the space lacks a result tuple.
    #[must_use]
    pub fn zero(space: Space) -> Self {
        let local = LocalSpace::from(expression_domain_space(&space));
        let n = space
            .tuple_dim(multi_result_tuple(&space))
            .expect("result tuple");
        Self::new_in_space(space, vec![Aff::zero_on_domain(local); n])
    }

    /// Construct the identity on equal domain and range tuples.
    ///
    /// # Panics
    ///
    /// Panics if domain and range tuples differ.
    #[must_use]
    pub fn identity(space: MapSpace) -> Self {
        Self::try_identity(space).expect("invalid identity space")
    }

    /// Construct the identity on equal domain and range tuples.
    ///
    /// # Errors
    ///
    /// Returns an error when the tuples differ or the context interrupts the operation.
    pub fn try_identity(space: MapSpace) -> IslResult<Self> {
        space.ctx().check_tick()?;
        let domain = space.clone().domain();
        let range = space.clone().range();
        if !domain.as_space().has_equal_tuples(range.as_space()) {
            return Err(invalid("identity tuples differ"));
        }
        let local = LocalSpace::from(domain.into_space());
        let n = local.space().dim(SpaceDim::Set).unwrap_or(0);
        let elements = (0..n)
            .map(|i| Aff::try_var_on_domain(local.clone(), SetDim::Set, i))
            .collect::<IslResult<_>>()?;
        Ok(Self::new(space, elements))
    }

    /// Construct the identity on a set tuple.
    ///
    /// # Panics
    ///
    /// Panics if the space has no set tuple.
    #[must_use]
    pub fn identity_on_domain(space: SetSpace) -> Self {
        Self::try_identity_on_domain(space).expect("invalid identity domain")
    }

    /// Construct the identity on a set tuple.
    ///
    /// # Errors
    ///
    /// Returns an error when the space has no set tuple or the computation is interrupted.
    pub fn try_identity_on_domain(space: SetSpace) -> IslResult<Self> {
        if !space.is_proper_set() {
            return Err(invalid("identity requires a proper set space"));
        }
        Self::try_identity(MapSpace::from_set(space))
    }

    /// Wrap an affine expression as a one-coordinate mapping.
    #[must_use]
    pub fn from_aff(affine: Aff) -> Self {
        let space = scalar_expression_space(affine.local_space().space().clone());
        Self::new_in_space(space, vec![affine])
    }

    fn transform(self, mut f: impl FnMut(Aff) -> IslResult<Aff>) -> IslResult<Self> {
        let (space, elements) = self.into_elements();
        let elements = elements
            .into_iter()
            .map(|aff| {
                space.ctx().check_tick()?;
                f(aff)
            })
            .collect::<IslResult<_>>()?;
        Ok(Self::new_in_space(space, elements))
    }

    /// Negate every coordinate.
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn neg(self) -> Self {
        let (space, elements) = self.into_elements();
        Self::new_in_space(space, elements.into_iter().map(Aff::neg).collect())
    }

    /// Round each coordinate down.
    #[must_use]
    pub fn floor(self) -> Self {
        let (space, elements) = self.into_elements();
        Self::new_in_space(space, elements.into_iter().map(Aff::floor).collect())
    }

    operation!(add, try_add, Self, other: impl std::borrow::Borrow<Self>);
    operation!(sub, try_sub, Self, other: impl std::borrow::Borrow<Self>);

    /// Add corresponding coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_add(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        let (left, right) = align_multis(self, other)?;
        if left.space() != right.space() {
            return Err(invalid("multi-affine spaces differ"));
        }
        let (space, left) = left.into_elements();
        let (_, right) = right.into_elements();
        let elements = left
            .into_iter()
            .zip(right)
            .map(|(l, r)| l.try_add(r))
            .collect::<IslResult<_>>()?;
        Ok(Self::new_in_space(space, elements))
    }

    /// Subtract corresponding coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_sub(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.try_add(other.neg())
    }

    value_operation!(scale_val, try_scale_val);
    value_operation!(scale_down_val, try_scale_down_val);

    /// Multiply each coordinate by a scalar.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid scale or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to a different context.
    pub fn try_scale_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if value.finite_parts().is_none() {
            return Err(invalid("affine scale must be rational"));
        }
        self.transform(|a| a.try_scale_val(&value))
    }

    /// Divide each coordinate by a scalar.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid divisor or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to a different context.
    pub fn try_scale_down_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if !value.is_finite() || !value.is_positive() {
            return Err(invalid(
                "affine scale divisor must be positive and rational",
            ));
        }
        self.transform(|a| a.try_scale_down_val(&value))
    }

    operation!(pullback_multi_aff, try_pullback_multi_aff, Self, other: impl std::borrow::Borrow<Self>);
    operation!(gist, try_gist, Self, context: impl std::borrow::Borrow<Set>);
    operation!(gist_params, try_gist_params, Self, context: impl std::borrow::Borrow<Set>);

    /// Compose two multi-affine mappings.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible tuples or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_pullback_multi_aff(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        let (outer, inner) = align_multis(self, other)?;
        if !expression_domain_space(outer.space()).tuple_is_equal(
            SpaceTuple::Set,
            inner.space(),
            multi_result_tuple(inner.space()),
        ) {
            return Err(invalid("pullback tuples differ"));
        }
        let result_space = if inner.space().is_map() {
            inner.space().join_raw(outer.space())
        } else {
            outer.space().clone().range_raw()
        };
        let inner = inner.align_divs();
        let ctx = outer.ctx();
        let elements = outer
            .iter()
            .map(|value| {
                if inner.involves_nan() {
                    return Ok(Aff::nan_on_domain(LocalSpace::from(
                        expression_domain_space(&result_space),
                    )));
                }
                crate::relation::algebra::pullback_aff(value, &inner, &mut || ctx.check_tick())
            })
            .collect::<IslResult<_>>()?;
        Ok(Self::new_in_space(result_space, elements))
    }

    /// Simplify each coordinate under a context.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_gist(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.space(), context.space())?;
        let affine = self.align_params(context.space());
        let context = context.align_params_to(affine.space());
        if expression_domain_space(affine.space()) != *context.space() {
            return Err(invalid("multi-affine gist spaces differ"));
        }
        affine.transform(|a| a.try_gist(context.clone()))
    }

    /// Simplify each coordinate under a parameter context.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_gist_params(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        let domain = Set::universe(set_space(&expression_domain_space(self.space())))
            .try_intersect_params(context)?;
        self.try_gist(domain)
    }

    fn lex_compare(self, other: Self, strict: bool) -> IslResult<Set> {
        self.ctx().check_tick()?;
        let (left, right) = align_multis(self, other)?;
        if left.space() != right.space() {
            return Err(invalid("lexicographic comparison spaces differ"));
        }
        let space = set_space(&expression_domain_space(left.space()));
        let mut result = Set::empty(space.clone());
        let mut prefix = Set::universe(space);
        let mut coordinates = left.iter().zip(right.iter()).peekable();
        while let Some((a, b)) = coordinates.next() {
            let diff = a.clone().try_sub(b.clone())?;
            if !strict && coordinates.peek().is_none() {
                let last = Set::from_basic_set(diff.neg().try_nonneg_basic_set()?);
                return result.try_union(prefix.try_intersect(last)?);
            }
            let smaller = Set::from_basic_set(diff.clone().try_neg_basic_set()?);
            result = result.try_union(prefix.clone().try_intersect(smaller)?)?;
            prefix = prefix.try_intersect(Set::from_basic_set(diff.try_zero_basic_set()?))?;
        }
        if strict {
            Ok(result)
        } else {
            result.try_union(prefix)
        }
    }

    multi_comparison!(lex_lt_set, try_lex_lt_set, false, true);
    multi_comparison!(lex_le_set, try_lex_le_set, false, false);
    multi_comparison!(lex_gt_set, try_lex_gt_set, true, true);
    multi_comparison!(lex_ge_set, try_lex_ge_set, true, false);
}
