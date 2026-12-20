//! Arithmetic, substitution, evaluation, and comparison of affine expressions.

use super::{
    Aff, Constraint, ConstraintKind, IntoVal, LocalSpace, MapSpace, MultiAff, SetSpace, Val,
    expression_domain_space, multi_result_tuple, scalar_expression_space,
};
use crate::int::Int;
use crate::local_space::merge_divisions;
use crate::math::{seq, simplify};
use crate::relation::{BasicRelationData, RelationCore, check_named_alignment};
use crate::storage::{DenseRows, IntVec};
use crate::{BasicSet, LimitResult, Point, Set, SetDim, Space, SpaceDim, SpaceTuple};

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
) -> Aff {
    let first_local = 1 + space.total_dim();
    let mut i = 0;
    while i < divisions.rows() {
        space.ctx().record_op();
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
                space.ctx().record_op();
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
            space.ctx().record_op();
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
            space.ctx().record_op();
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
        space.ctx().record_op();
        let column = first_local + i;
        if coefficients[column].is_zero()
            && (i + 1..divisions.rows()).all(|j| divisions.row(j)[column + 1].is_zero())
        {
            coefficients.remove(column);
            divisions.drop_rows(i, 1);
            divisions.drop_columns(column + 1, 1);
        }
    }
    finite(
        LocalSpace::from_parts(space, divisions),
        denominator,
        coefficients,
    )
}

fn set_space(space: &Space) -> SetSpace {
    SetSpace::try_from_space(space.clone()).expect("set-shaped space")
}

fn align_affines(mut left: Aff, mut right: Aff) -> (Aff, Aff) {
    let l = left.local_space().space();
    let r = right.local_space().space();
    check_named_alignment(l, r);
    assert!(l.has_equal_tuples(r), "affine domain tuples differ");
    left.align_params_to_mut(right.local_space().space());
    right.align_params_to_mut(left.local_space().space());
    (left, right)
}

fn align_multis(left: MultiAff, right: MultiAff) -> (MultiAff, MultiAff) {
    check_named_alignment(left.space(), right.space());
    let left = left.align_params(right.space());
    let right = right.align_params(left.space());
    (left, right)
}

fn domain_dim(dim: SetDim) -> SpaceDim {
    match dim {
        SetDim::Param => SpaceDim::Param,
        SetDim::Set => SpaceDim::Set,
    }
}

macro_rules! affine_comparison {
    ($name:ident, $bound:ident, $reverse:literal) => {
        #[doc = concat!("Construct the points satisfying `", stringify!($name), "`.")]
        ///
        /// # Errors
        ///
        /// Returns an error if the context is aborted or its operation quota is exceeded.
        ///
        /// # Panics
        ///
        /// Panics if operands belong to different contexts.
        #[track_caller]
        #[allow(clippy::should_implement_trait)]
        pub fn $name(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<BasicSet> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            let difference = if $reverse {
                other.sub(self)
            } else {
                self.sub(other)
            };
            difference.$bound()
        }
    };
}

macro_rules! set_comparison {
    ($name:ident, $basic:ident) => {
        #[doc = concat!("Construct the points satisfying `", stringify!($name), "`.")]
        ///
        /// # Errors
        ///
        /// Returns an error if the context is aborted or its operation quota is exceeded.
        ///
        /// # Panics
        ///
        /// Panics if operands belong to different contexts.
        #[track_caller]
        #[allow(clippy::should_implement_trait)]
        pub fn $name(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Set> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            self.$basic(other).map(Set::from_basic_set)
        }
    };
}

impl Constraint {
    pub(crate) fn involves_column(&self, column: usize) -> bool {
        self.ctx().record_op();
        let row = &self.0.coefficients;
        if !row[column].is_zero() {
            return true;
        }
        let local = self.local_space();
        let Some(last) = row[1 + local.space().total_dim()..]
            .iter()
            .rposition(|c| !c.is_zero())
        else {
            return false;
        };
        let first_local = 1 + local.space().total_dim();
        let mut active: Vec<_> = row[first_local..].iter().map(|c| !c.is_zero()).collect();
        for i in (0..=last).rev() {
            self.ctx().record_op();
            if active[i] {
                let definition = local.divisions().row(i);
                if !definition[1 + column].is_zero() {
                    return true;
                }
                for (used, coefficient) in
                    active[..i].iter_mut().zip(&definition[1 + first_local..])
                {
                    *used |= !coefficient.is_zero();
                }
            }
        }
        false
    }
}

impl Aff {
    pub(crate) fn normalize(&self) -> Aff {
        self.ctx().record_op();
        let Some((denominator, coefficients)) = self.finite_parts() else {
            return self.clone();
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
    #[track_caller]
    pub fn val_on_domain(local: LocalSpace, value: impl IntoVal) -> Self {
        local.ctx().record_op();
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
    #[track_caller]
    #[must_use]
    /// # Panics
    /// Panics if the domain or coordinate is invalid.
    pub fn var_on_domain(local: LocalSpace, dim: SetDim, position: usize) -> Self {
        local.ctx().record_op();
        let dim = domain_dim(dim);
        if !local.is_set()
            || !local.divs_known()
            || local.space().dim(dim).is_none_or(|n| position >= n)
        {
            panic!("invalid affine coordinate");
        }
        let mut row = vec![Int::zero(); local.layout().constraint_width()];
        row[super::affine_column(&local, dim, position)] = Int::one();
        finite(local, Int::one(), row)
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

    /// Check direct and transitive dependence on a range of coordinates.
    ///
    #[track_caller]
    #[must_use]
    /// # Panics
    /// Panics if the dimension range is invalid.
    pub fn involves_dims(&self, dim: SetDim, first: usize, count: usize) -> bool {
        self.ctx().record_op();
        let dim = domain_dim(dim);
        let local = self.local_space();
        let n = local.space().dim(dim).unwrap_or(0);
        assert!(
            first <= n && count <= n - first,
            "affine dimension range out of bounds"
        );
        if count == 0 {
            return false;
        }
        let Some((_, row)) = self.finite_parts() else {
            return false;
        };
        let range = super::affine_column(local, dim, first)
            ..super::affine_column(local, dim, first) + count;
        let first_local = 1 + local.space().total_dim();
        let mut used: Vec<_> = row.iter().map(|c| !c.is_zero()).collect();
        for i in (0..local.n_div()).rev() {
            self.ctx().record_op();
            if used[first_local + i] {
                for (mark, value) in used.iter_mut().zip(&local.divisions().row(i)[1..]) {
                    *mark |= !value.is_zero();
                }
            }
        }
        used[range].iter().any(|&mark| mark)
    }

    /// Extract a local division definition.
    ///
    #[track_caller]
    #[must_use]
    /// # Panics
    /// Panics if the division index is out of bounds.
    pub fn div(&self, position: usize) -> Self {
        self.ctx().record_op();
        assert!(
            position < self.local_space().n_div(),
            "affine division index out of bounds"
        );
        self.local_space().div(position)
    }

    /// Evaluate the expression at a point.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    #[must_use]
    pub fn eval(&self, point: &Point) -> Val {
        self.ctx().assert_same(point.ctx());
        self.ctx().record_op();
        assert!(
            self.local_space().space() == point.space(),
            "point and affine domain spaces differ"
        );
        let (Some((denominator, coefficients)), Some((scale, points))) =
            (self.finite_parts(), point.rational_coordinates())
        else {
            return self.ctx().val_nan();
        };
        let mut values: Vec<_> = std::iter::once(scale).chain(points).cloned().collect();
        let divisions = self.local_space().divisions();
        assert!(
            !(divisions.rows() != 0 && scale != &1),
            "affine division evaluation requires an integer point"
        );
        for i in 0..divisions.rows() {
            self.ctx().record_op();
            let row = divisions.row(i);
            let numerator = seq::inner_product(&row[1..=values.len()], &values);
            values.push(numerator.div_floor(&row[0]));
        }
        Val::from_integers(
            self.ctx(),
            seq::inner_product(coefficients, &values),
            denominator * scale,
        )
    }

    /// Negate the expression.
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    #[track_caller]
    pub fn neg(self) -> Self {
        self.ctx().record_op();
        let Some((denominator, row)) = self.finite_parts() else {
            return self;
        };
        finite(
            self.local_space().clone(),
            denominator.clone(),
            row.iter().map(std::ops::Neg::neg).collect(),
        )
    }

    /// Add two affine expressions.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn add(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().record_op();
        let (mut left, mut right) = align_affines(self, other);
        if left.is_nan() {
            return left;
        }
        if right.is_nan() {
            return right;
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
            left.ctx().record_op();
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
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn sub(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.add(other.neg())
    }

    /// Add a scalar constant.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to a different context.
    #[track_caller]
    #[must_use]
    pub fn add_constant_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.ctx().record_op();
        assert!(
            value.finite_parts().is_some() || value.is_nan(),
            "affine constant must be rational"
        );
        let constant = Self::val_on_domain(self.local_space().clone(), value);
        self.add(constant)
    }

    /// Multiply by a scalar.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to another context or is nonfinite.
    #[track_caller]
    #[must_use]
    pub fn scale_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.ctx().record_op();
        let (numerator, denominator) = value.finite_parts().expect("affine scale must be rational");
        self.scaled(numerator, denominator)
    }

    /// Divide by a scalar.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to another context or is not a positive rational.
    #[track_caller]
    #[must_use]
    pub fn scale_down_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.ctx().record_op();
        let (numerator, denominator) = value.finite_parts().expect("affine scale must be rational");
        assert!(numerator > &0, "affine scale divisor must be positive");
        self.scaled(denominator, numerator)
    }

    fn scaled(self, numerator: &Int, denominator: &Int) -> Self {
        let Some((old, coefficients)) = self.finite_parts() else {
            return self;
        };
        let mut row = Vec::with_capacity(coefficients.len());
        for coefficient in coefficients {
            self.ctx().record_op();
            row.push(coefficient * numerator);
        }
        finite(self.local_space().clone(), old * denominator, row)
    }

    /// Round down to an integer.
    ///
    #[track_caller]
    #[must_use]
    pub fn floor(self) -> Self {
        self.ctx().record_op();
        let Some((denominator, row)) = self.finite_parts() else {
            return self;
        };
        if denominator == &1 {
            return self;
        }
        let mut quotient = Vec::with_capacity(row.len() + 1);
        let mut remainders = Vec::with_capacity(row.len());
        let half = denominator.div_floor(&Int::from(2));
        for coefficient in row {
            self.ctx().record_op();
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
            return finite(self.local_space().clone(), Int::one(), quotient);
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
    #[track_caller]
    #[must_use]
    pub fn ceil(self) -> Self {
        self.ctx().record_op();
        let Some((denominator, row)) = self.finite_parts() else {
            return self;
        };
        if denominator == &1 {
            return self;
        }
        let mut shifted = row.to_vec();
        shifted[0] += denominator;
        shifted[0] -= &Int::one();
        finite(self.local_space().clone(), denominator.clone(), shifted).floor()
    }

    /// Take the floor remainder modulo an integer.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to another context or is not a positive integer.
    #[track_caller]
    #[must_use]
    pub fn mod_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.ctx().record_op();
        assert!(
            value.is_integer() && value.is_positive(),
            "affine modulus must be a positive integer"
        );
        let divided = self.clone().scale_down_val(&value).floor();
        self.sub(divided.scale_val(value))
    }

    /// Substitute a scalar affine mapping.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    #[must_use]
    pub fn pullback_aff(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.pullback_multi_aff(MultiAff::from_aff(other))
    }

    /// Substitute a tuple of affine expressions.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    #[must_use]
    pub fn pullback_multi_aff(mut self, other: impl std::borrow::Borrow<MultiAff>) -> Self {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        let ctx = self.ctx().clone();
        ctx.record_op();
        check_named_alignment(self.local_space().space(), other.space());
        self.align_params_to_mut(other.space());
        let other = other.align_params(self.local_space().space()).align_divs();
        if !self.local_space().space().tuple_is_equal(
            SpaceTuple::Set,
            other.space(),
            multi_result_tuple(other.space()),
        ) {
            panic!("pullback tuples differ");
        }
        if other.involves_nan() {
            return Self::nan_on_domain(LocalSpace::from(expression_domain_space(other.space())));
        }
        crate::relation::algebra::pullback_aff(&self, &other, &mut || {
            ctx.record_op();
            Ok(())
        })
        .expect("infallible pullback")
    }

    /// Simplify the expression using equalities that hold on a context.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn gist(mut self, context: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.local_space().space(), context.space());
        self.align_params_to_mut(context.space());
        let context = context.align_params_to(self.local_space().space());
        assert!(
            self.local_space().space() == context.space(),
            "affine gist spaces differ"
        );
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
            domain.intersect(Set::from_basic_set(floor))?
        };
        let hull = lifted.affine_hull()?.into_core();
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
        Ok(normalized(
            self.local_space().space().clone(),
            denominator,
            coefficients,
            divisions,
        ))
    }

    pub(crate) fn substitute_nonlocal_equalities(
        &self,
        equalities: &DenseRows,
    ) -> LimitResult<Self> {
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
        Ok(normalized(
            space.clone(),
            denominator,
            coefficients,
            divisions,
        ))
    }

    /// Simplify using a parameter context.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn gist_params(self, context: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        let domain =
            Set::universe(set_space(self.local_space().space())).intersect_params(context)?;
        self.gist(domain)
    }

    pub(crate) fn try_relation(
        self,
        kind: ConstraintKind,
        strict: bool,
        rational: bool,
    ) -> LimitResult<BasicSet> {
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

    /// Return points where the expression vanishes.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn zero_basic_set(self) -> LimitResult<BasicSet> {
        self.try_relation(ConstraintKind::Equality, false, false)
    }

    /// Return points where the expression is negative.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn neg_basic_set(self) -> LimitResult<BasicSet> {
        self.neg().pos_basic_set()
    }

    /// Return points where the expression is nonnegative.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn nonneg_basic_set(self) -> LimitResult<BasicSet> {
        self.try_relation(ConstraintKind::Inequality, false, false)
    }

    /// Return points where the expression is positive.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn pos_basic_set(self) -> LimitResult<BasicSet> {
        self.try_relation(ConstraintKind::Inequality, true, false)
    }

    affine_comparison!(eq_basic_set, zero_basic_set, false);
    affine_comparison!(le_basic_set, nonneg_basic_set, true);
    affine_comparison!(lt_basic_set, pos_basic_set, true);
    affine_comparison!(ge_basic_set, nonneg_basic_set, false);
    affine_comparison!(gt_basic_set, pos_basic_set, false);

    set_comparison!(eq_set, eq_basic_set);
    set_comparison!(le_set, le_basic_set);
    set_comparison!(lt_set, lt_basic_set);
    set_comparison!(ge_set, ge_basic_set);
    set_comparison!(gt_set, gt_basic_set);

    /// Return points where the expressions have unequal finite values.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn ne_set(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Set> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        let diff = self.sub(other);
        Set::from_basic_set(diff.clone().pos_basic_set()?)
            .union(Set::from_basic_set(diff.neg_basic_set()?))
    }
}

macro_rules! multi_comparison {
    ($name:ident, $reverse:literal, $strict:literal) => {
        #[doc = concat!("Construct the lexicographic comparison set for `", stringify!($name), "`.")]
        ///
        /// # Errors
        ///
        /// Returns an error if the context is aborted or its operation quota is exceeded.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        #[track_caller]
        #[allow(clippy::should_implement_trait)]
        pub fn $name(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Set> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            if $reverse {
                other.lex_compare(self, $strict)
            } else {
                self.lex_compare(other, $strict)
            }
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
    #[track_caller]
    #[must_use]
    /// # Panics
    /// Panics if the tuples differ.
    pub fn identity(space: MapSpace) -> Self {
        space.ctx().record_op();
        let domain = space.clone().domain();
        let range = space.clone().range();
        assert!(
            domain.as_space().has_equal_tuples(range.as_space()),
            "identity tuples differ"
        );
        let local = LocalSpace::from(domain.into_space());
        let n = local.space().dim(SpaceDim::Set).unwrap_or(0);
        let elements = (0..n)
            .map(|i| Aff::var_on_domain(local.clone(), SetDim::Set, i))
            .collect();
        Self::new(space, elements)
    }

    /// Construct the identity on a set tuple.
    ///
    #[track_caller]
    #[must_use]
    /// # Panics
    /// Panics if the domain has no set tuple.
    pub fn identity_on_domain(space: SetSpace) -> Self {
        assert!(
            space.is_proper_set(),
            "identity requires a proper set space"
        );
        Self::identity(MapSpace::from_set(space))
    }

    /// Wrap an affine expression as a one-coordinate mapping.
    #[must_use]
    pub fn from_aff(affine: Aff) -> Self {
        let space = scalar_expression_space(affine.local_space().space().clone());
        Self::new_in_space(space, vec![affine])
    }

    fn transform(self, mut f: impl FnMut(Aff) -> LimitResult<Aff>) -> LimitResult<Self> {
        let (space, elements) = self.into_elements();
        let elements = elements
            .into_iter()
            .map(|aff| {
                space.ctx().record_op();
                f(aff)
            })
            .collect::<LimitResult<_>>()?;
        Ok(Self::new_in_space(space, elements))
    }

    /// Negate every coordinate.
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    #[track_caller]
    pub fn neg(self) -> Self {
        self.ctx().record_op();
        let (space, elements) = self.into_elements();
        Self::new_in_space(space, elements.into_iter().map(Aff::neg).collect())
    }

    /// Round each coordinate down.
    #[must_use]
    #[track_caller]
    pub fn floor(self) -> Self {
        self.ctx().record_op();
        let (space, elements) = self.into_elements();
        Self::new_in_space(space, elements.into_iter().map(Aff::floor).collect())
    }

    /// Add corresponding coordinates.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn add(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().record_op();
        let (left, right) = align_multis(self, other);
        assert!(left.space() == right.space(), "multi-affine spaces differ");
        let (space, left) = left.into_elements();
        let (_, right) = right.into_elements();
        let elements = left.into_iter().zip(right).map(|(l, r)| l.add(r)).collect();
        Self::new_in_space(space, elements)
    }

    /// Subtract corresponding coordinates.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn sub(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.add(other.neg())
    }

    /// Multiply each coordinate by a scalar.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to another context or is nonfinite.
    #[track_caller]
    #[must_use]
    pub fn scale_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.ctx().record_op();
        assert!(
            value.finite_parts().is_some(),
            "affine scale must be rational"
        );
        let (space, elements) = self.into_elements();
        Self::new_in_space(
            space,
            elements.into_iter().map(|a| a.scale_val(&value)).collect(),
        )
    }

    /// Divide each coordinate by a scalar.
    ///
    /// # Panics
    ///
    /// Panics if the value belongs to another context or is not a positive rational.
    #[track_caller]
    #[must_use]
    pub fn scale_down_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.ctx().record_op();
        assert!(
            value.is_finite() && value.is_positive(),
            "affine scale divisor must be positive and rational"
        );
        let (space, elements) = self.into_elements();
        Self::new_in_space(
            space,
            elements
                .into_iter()
                .map(|a| a.scale_down_val(&value))
                .collect(),
        )
    }

    /// Compose two multi-affine mappings.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    #[must_use]
    pub fn pullback_multi_aff(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().record_op();
        let (outer, inner) = align_multis(self, other);
        if !expression_domain_space(outer.space()).tuple_is_equal(
            SpaceTuple::Set,
            inner.space(),
            multi_result_tuple(inner.space()),
        ) {
            panic!("pullback tuples differ");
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
                    return Aff::nan_on_domain(LocalSpace::from(expression_domain_space(
                        &result_space,
                    )));
                }
                crate::relation::algebra::pullback_aff(value, &inner, &mut || {
                    ctx.record_op();
                    Ok(())
                })
                .expect("infallible pullback")
            })
            .collect();
        Self::new_in_space(result_space, elements)
    }

    /// Simplify each coordinate under a context.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn gist(self, context: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.space(), context.space());
        let affine = self.align_params(context.space());
        let context = context.align_params_to(affine.space());
        assert!(
            expression_domain_space(affine.space()) == *context.space(),
            "multi-affine gist spaces differ"
        );
        affine.transform(|a| a.gist(context.clone()))
    }

    /// Simplify each coordinate under a parameter context.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn gist_params(self, context: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        let domain = Set::universe(set_space(&expression_domain_space(self.space())))
            .intersect_params(context)?;
        self.gist(domain)
    }

    fn lex_compare(self, other: Self, strict: bool) -> LimitResult<Set> {
        self.ctx().check_tick()?;
        let (left, right) = align_multis(self, other);
        assert!(
            left.space() == right.space(),
            "lexicographic comparison spaces differ"
        );
        let space = set_space(&expression_domain_space(left.space()));
        let mut result = Set::empty(space.clone());
        let mut prefix = Set::universe(space);
        let mut coordinates = left.iter().zip(right.iter()).peekable();
        while let Some((a, b)) = coordinates.next() {
            let diff = a.clone().sub(b.clone());
            if !strict && coordinates.peek().is_none() {
                let last = Set::from_basic_set(diff.neg().nonneg_basic_set()?);
                return result.union(prefix.intersect(last)?);
            }
            let smaller = Set::from_basic_set(diff.clone().neg_basic_set()?);
            result = result.union(prefix.clone().intersect(smaller)?)?;
            prefix = prefix.intersect(Set::from_basic_set(diff.zero_basic_set()?))?;
        }
        if strict {
            Ok(result)
        } else {
            result.union(prefix)
        }
    }

    multi_comparison!(lex_lt_set, false, true);
    multi_comparison!(lex_le_set, false, false);
    multi_comparison!(lex_gt_set, true, true);
    multi_comparison!(lex_ge_set, true, false);
}

macro_rules! linear_ops {
    ($ty:ty, $lhs:ty) => {
        impl std::ops::Neg for $lhs {
            type Output = $ty;
            #[track_caller]
            fn neg(self) -> Self::Output {
                <$ty>::neg(self.into())
            }
        }
        impl<T: IntoVal> std::ops::Mul<T> for $lhs {
            type Output = $ty;
            #[track_caller]
            fn mul(self, rhs: T) -> Self::Output {
                <$ty>::scale_val(self.into(), rhs)
            }
        }
        impl<T: IntoVal> std::ops::Div<T> for $lhs {
            type Output = $ty;
            #[track_caller]
            fn div(self, rhs: T) -> Self::Output {
                <$ty>::scale_down_val(self.into(), rhs)
            }
        }
        linear_pair!($ty, $lhs, $ty);
        linear_pair!($ty, $lhs, &$ty);
    };
}
macro_rules! linear_pair {
    ($ty:ty,$lhs:ty,$rhs:ty) => {
        impl std::ops::Add<$rhs> for $lhs {
            type Output = $ty;
            #[track_caller]
            fn add(self, rhs: $rhs) -> Self::Output {
                <$ty>::add(self.into(), rhs)
            }
        }
        impl std::ops::Sub<$rhs> for $lhs {
            type Output = $ty;
            #[track_caller]
            fn sub(self, rhs: $rhs) -> Self::Output {
                <$ty>::sub(self.into(), rhs)
            }
        }
    };
}
macro_rules! linear {
    ($ty:ty) => {
        impl $ty {
            #[must_use]
            #[track_caller]
            pub fn scale(self, factor: impl IntoVal) -> Self {
                self.scale_val(factor)
            }
            #[must_use]
            #[track_caller]
            pub fn scale_down(self, divisor: impl IntoVal) -> Self {
                self.scale_down_val(divisor)
            }
        }
        linear_ops!($ty, $ty);
        linear_ops!($ty, &$ty);
    };
}
linear!(Aff);
linear!(MultiAff);
impl Aff {
    /// Align parameters to the model, preserving the affine domain.
    #[must_use]
    #[track_caller]
    pub fn align_params(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        check_named_alignment(self.local_space().space(), model);
        self.ctx().record_op();
        self.align_params_to_mut(model);
        self
    }
    #[must_use]
    #[track_caller]
    pub fn add_constant(self, value: impl IntoVal) -> Self {
        self.add_constant_val(value)
    }
}
macro_rules! scalar_ops {
    ($lhs:ty) => {
        impl<T: IntoVal> std::ops::Add<T> for $lhs {
            type Output = Aff;
            #[track_caller]
            fn add(self, rhs: T) -> Aff {
                Aff::add_constant_val(self.into(), rhs)
            }
        }
        impl<T: IntoVal> std::ops::Sub<T> for $lhs {
            type Output = Aff;
            #[track_caller]
            fn sub(self, rhs: T) -> Aff {
                let value = rhs.into_val(self.ctx());
                Aff::add_constant_val(self.into(), -value)
            }
        }
        impl<T: IntoVal> std::ops::Rem<T> for $lhs {
            type Output = Aff;
            #[track_caller]
            fn rem(self, rhs: T) -> Aff {
                Aff::mod_val(self.into(), rhs)
            }
        }
    };
}
scalar_ops!(Aff);
scalar_ops!(&Aff);
macro_rules! integer_ops {
    ($rhs:ty,$($int:ty),*) => {$(
        impl std::ops::Add<$rhs> for $int {
            type Output=Aff;
            #[track_caller]
            fn add(self,rhs:$rhs)->Aff {rhs+self}
        }
        impl std::ops::Sub<$rhs> for $int {
            type Output=Aff;
            #[track_caller]
            fn sub(self,rhs:$rhs)->Aff {-rhs+self}
        }
        impl std::ops::Mul<$rhs> for $int {
            type Output=Aff;
            #[track_caller]
            fn mul(self,rhs:$rhs)->Aff {rhs*self}
        }
    )*}
}
integer_ops!(
    Aff, i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize
);
integer_ops!(
    &Aff, i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize
);
