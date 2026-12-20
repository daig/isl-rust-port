use super::poly::dimension_convenience;
use super::pw::{
    coalesce_pieces, coalesce_union_pieces, partition_binary, piecewise_operations,
    polynomial_union_entry, restrict_wrapped, set_involves_dims, transform_pieces,
    union_polynomial_domain, union_polynomial_visitors, update_optimum, with_expression_domain,
};
use super::{dim_size, normalize_range, set_space, space_dim};
use crate::aff::{
    expression_domain_space, multi_result_tuple, parameters_match, scalar_expression_space,
};
use crate::int::Int;
use crate::relation::check_named_alignment;
use crate::storage::IntVec;
use crate::template::pw::{
    FoldPwMeta, PwCore, PwDimValue, PwMeta, impl_pw_value, pw_dim_methods, pw_methods,
    scalar_pw_methods,
};
use crate::template::union::{UnionMergeEntry, UnionSingleCore, impl_union_entry, union_methods};
use crate::{
    BasicSet, Context, Id, IntoName, IntoVal, LimitResult, LpResult, Map, Point, PwQPolynomial,
    QPolynomial, Set, SetDim, SetSpace, Space, SpaceDim, UnionMap, UnionPwQPolynomial, UnionSet,
    Val,
};
use core::{fmt, ops::RangeBounds};
use std::rc::Rc;

impl_pw_value!(
    QPolynomialFold,
    involves_nan,
    fn is_default_omitted(&self) -> bool {
        self.is_empty()
    },
    fn validate_piece(&self, _: &Space, domain_space: Option<&Space>, domain: &Set) {
        let expected = domain_space.expect("fold domain space");
        assert_eq!(expected, domain.space(), "piece domain mismatch");
        assert_eq!(expected, self.domain_space(), "fold domain mismatch");
    }
);

/// The semantic reduction represented by a quasi-polynomial fold.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum FoldKind {
    Min,
    Max,
    List,
}

struct QPolynomialFoldInner {
    kind: FoldKind,
    domain_space: Space,
    elements: Vec<QPolynomial>,
}

impl Clone for QPolynomialFoldInner {
    fn clone(&self) -> Self {
        Self {
            kind: self.kind,
            domain_space: self.domain_space.clone(),
            elements: self.elements.clone(),
        }
    }
}

/// A finite min/max/list fold of quasi-polynomials on one domain space.
pub struct QPolynomialFold {
    core: Rc<QPolynomialFoldInner>,
}

impl Clone for QPolynomialFold {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
        }
    }
}

impl QPolynomialFold {
    #[must_use]
    pub fn empty(kind: FoldKind, space: SetSpace) -> Self {
        Self {
            core: crate::cow::new(QPolynomialFoldInner {
                kind,
                domain_space: space.into_space(),
                elements: Vec::new(),
            }),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.domain_space.ctx()
    }

    #[must_use]
    pub fn kind(&self) -> FoldKind {
        self.core.kind
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space {
        &self.core.domain_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.elements.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.elements.is_empty()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = QPolynomial> + '_ {
        self.core
            .elements
            .iter()
            .cloned()
            .inspect(|_| crate::cow::record_iterator_item())
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `value` has a different domain.
    pub fn add_piece(mut self, value: impl std::borrow::Borrow<QPolynomial>) -> Self {
        let value = value.borrow().clone();
        self.ctx().assert_same(value.ctx());
        assert_eq!(
            self.domain_space(),
            value.local_space().space(),
            "fold element has a different domain"
        );
        // Like folding on a common domain in C, NaN absorbs every other
        // element. The other elements have no effect on the reduction.
        if !value.is_nan() && self.involves_nan() {
            return self;
        }
        let elements = &mut crate::cow::make_mut(&mut self.core).elements;
        if value.is_nan() {
            elements.clear();
        }
        elements.push(value);
        self
    }

    pub(super) fn drop_params_mut(&mut self, position: usize, count: usize) {
        let inner = crate::cow::make_mut(&mut self.core);
        inner
            .domain_space
            .drop_dims_mut(SpaceDim::Param, position, count);
        for element in &mut inner.elements {
            element.drop_params_mut(position, count);
        }
    }

    pub(super) fn align_params_to_mut(&mut self, model: &Space) {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.domain_space(), model) {
            return;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.domain_space.align_params_to_mut(model);
        for element in &mut core.elements {
            element.align_params_to_mut(model);
        }
    }

    pub(super) fn involves_nan(&self) -> bool {
        self.core.elements.len() == 1 && self.core.elements[0].is_nan()
    }

    /// Compare the stored quasi-polynomial lists independent of their order.
    ///
    /// Like `isl_qpolynomial_fold_plain_is_equal`, this compares element
    /// multiplicity and ignores the reduction kind. Empty lists compare
    /// equal even when their domain spaces differ.
    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        if self.len() != other.len() {
            return false;
        }
        if self.is_empty() {
            return true;
        }
        let mut left: Vec<_> = self.core.elements.iter().collect();
        let mut right: Vec<_> = other.core.elements.iter().collect();
        left.sort_by(|left, right| left.plain_cmp(right));
        right.sort_by(|left, right| left.plain_cmp(right));
        left.into_iter()
            .zip(right)
            .all(|(left, right)| left.plain_is_equal(right))
    }
}

impl fmt::Debug for QPolynomialFold {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("QPolynomialFold")
            .field("kind", &self.core.kind)
            .field("domain_space", &self.core.domain_space)
            .field("element_count", &self.core.elements.len())
            .finish_non_exhaustive()
    }
}

#[derive(Clone)]
pub struct PwQPolynomialFold {
    core: PwCore<QPolynomialFold, FoldPwMeta>,
}

impl PwQPolynomialFold {
    coalesce_pieces!(QPolynomialFold);
    pw_methods!();

    scalar_pw_methods!();

    #[must_use]
    pub fn empty(kind: FoldKind, space: SetSpace) -> Self {
        let domain_space = space.into_space();
        Self::empty_with_domain(
            kind,
            scalar_expression_space(domain_space.clone()),
            domain_space,
        )
    }

    /// Create an empty piecewise fold on its full one-output space.
    ///
    /// # Panics
    ///
    /// Panics if the space does not have exactly one output dimension.
    #[must_use]
    #[track_caller]
    pub fn empty_in_space(kind: FoldKind, space: Space) -> Self {
        assert_eq!(
            space.tuple_dim(multi_result_tuple(&space)),
            Some(1),
            "scalar expression requires one output"
        );
        let domain_space = expression_domain_space(&space);
        Self::empty_with_domain(kind, space, domain_space)
    }

    fn empty_with_domain(kind: FoldKind, space: Space, domain_space: Space) -> Self {
        Self {
            core: PwCore::empty(space, FoldPwMeta { kind, domain_space }),
        }
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, QPolynomialFold)> + '_ {
        self.core.pieces()
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(self, domain: Set, value: QPolynomialFold) -> Self {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(value.ctx());
        Self {
            core: self.core.add_piece(domain, value),
        }
    }

    #[must_use]
    pub fn kind(&self) -> FoldKind {
        self.core.meta().kind
    }

    fn fold_same_space_mut(&mut self, other: Self) {
        self.ctx().assert_same(other.ctx());
        *self = self.clone().fold(other).expect("piecewise fold failed");
    }
}

impl fmt::Debug for PwQPolynomialFold {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwQPolynomialFold")
            .field("kind", &self.kind())
            .field("space", self.space())
            .field("piece_count", &self.len())
            .finish_non_exhaustive()
    }
}

/// A piecewise quasi-polynomial over heterogeneous domain spaces.
#[derive(Clone)]
pub struct UnionPwQPolynomialFold {
    core: UnionSingleCore<PwQPolynomialFold, FoldKind>,
}

impl UnionPwQPolynomialFold {
    coalesce_union_pieces!(
        |value: &Self| Self::empty(value.kind(), value.parameter_space().clone()),
        try_insert_separate_space
    );

    union_methods!(PwQPolynomialFold);

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(kind: FoldKind, parameter_space: Space) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self {
            core: UnionSingleCore::empty(kind, parameter_space),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if fold kinds differ, parameter alignment is impossible, or distinct
    /// piece domains cannot be proven disjoint. Partial overlap requires set algebra.
    pub fn add_piece(self, value: impl std::borrow::Borrow<PwQPolynomialFold>) -> Self {
        let value = value.borrow().clone();
        self.ctx().assert_same(value.ctx());
        if value.is_empty() {
            return self;
        }
        assert_eq!(self.kind(), value.kind(), "fold-kind mismatch");
        Self {
            core: self.core.insert_merging(value),
        }
    }

    #[must_use]
    pub fn involves_nan(&self) -> bool {
        self.core.involves_nan()
    }

    #[must_use]
    pub fn kind(&self) -> FoldKind {
        *self.core.meta()
    }
}

impl Extend<crate::PwQPolynomialFold> for UnionPwQPolynomialFold {
    fn extend<I: IntoIterator<Item = crate::PwQPolynomialFold>>(&mut self, iter: I) {
        *self = iter.into_iter().fold(self.clone(), Self::add_piece);
    }
}

impl fmt::Debug for UnionPwQPolynomialFold {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwQPolynomialFold")
            .field("kind", &self.kind())
            .field("parameter_space", self.parameter_space())
            .field("entry_count", &self.len())
            .finish()
    }
}

impl UnionMergeEntry for PwQPolynomialFold {
    fn merge_same_space_mut(&mut self, other: Self) {
        self.fold_same_space_mut(other);
    }
}

polynomial_union_entry!(PwQPolynomialFold, QPolynomialFold);

impl FoldKind {
    #[must_use]
    pub fn negate(self) -> Self {
        match self {
            Self::Min => Self::Max,
            Self::Max => Self::Min,
            Self::List => Self::List,
        }
    }

    fn better(self) -> i32 {
        if self == Self::Max { -1 } else { 1 }
    }
}

fn qpolynomial_sign(domain: &Set, qp: &QPolynomial) -> LimitResult<i32> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    if qp.is_cst() {
        return Ok(if qp.is_zero() { 1 } else { qp.sgn() });
    }
    if qp.n_div() != 0 {
        return Ok(0);
    }
    if qp.checked_isa_aff()? {
        let aff = qp.clone().checked_as_aff()?;
        let row = aff.coefficients().expect("finite affine polynomial");
        let denominator = aff.denominator().expect("finite affine polynomial");
        match domain.solve_lp_rounded(false, &row, &denominator)? {
            LpResult::Empty => return Ok(1),
            LpResult::Optimal { value, .. } if value.is_non_negative() => return Ok(1),
            _ => {}
        }
        return Ok(match domain.solve_lp_rounded(true, &row, denominator)? {
            LpResult::Optimal { value, .. } if value.is_non_positive() => -1,
            _ => 0,
        });
    }
    let position = qp.variable_position().expect("nonconstant polynomial");
    let mut row = vec![Int::zero(); 1 + qp.domain_space().total_dim()];
    row[1 + position] = Int::one();
    let row = IntVec::from_ints(qp.ctx(), row);
    let LpResult::Optimal { value: lower, .. } = domain.solve_lp_rounded(false, &row, 1)? else {
        return Ok(0);
    };
    let base = QPolynomial::variable(qp.local_space().clone(), position);
    let lower = QPolynomial::constant(qp.local_space().clone(), lower);
    let mut remainder = qp.coefficient(qp.coefficient_count() - 1);
    let mut quotient = remainder.clone();
    for i in (0..qp.coefficient_count() - 1).rev() {
        qp.ctx().check_tick()?;
        remainder = remainder.mul(lower.clone())?.add(qp.coefficient(i))?;
        if i != 0 {
            quotient = quotient.mul(base.clone())?.add(remainder.clone())?;
        }
    }
    if quotient.is_zero() {
        return qpolynomial_sign(domain, &remainder);
    }
    if remainder.is_zero() {
        return qpolynomial_sign(domain, &quotient);
    }
    let remainder = qpolynomial_sign(domain, &remainder)?;
    if remainder != 0 && qpolynomial_sign(domain, &quotient)? == remainder {
        Ok(remainder)
    } else {
        Ok(0)
    }
}

fn merge_lists(
    domain: &Set,
    mut left: Vec<QPolynomial>,
    mut right: Vec<QPolynomial>,
    better: i32,
) -> LimitResult<Vec<QPolynomial>> {
    for qp in left.iter().chain(&right) {
        domain.ctx().assert_same(qp.ctx());
    }
    for i in (0..right.len()).rev() {
        domain.ctx().check_tick()?;
        for j in (0..left.len()).rev() {
            domain.ctx().check_tick()?;
            if left[j].plain_is_equal(&right[i]) {
                right.remove(i);
                break;
            }
            let difference = left[j].clone().sub(right[i].clone())?;
            let sign = qpolynomial_sign(domain, &difference)?;
            if sign == 0 {
                continue;
            }
            if sign != better {
                right.remove(i);
                break;
            }
            left.remove(j);
        }
    }
    left.extend(right);
    Ok(left)
}

impl QPolynomialFold {
    dimension_convenience!();

    #[must_use]
    #[track_caller]
    pub fn from_qpolynomial(kind: FoldKind, qp: QPolynomial) -> Self {
        Self::empty(kind, set_space(qp.domain_space().clone())).add_piece(qp)
    }

    #[must_use]
    pub fn is_nan(&self) -> bool {
        self.involves_nan()
    }

    #[must_use]
    pub fn space(&self) -> Space {
        scalar_expression_space(self.domain_space().clone())
    }

    #[must_use]
    pub fn dim(&self, dim: SetDim) -> usize {
        dim_size(self.domain_space(), dim)
    }

    /// # Panics
    /// Panics for an invalid dimension range.
    #[track_caller]
    pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
        self.ctx().clone().structural(|| {
            self.checked_involves_dims(dim, range)
                .expect("dimension range")
        })
    }
    /// Test whether the expression depends on any of the selected dimensions.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub(crate) fn checked_involves_dims(
        &self,
        dim: SetDim,
        range: impl RangeBounds<usize>,
    ) -> LimitResult<bool> {
        self.ctx().check_tick()?;
        let (first, count) = normalize_range(self.dim(dim), range);
        for qp in self.iter() {
            if qp.checked_involves_dims(dim, first..first + count)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Combine the two folds.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn fold(mut self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        self.check_compatible(&other);
        let other = Rc::unwrap_or_clone(other.core);
        crate::cow::make_mut(&mut self.core)
            .elements
            .extend(other.elements);
        Ok(self)
    }

    #[track_caller]
    fn check_compatible(&self, other: &Self) {
        self.ctx().assert_same(other.ctx());
        assert!(
            !(self.kind() != other.kind() || self.domain_space() != other.domain_space()),
            "incompatible polynomial fold spaces or kinds"
        );
    }

    /// Combine the two folds and prune dominated expressions on the given domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the operand spaces or fold kinds are incompatible.
    pub fn fold_on_domain(
        mut self,
        domain: &Set,
        other: impl std::borrow::Borrow<Self>,
    ) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        self.check_compatible(&other);
        assert!(
            self.domain_space() == domain.space(),
            "polynomial fold and set domains differ"
        );
        if self.is_empty() || other.is_nan() {
            return Ok(other);
        }
        if other.is_empty() || self.is_nan() {
            return Ok(self);
        }
        let better = self.kind().better();
        let elements = &mut crate::cow::make_mut(&mut self.core).elements;
        *elements = merge_lists(
            domain,
            std::mem::take(elements),
            Rc::unwrap_or_clone(other.core).elements,
            better,
        )?;
        Ok(self)
    }

    /// Add the quasi-polynomial to each member of the fold.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the operand spaces or fold kinds are incompatible.
    pub fn add_qpolynomial(self, qp: impl std::borrow::Borrow<QPolynomial>) -> LimitResult<Self> {
        let qp = qp.borrow().clone();
        self.ctx().assert_same(qp.ctx());
        self.ctx().check_tick()?;
        assert!(
            qp.domain_space() == self.domain_space(),
            "polynomial and fold domains differ"
        );
        self.map(self.kind(), self.domain_space().clone(), |entry| {
            entry.add(qp.clone())
        })
    }

    /// Add two folds and prune dominated sums on the given domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn add_on_domain(
        self,
        domain: &Set,
        other: impl std::borrow::Borrow<Self>,
    ) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        self.check_compatible(&other);
        if self.is_empty() {
            return Ok(other);
        }
        if other.is_empty() {
            return Ok(self);
        }
        if self.len() == 1 && other.len() != 1 {
            return other.add_on_domain(domain, self);
        }
        let mut entries = other.iter();
        let first = entries.next().expect("nonempty fold");
        let mut result = self.clone().add_qpolynomial(first)?;
        for entry in entries {
            self.ctx().check_tick()?;
            result = result.fold_on_domain(domain, self.clone().add_qpolynomial(entry)?)?;
        }
        Ok(result)
    }

    fn map(
        &self,
        kind: FoldKind,
        space: Space,
        mut f: impl FnMut(QPolynomial) -> LimitResult<QPolynomial>,
    ) -> LimitResult<Self> {
        self.ctx().assert_same(space.ctx());
        self.ctx().check_tick()?;
        let mut elements = Vec::with_capacity(self.len());
        for qp in self.iter() {
            self.ctx().check_tick()?;
            elements.push(f(qp)?);
        }
        Ok(Self {
            core: crate::cow::new(QPolynomialFoldInner {
                kind,
                domain_space: space,
                elements,
            }),
        })
    }

    pub(super) fn reset_domain_space(&self, space: Space) -> Self {
        self.ctx().assert_same(space.ctx());
        let elements = self
            .iter()
            .map(|element| element.reset_domain_space(space.clone()))
            .collect();
        Self {
            core: crate::cow::new(QPolynomialFoldInner {
                kind: self.kind(),
                domain_space: space,
                elements,
            }),
        }
    }

    #[must_use]
    /// Set the name of the selected dimension.
    ///
    /// # Panics
    ///
    /// Panics if the dimension position is out of range.
    pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self {
        self.ctx().clone().structural(|| {
            self.checked_set_dim_name(dim, pos, name)
                .expect("polynomial dimension naming failed")
        })
    }

    /// Set the name of the selected dimension.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    ///
    /// # Panics
    ///
    /// Panics if the dimension position is out of range.
    #[track_caller]
    pub(crate) fn checked_set_dim_name<'a>(
        self,
        dim: SetDim,
        pos: usize,
        name: impl IntoName<'a>,
    ) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        assert!(
            pos < self.dim(dim),
            "polynomial dimension position out of bounds"
        );
        let space = self
            .domain_space()
            .clone()
            .set_dim_name(space_dim(dim), pos, name);
        self.map(self.kind(), space.clone(), |qp| {
            Ok(qp.reset_domain_space(space.clone()))
        })
    }

    #[must_use]
    /// Align the parameters to the model by identifier.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn align_params(self, model: &Space) -> Self {
        self.ctx().clone().structural(|| {
            self.ctx().assert_same(model.ctx());
            self.checked_align_params(model)
                .expect("polynomial fold parameter alignment failed")
        })
    }

    /// Align the parameters to the model by identifier.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub(crate) fn checked_align_params(self, model: &Space) -> LimitResult<Self> {
        self.ctx().assert_same(model.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.domain_space(), model);
        if parameters_match(self.domain_space(), model) {
            return Ok(self);
        }
        let (space, _) = self.domain_space().align_params_to(model);
        self.map(self.kind(), space, |qp| qp.checked_align_params(model))
    }

    /// Multiply by a rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        let kind = scaled_kind(self.kind(), &value);
        if value.is_zero() {
            return Ok(Self::empty(kind, set_space(self.domain_space().clone())));
        }
        self.map(kind, self.domain_space().clone(), |qp| qp.scale_val(&value))
    }

    /// Divide by a nonzero rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the divisor is zero or not rational.
    pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        assert!(
            value.is_finite() && !value.is_zero(),
            "expecting nonzero rational divisor"
        );
        self.scale_val(value.inv())
    }

    /// Evaluate at the point in the expression domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the point is incompatible with the domain or the value is a list fold.
    pub fn eval(&self, point: &Point) -> LimitResult<Val> {
        self.ctx().assert_same(point.ctx());
        self.ctx().check_tick()?;
        assert!(
            self.domain_space() == point.space(),
            "point and polynomial fold spaces differ"
        );
        assert!(
            matches!(self.kind(), FoldKind::Max | FoldKind::Min),
            "cannot evaluate list polynomial fold"
        );
        let mut result = None;
        for qp in self.iter() {
            self.ctx().check_tick()?;
            result = Some(update_optimum(
                result,
                qp.eval(point)?,
                self.kind() == FoldKind::Max,
            ));
        }
        Ok(result.unwrap_or_else(|| self.ctx().val(0)))
    }

    /// Visit the quasi-polynomials in the fold.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation. Callback errors are propagated.
    #[track_caller]
    pub fn foreach_qpolynomial(
        &self,
        mut f: impl FnMut(QPolynomial) -> LimitResult<()>,
    ) -> LimitResult<()> {
        self.ctx().check_tick()?;
        for qp in self.iter() {
            self.ctx().check_tick()?;
            f(qp)?;
        }
        Ok(())
    }

    /// Replace the selected variables with the given quasi-polynomials.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn substitute(self, dim: SetDim, first: usize, subs: &[QPolynomial]) -> LimitResult<Self> {
        for sub in subs {
            self.ctx().assert_same(sub.ctx());
        }
        self.map(self.kind(), self.domain_space().clone(), |qp| {
            qp.substitute(dim, first, subs)
        })
    }

    /// Simplify the expression with the given equalities.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn substitute_equalities(
        self,
        equalities: impl std::borrow::Borrow<BasicSet>,
    ) -> LimitResult<Self> {
        let equalities = equalities.borrow().clone();
        self.ctx().assert_same(equalities.ctx());
        self.map(self.kind(), self.domain_space().clone(), |qp| {
            qp.substitute_equalities(equalities.clone())
        })
    }

    /// Simplify the expression using the given context.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn gist(self, context: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        self.map(self.kind(), self.domain_space().clone(), |qp| {
            qp.gist(context.clone())
        })
    }

    /// Simplify the expression using the given parameter constraints.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn gist_params(self, context: impl std::borrow::Borrow<Set>) -> LimitResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        self.ctx().check_tick()?;
        let context =
            Set::universe(set_space(self.domain_space().clone())).intersect_params(context)?;
        self.checked_align_params(context.space())?.gist(context)
    }

    /// Project the expression domain onto its parameter space.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn project_domain_on_params(self) -> LimitResult<Self> {
        self.map(
            self.kind(),
            self.domain_space().clone().params(),
            QPolynomial::project_domain_on_params,
        )
    }

    pub(super) fn lift_with_domain(&self, space: &Space) -> LimitResult<Self> {
        self.ctx().assert_same(space.ctx());
        self.map(self.kind(), space.clone(), |qp| qp.lift_with_domain(space))
    }

    #[must_use]
    /// Insert dimensions at the given position.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn insert_dims(self, dim: SetDim, pos: usize, count: usize) -> Self {
        self.ctx().clone().structural(|| {
            self.checked_insert_dims(dim, pos, count)
                .expect("polynomial fold dimension insertion failed")
        })
    }

    /// Insert dimensions at the given position.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub(crate) fn checked_insert_dims(
        self,
        dim: SetDim,
        pos: usize,
        count: usize,
    ) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        assert!(
            pos <= self.dim(dim),
            "polynomial fold dimension position out of bounds"
        );
        let space = self
            .domain_space()
            .clone()
            .insert_dims(space_dim(dim), pos, count);
        self.map(self.kind(), space, |qp| {
            qp.checked_insert_dims(dim, pos, count)
        })
    }

    #[must_use]
    /// Append dimensions to the selected tuple or parameter list.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn add_dims(self, dim: SetDim, count: usize) -> Self {
        self.ctx().clone().structural(|| {
            self.checked_add_dims(dim, count)
                .expect("polynomial fold dimension insertion failed")
        })
    }

    /// Append dimensions to the selected tuple or parameter list.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub(crate) fn checked_add_dims(self, dim: SetDim, count: usize) -> LimitResult<Self> {
        let pos = self.dim(dim);
        self.checked_insert_dims(dim, pos, count)
    }

    #[must_use]
    /// Drop the selected dimensions and their terms.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self {
        self.ctx().clone().structural(|| {
            self.checked_drop_dims(dim, range)
                .expect("polynomial fold dimension drop failed")
        })
    }

    /// Drop the selected dimensions and their terms.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub(crate) fn checked_drop_dims(
        self,
        dim: SetDim,
        range: impl RangeBounds<usize>,
    ) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        let (pos, count) = normalize_range(self.dim(dim), range);
        let space = self
            .domain_space()
            .clone()
            .drop_dims(space_dim(dim), pos, count);
        self.map(self.kind(), space, |qp| {
            qp.checked_drop_dims(dim, pos..pos + count)
        })
    }

    #[must_use]
    /// Move the selected dimensions between parameters and the set tuple.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn move_dims(
        self,
        dst: SetDim,
        dst_pos: usize,
        src: SetDim,
        range: impl RangeBounds<usize>,
    ) -> Self {
        self.ctx().clone().structural(|| {
            self.checked_move_dims(dst, dst_pos, src, range)
                .expect("polynomial fold dimension move failed")
        })
    }

    /// Move the selected dimensions between parameters and the set tuple.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub(crate) fn checked_move_dims(
        self,
        dst: SetDim,
        dst_pos: usize,
        src: SetDim,
        range: impl RangeBounds<usize>,
    ) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        let (pos, count) = normalize_range(self.dim(src), range);
        assert!(
            !(dst_pos > self.dim(dst) || (dst == src && count != 0 && dst_pos != pos)),
            "invalid polynomial fold dimension move"
        );
        let space = self.domain_space().clone().move_dims(
            space_dim(dst),
            dst_pos,
            space_dim(src),
            pos,
            count,
        );
        self.map(self.kind(), space, |qp| {
            qp.checked_move_dims(dst, dst_pos, src, pos..pos + count)
        })
    }

    fn covers_on_domain(&self, domain: &Set, other: &Self) -> LimitResult<bool> {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        self.check_compatible(other);
        let covers = if self.kind() == FoldKind::Max { 1 } else { -1 };
        for covered in other.iter() {
            let mut matched = false;
            for covering in self.iter() {
                self.ctx().check_tick()?;
                let difference = covering.sub(covered.clone())?;
                if qpolynomial_sign(domain, &difference)? == covers {
                    matched = true;
                    break;
                }
            }
            if !matched {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[track_caller]
fn scaled_kind(kind: FoldKind, value: &Val) -> FoldKind {
    assert!(value.is_finite(), "expecting rational factor");
    if value.is_negative() {
        kind.negate()
    } else {
        kind
    }
}

impl PwDimValue for QPolynomialFold {
    fn insert_domain_or_param_dims_mut(&mut self, dim: SpaceDim, pos: usize, count: usize) {
        let dim = if dim == SpaceDim::Param {
            SetDim::Param
        } else {
            SetDim::Set
        };
        *self = self.clone().insert_dims(dim, pos, count);
    }

    fn drop_domain_or_param_dims_mut(&mut self, dim: SpaceDim, pos: usize, count: usize) {
        let dim = if dim == SpaceDim::Param {
            SetDim::Param
        } else {
            SetDim::Set
        };
        *self = self.clone().drop_dims(dim, pos..pos + count);
    }

    fn move_domain_and_param_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    ) {
        let dim = |dim| {
            if dim == SpaceDim::Param {
                SetDim::Param
            } else {
                SetDim::Set
            }
        };
        *self = self
            .clone()
            .move_dims(dim(dst), dst_pos, dim(src), src_pos..src_pos + count);
    }
}

impl PwQPolynomialFold {
    pw_dim_methods!();
    piecewise_operations!(QPolynomialFold);

    #[must_use]
    pub fn zero(space: Space, kind: FoldKind) -> Self {
        Self::empty_in_space(kind, space)
    }

    #[must_use]
    /// Construct a piecewise expression with the given guard.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn from_piece(domain: Set, fold: QPolynomialFold) -> Self {
        domain.ctx().clone().structural(|| {
            domain.ctx().assert_same(fold.ctx());
            Self::checked_from_piece(domain, fold)
                .expect("piecewise polynomial fold construction failed")
        })
    }

    /// Construct a piecewise expression with the given guard.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub(crate) fn checked_from_piece(domain: Set, fold: QPolynomialFold) -> LimitResult<Self> {
        domain.ctx().assert_same(fold.ctx());
        domain.ctx().check_tick()?;
        assert!(
            domain.space() == fold.domain_space(),
            "piece and polynomial fold spaces differ"
        );
        Ok(Self::empty(fold.kind(), domain.set_space()).add_piece(domain, fold))
    }

    #[must_use]
    #[track_caller]
    pub fn from_qpolynomial_fold(fold: QPolynomialFold) -> Self {
        let space = set_space(fold.domain_space().clone());
        Self::empty(fold.kind(), space.clone()).add_piece(Set::universe(space), fold)
    }

    #[must_use]
    /// Construct the expression from a piecewise quasi-polynomial.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn from_pw_qpolynomial(kind: FoldKind, pwqp: PwQPolynomial) -> Self {
        pwqp.ctx().record_op();
        let mut result =
            Self::empty_with_domain(kind, pwqp.space().clone(), pwqp.domain_space().clone());
        for (domain, qp) in pwqp.into_pieces() {
            result.ctx().record_op();
            result = result.add_piece(domain, QPolynomialFold::from_qpolynomial(kind, qp));
        }
        result
    }

    #[must_use]
    pub fn size(&self) -> usize {
        self.pieces().map(|(_, fold)| fold.len()).sum()
    }

    #[must_use]
    pub fn isa_qpolynomial_fold(&self) -> bool {
        self.is_empty()
            || (self.len() == 1
                && self
                    .pieces()
                    .next()
                    .is_some_and(|(domain, _)| domain.plain_is_universe()))
    }

    /// Extract a single fold defined on the full domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the expression is not a single fold on the full domain.
    pub fn as_qpolynomial_fold(self) -> LimitResult<QPolynomialFold> {
        self.ctx().check_tick()?;
        assert!(
            self.isa_qpolynomial_fold(),
            "piecewise polynomial fold is not a single fold"
        );
        Ok(self.pieces().next().map_or_else(
            || QPolynomialFold::empty(self.kind(), set_space(self.domain_space().clone())),
            |(_, fold)| fold,
        ))
    }

    /// Replace the expression space while preserving its dimension layout.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the operand spaces or fold kinds are incompatible.
    pub fn reset_space(self, space: impl std::borrow::Borrow<Space>) -> LimitResult<Self> {
        let space = space.borrow().clone();
        self.ctx().assert_same(space.ctx());
        self.ctx().check_tick()?;
        assert!(
            space.tuple_dim(multi_result_tuple(&space)) == Some(1),
            "scalar expression requires one output"
        );
        let domain = expression_domain_space(&space);
        let value = self.reset_domain_space(domain)?;
        let core = PwCore::empty(space, value.core.meta().clone());
        Ok(Self {
            core: transform_pieces(value.core, core, |domain, value| Ok((domain, value)))?,
        })
    }

    /// Combine the two folds.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn fold(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.binary(other, QPolynomialFold::fold_on_domain)
    }

    /// Add the expressions on their common domain and keep unmatched pieces.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    #[allow(
        clippy::should_implement_trait,
        reason = "Named arithmetic propagates operation limits"
    )]
    pub fn add(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.binary(other, QPolynomialFold::add_on_domain)
    }

    fn binary(
        self,
        other: Self,
        mut f: impl FnMut(QPolynomialFold, &Set, QPolynomialFold) -> LimitResult<QPolynomialFold>,
    ) -> LimitResult<Self> {
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.space(), other.space());
        let left = self.checked_align_params(other.space())?;
        let right = other.checked_align_params(left.space())?;
        assert!(
            !(left.space() != right.space() || left.domain_space() != right.domain_space()),
            "piecewise polynomial fold spaces differ"
        );
        if left.is_empty() {
            return Ok(right);
        }
        if right.is_empty() {
            return Ok(left);
        }
        Ok(Self {
            core: partition_binary(left.core, right.core, true, |domain, left, right| {
                f(left, domain, right)
            })?,
        })
    }

    /// Multiply by a rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        let kind = scaled_kind(self.kind(), &value);
        let mut result =
            Self::empty_with_domain(kind, self.space().clone(), self.domain_space().clone());
        for (domain, fold) in self.pieces() {
            self.ctx().check_tick()?;
            result = result.add_piece(domain, fold.scale_val(&value)?);
        }
        Ok(result)
    }

    /// Divide by a nonzero rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the divisor is zero or not rational.
    pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        assert!(
            value.is_finite() && !value.is_zero(),
            "expecting nonzero rational divisor"
        );
        self.scale_val(value.inv())
    }

    /// Evaluate at the point in the expression domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the point is incompatible with the domain or the value is a list fold.
    pub fn eval(&self, point: &Point) -> LimitResult<Val> {
        self.ctx().assert_same(point.ctx());
        self.ctx().check_tick()?;
        if parameters_match(self.domain_space(), point.space()) {
            return eval_aligned_pw_qpolynomial_fold(self, point);
        }
        check_named_alignment(self.domain_space(), point.space());
        let aligned = self.clone().checked_align_params(point.space())?;
        assert!(
            point.space().n_param() == aligned.domain_space().n_param(),
            "no value specified for some parameters"
        );
        let point = point.clone().align_params(aligned.domain_space());
        eval_aligned_pw_qpolynomial_fold(&aligned, &point)
    }

    /// Compute the maximum over the piece domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn max(self) -> LimitResult<Val> {
        self.opt(true)
    }

    /// Compute the minimum over the piece domains.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn min(self) -> LimitResult<Val> {
        self.opt(false)
    }

    fn opt(self, maximize: bool) -> LimitResult<Val> {
        self.ctx().check_tick()?;
        let mut result = None;
        for (domain, fold) in self.pieces() {
            self.ctx().check_tick()?;
            let mut optimum = None;
            for qp in fold.iter() {
                self.ctx().check_tick()?;
                let value = qp.try_opt_on_domain(domain.clone(), maximize)?;
                optimum = Some(update_optimum(optimum, value, maximize));
            }
            if let Some(optimum) = optimum {
                result = Some(update_optimum(result, optimum, maximize));
            }
        }
        Ok(result.unwrap_or_else(|| self.ctx().val(0)))
    }

    /// Test whether this fold dominates the other fold on its entire domain.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn covers(&self, other: &Self) -> LimitResult<bool> {
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        if other.is_empty() {
            return Ok(true);
        }
        if self.is_empty() || !other.domain().is_subset(self.domain())? {
            return Ok(false);
        }
        for (domain, fold) in self.pieces() {
            for (other_domain, other_fold) in other.pieces() {
                self.ctx().check_tick()?;
                let common = domain.clone().intersect(other_domain)?;
                if !common.is_empty()? && !fold.covers_on_domain(&common, &other_fold)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    #[must_use]
    pub fn to_union_pw_qpolynomial_fold(self) -> UnionPwQPolynomialFold {
        UnionPwQPolynomialFold::from_pw_qpolynomial_fold(self)
    }
}

impl UnionPwQPolynomialFold {
    union_polynomial_domain!(
        PwQPolynomialFold,
        fold_pw_qpolynomial_fold,
        |value: &Self| Self::empty(value.kind(), value.parameter_space().clone())
    );
    union_polynomial_visitors!(PwQPolynomialFold, every_pw_qpolynomial_fold);

    #[must_use]
    pub fn zero(space: Space, kind: FoldKind) -> Self {
        Self::empty(kind, space.params())
    }

    #[must_use]
    /// Construct a union from a piecewise fold.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or invalid dimensions.
    #[track_caller]
    pub fn from_pw_qpolynomial_fold(value: PwQPolynomialFold) -> Self {
        value.ctx().clone().structural(|| {
            Self::checked_from_pw_qpolynomial_fold(value)
                .expect("union polynomial fold construction failed")
        })
    }

    /// Construct a union from a piecewise fold.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub(crate) fn checked_from_pw_qpolynomial_fold(value: PwQPolynomialFold) -> LimitResult<Self> {
        Self::zero(value.space().clone(), value.kind()).fold_pw_qpolynomial_fold(value)
    }

    /// Merge a piecewise fold into the union.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the operand spaces or fold kinds are incompatible.
    pub fn fold_pw_qpolynomial_fold(
        self,
        value: impl std::borrow::Borrow<PwQPolynomialFold>,
    ) -> LimitResult<Self> {
        let value = value.borrow().clone();
        self.ctx().assert_same(value.ctx());
        self.ctx().check_tick()?;
        if value.is_empty() {
            return Ok(self);
        }
        assert!(self.kind() == value.kind(), "polynomial fold kinds differ");
        let result = self.checked_align_params(value.space())?;
        let value = value.checked_align_params(result.parameter_space())?;
        let core = result.core.insert_with(value, |entry, other| {
            *entry = entry.clone().fold(other)?;
            LimitResult::Ok(())
        })?;
        Ok(Self { core })
    }

    /// Extract the fold on the requested expression space.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    ///
    /// # Panics
    ///
    /// Panics if the space belongs to another context or is not a scalar expression space.
    #[track_caller]
    pub fn extract_pw_qpolynomial_fold(&self, space: Space) -> LimitResult<PwQPolynomialFold> {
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
            .unwrap_or_else(|| PwQPolynomialFold::empty_in_space(self.kind(), space)))
    }

    /// Combine the two folds.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the operand spaces or fold kinds are incompatible.
    pub fn fold(self, other: impl std::borrow::Borrow<Self>) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        assert!(
            self.kind() == other.kind(),
            "union polynomial fold kinds differ"
        );
        check_named_alignment(self.parameter_space(), other.parameter_space());
        let mut result = self.checked_align_params(other.parameter_space())?;
        for entry in other.core.into_entries() {
            result = result.fold_pw_qpolynomial_fold(entry)?;
        }
        Ok(result)
    }

    /// Add the matching piecewise quasi-polynomials to the folds.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn add_union_pw_qpolynomial(
        self,
        other: impl std::borrow::Borrow<UnionPwQPolynomial>,
    ) -> LimitResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.parameter_space(), other.parameter_space());
        let mut result = self.checked_align_params(other.parameter_space())?;
        let other = other.checked_align_params(result.parameter_space())?;
        for entry in other.entries() {
            result.ctx().check_tick()?;
            let fold = PwQPolynomialFold::from_pw_qpolynomial(result.kind(), entry);
            result.core = result.core.insert_with(fold, |entry, other| {
                *entry = entry.clone().add(other)?;
                LimitResult::Ok(())
            })?;
        }
        Ok(result)
    }

    /// Multiply by a rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        let kind = scaled_kind(self.kind(), &value);
        let mut result = Self::empty(kind, self.parameter_space().clone());
        for entry in self.entries() {
            self.ctx().check_tick()?;
            result = result.fold_pw_qpolynomial_fold(entry.scale_val(&value)?)?;
        }
        Ok(result)
    }

    /// Divide by a nonzero rational value.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the divisor is zero or not rational.
    pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        assert!(
            value.is_finite() && !value.is_zero(),
            "expecting nonzero rational divisor"
        );
        self.scale_val(value.inv())
    }
}

impl Map {
    /// Restrict the fold to the relation and bound it over the range.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    ///
    /// # Panics
    /// Panics if the operand spaces or fold kinds are incompatible.
    pub fn apply_pw_qpolynomial_fold(
        self,
        fold: impl std::borrow::Borrow<PwQPolynomialFold>,
    ) -> LimitResult<(PwQPolynomialFold, bool)> {
        let fold = fold.borrow().clone();
        self.ctx().assert_same(fold.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.space(), fold.space());
        let map = self.align_params(fold.space().clone());
        let fold = fold.checked_align_params(map.space())?;
        let space = map.map_space();
        assert!(
            space.clone().range().as_space() == fold.domain_space(),
            "map range and polynomial fold domain differ"
        );
        let inputs = space.as_space().dim(SpaceDim::In).unwrap_or(0);
        let wrapped = map.wrap();
        fold.checked_insert_dims(SetDim::Set, 0, inputs)?
            .reset_domain_space(wrapped.space().clone())?
            .intersect_domain(wrapped)?
            .bound()
    }
}

impl Set {
    /// Restrict the fold to the relation and bound it over the range.
    ///
    /// # Errors
    ///
    /// Reports cancellation or quota exhaustion.
    #[track_caller]
    pub fn apply_pw_qpolynomial_fold(
        self,
        fold: impl std::borrow::Borrow<PwQPolynomialFold>,
    ) -> LimitResult<(PwQPolynomialFold, bool)> {
        let fold = fold.borrow().clone();
        self.ctx().assert_same(fold.ctx());
        self.ctx().check_tick()?;
        fold.intersect_domain(self)?.bound()
    }
}

impl UnionMap {
    /// Restrict the matching folds and bound each of them.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn apply_union_pw_qpolynomial_fold(
        self,
        fold: impl std::borrow::Borrow<UnionPwQPolynomialFold>,
    ) -> LimitResult<(UnionPwQPolynomialFold, bool)> {
        let fold = fold.borrow().clone();
        self.ctx().assert_same(fold.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        check_named_alignment(self.parameter_space(), fold.parameter_space());
        let fold = fold.checked_align_params(self.parameter_space())?;
        let map = self.align_params(fold.parameter_space());
        let mut result = UnionPwQPolynomialFold::empty(fold.kind(), fold.parameter_space().clone());
        let mut tight = true;
        for part in map.entries() {
            ctx.check_tick()?;
            let range = part.map_space().range();
            for entry in fold.entries() {
                ctx.check_tick()?;
                if entry.domain_space() == range.as_space() {
                    let (bound, exact) = part.clone().apply_pw_qpolynomial_fold(entry)?;
                    tight &= exact;
                    result = result.fold_pw_qpolynomial_fold(bound)?;
                }
            }
        }
        Ok((result, tight))
    }
}

impl UnionSet {
    /// Restrict the matching folds and bound each of them.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn apply_union_pw_qpolynomial_fold(
        self,
        fold: impl std::borrow::Borrow<UnionPwQPolynomialFold>,
    ) -> LimitResult<(UnionPwQPolynomialFold, bool)> {
        let fold = fold.borrow().clone();
        self.ctx().assert_same(fold.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        check_named_alignment(self.parameter_space(), fold.parameter_space());
        let fold = fold.checked_align_params(self.parameter_space())?;
        let set = self.align_params(fold.parameter_space());
        let mut result = UnionPwQPolynomialFold::empty(fold.kind(), fold.parameter_space().clone());
        let mut tight = true;
        for entry in fold.entries() {
            ctx.check_tick()?;
            let part = set.extract_set(set_space(entry.domain_space().clone()));
            if !part.plain_is_empty() {
                let (bound, exact) = part.apply_pw_qpolynomial_fold(entry)?;
                tight &= exact;
                result = result.fold_pw_qpolynomial_fold(bound)?;
            }
        }
        Ok((result, tight))
    }
}

fn eval_aligned_pw_qpolynomial_fold(pw: &PwQPolynomialFold, point: &Point) -> LimitResult<Val> {
    assert!(
        pw.domain_space() == point.space(),
        "point and piecewise polynomial fold spaces differ"
    );
    if point.is_void() {
        return Ok(pw.ctx().val_nan());
    }
    for (domain, fold) in pw.pieces() {
        pw.ctx().check_tick()?;
        if domain.contains_point(point)? {
            return fold.eval(point);
        }
    }
    Ok(pw.ctx().val(0))
}
