use super::operation;
use super::{dim_offset, dim_size, invalid, normalize_range, set_space, space_dim};
use crate::aff::{parameters_match, scalar_expression_space};
use crate::int::Int;
use crate::math::{Tick, seq};
use crate::relation::check_named_alignment;
use crate::storage::{DenseRows, IntVec};
use crate::template::pw::PwDimValue;
use crate::val::ValOwned;
use crate::{
    Aff, BasicMap, BasicSet, Constraint, Context, IntoName, IntoVal, IslResult, LocalSpace,
    LocalSpaceDim, Point, Set, SetDim, SetSpace, Space, SpaceDim, Val,
};
use core::{cmp::Ordering, ops::RangeBounds};
use std::rc::Rc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RationalCoeff {
    numerator: Int,
    denominator: Int,
}

impl RationalCoeff {
    fn from_val(value: Val) -> Self {
        let ValOwned::Finite(numerator, denominator) = value.into_owned() else {
            panic!("polynomial coefficients must be finite rationals");
        };
        Self {
            numerator,
            denominator,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PolynomialCoeff {
    Finite(RationalCoeff),
    PosInfinity,
    NegInfinity,
    NaN,
}

impl PolynomialCoeff {
    fn from_val(value: Val) -> Self {
        match value.into_owned() {
            ValOwned::Finite(numerator, denominator) => Self::Finite(RationalCoeff {
                numerator,
                denominator,
            }),
            ValOwned::PosInfinity => Self::PosInfinity,
            ValOwned::NegInfinity => Self::NegInfinity,
            ValOwned::NaN => Self::NaN,
        }
    }

    fn to_val(&self, ctx: &Context) -> Val {
        match self {
            Self::Finite(value) => {
                Val::from_integers(ctx, value.numerator.clone(), value.denominator.clone())
            }
            Self::PosInfinity => ctx.val_infty(),
            Self::NegInfinity => ctx.val_neg_infty(),
            Self::NaN => ctx.val_nan(),
        }
    }

    fn is_zero(&self) -> bool {
        matches!(self, Self::Finite(value) if value.numerator.is_zero())
    }

    fn is_finite(&self) -> bool {
        matches!(self, Self::Finite(_))
    }

    // The C representation compares the numerator and denominator, in that
    // order, using -1/0, 1/0 and 0/0 for non-finite constants.
    fn plain_cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Finite(left), Self::Finite(right)) => left
                .numerator
                .cmp(&right.numerator)
                .then_with(|| left.denominator.cmp(&right.denominator)),
            (Self::Finite(left), right) => left
                .numerator
                .cmp(&Int::from_i64(right.special_numerator().into()))
                .then(Ordering::Greater),
            (_, Self::Finite(_)) => other.plain_cmp(self).reverse(),
            (left, right) => left.special_numerator().cmp(&right.special_numerator()),
        }
    }

    fn special_numerator(&self) -> i32 {
        match self {
            Self::PosInfinity => 1,
            Self::NegInfinity => -1,
            Self::NaN => 0,
            Self::Finite(_) => unreachable!("finite constant"),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PolynomialNode {
    Constant(PolynomialCoeff),
    Polynomial {
        variable: usize,
        coefficients: Vec<Rc<PolynomialNode>>,
    },
}

impl PolynomialNode {
    fn polynomial(variable: usize, coefficients: Vec<Rc<Self>>) -> Rc<Self> {
        // Non-finite values are always entire polynomial expressions.
        assert!(
            coefficients.iter().all(|node| node_is_finite(node)),
            "recursive polynomial coefficients must be finite"
        );
        Rc::new(Self::Polynomial {
            variable,
            coefficients,
        })
    }

    fn normalized(variable: usize, mut coefficients: Vec<Rc<Self>>) -> Rc<Self> {
        while coefficients
            .last()
            .is_some_and(|coefficient| node_is_zero(coefficient))
        {
            coefficients.pop();
        }
        match coefficients.len() {
            0 => zero_polynomial_node(),
            1 => coefficients.pop().expect("constant term"),
            _ => Self::polynomial(variable, coefficients),
        }
    }

    fn drop_variables(
        node: &Rc<Self>,
        position: usize,
        count: usize,
        tick: &mut crate::math::Tick<'_>,
    ) -> IslResult<Rc<Self>> {
        tick()?;
        let Self::Polynomial {
            variable,
            coefficients,
        } = node.as_ref()
        else {
            return Ok(node.clone());
        };
        if count == 0 || *variable < position {
            return Ok(node.clone());
        }
        if *variable < position + count {
            return Self::drop_variables(&coefficients[0], position, count, tick);
        }
        let coefficients = coefficients
            .iter()
            .map(|coefficient| Self::drop_variables(coefficient, position, count, tick))
            .collect::<IslResult<_>>()?;
        Ok(Self::normalized(variable - count, coefficients))
    }

    fn plain_cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Constant(left), Self::Constant(right)) => left.plain_cmp(right),
            (Self::Constant(_), Self::Polynomial { .. }) => Ordering::Less,
            (Self::Polynomial { .. }, Self::Constant(_)) => Ordering::Greater,
            (
                Self::Polynomial {
                    variable: left_variable,
                    coefficients: left,
                },
                Self::Polynomial {
                    variable: right_variable,
                    coefficients: right,
                },
            ) => left_variable
                .cmp(right_variable)
                .then_with(|| left.len().cmp(&right.len()))
                .then_with(|| {
                    left.iter()
                        .zip(right)
                        .map(|(left, right)| compare_nodes(left, right))
                        .find(|order| !order.is_eq())
                        .unwrap_or(Ordering::Equal)
                }),
        }
    }
}

fn compare_nodes(left: &Rc<PolynomialNode>, right: &Rc<PolynomialNode>) -> Ordering {
    if Rc::ptr_eq(left, right) {
        Ordering::Equal
    } else {
        left.plain_cmp(right)
    }
}

/// The recursive node kind of a quasi-polynomial.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum QPolynomialNodeKind {
    Constant,
    Polynomial,
}

#[derive(Clone, Debug)]
pub(super) struct QPolynomialInner {
    local_space: LocalSpace,
    pub(super) node: Rc<PolynomialNode>,
}

/// An exact recursive quasi-polynomial over a set-shaped local space.
pub struct QPolynomial {
    pub(super) core: Rc<QPolynomialInner>,
}

impl Clone for QPolynomial {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
        }
    }
}

impl QPolynomial {
    #[must_use]
    #[track_caller]
    pub fn constant(local_space: LocalSpace, value: Val) -> Self {
        local_space.ctx().assert_same(value.ctx());
        validate_domain(&local_space);
        Self {
            core: crate::cow::new(QPolynomialInner {
                local_space,
                node: Rc::new(PolynomialNode::Constant(PolynomialCoeff::from_val(value))),
            }),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the local space is not a compatible set domain or `position` is outside its variables.
    pub fn variable(local_space: LocalSpace, position: usize) -> Self {
        validate_domain(&local_space);
        let variables = local_space.space().total_dim() + local_space.n_div();
        assert!(position < variables, "polynomial variable out of bounds");
        Self::from_node(local_space, PolynomialNode::variable(position))
    }

    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn from_coefficients(
        local_space: LocalSpace,
        variable: usize,
        coefficients: Vec<Self>,
    ) -> Self {
        for coefficient in &coefficients {
            local_space.ctx().assert_same(coefficient.ctx());
        }
        validate_domain(&local_space);
        let variables = local_space.space().total_dim() + local_space.n_div();
        assert!(variable < variables, "polynomial variable out of bounds");
        assert!(
            coefficients.len() >= 2,
            "recursive polynomial requires at least two coefficients"
        );
        for coefficient in &coefficients {
            assert!(
                local_space.plain_is_equal(coefficient.local_space()),
                "polynomial coefficient has a different local space"
            );
        }
        assert!(
            coefficients.iter().all(|coefficient| {
                max_variable(&coefficient.core.node).is_none_or(|inner| inner < variable)
            }),
            "recursive polynomial variables must be strictly ordered"
        );
        assert!(
            coefficients
                .last()
                .is_some_and(|coefficient| !node_is_zero(&coefficient.core.node)),
            "recursive polynomial cannot have a zero leading coefficient"
        );
        Self {
            core: crate::cow::new(QPolynomialInner {
                local_space,
                node: PolynomialNode::polynomial(
                    variable,
                    coefficients
                        .into_iter()
                        .map(|coefficient| Rc::clone(&coefficient.core.node))
                        .collect(),
                ),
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
    pub fn node_kind(&self) -> QPolynomialNodeKind {
        match self.core.node.as_ref() {
            PolynomialNode::Constant(_) => QPolynomialNodeKind::Constant,
            PolynomialNode::Polynomial { .. } => QPolynomialNodeKind::Polynomial,
        }
    }

    #[must_use]
    pub fn constant_value(&self) -> Option<Val> {
        let PolynomialNode::Constant(value) = self.core.node.as_ref() else {
            return None;
        };
        Some(value.to_val(self.ctx()))
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        node_is_zero(&self.core.node)
    }

    #[must_use]
    pub fn is_nan(&self) -> bool {
        matches!(
            self.core.node.as_ref(),
            PolynomialNode::Constant(PolynomialCoeff::NaN)
        )
    }

    #[must_use]
    pub fn is_infinite(&self) -> bool {
        matches!(
            self.core.node.as_ref(),
            PolynomialNode::Constant(PolynomialCoeff::PosInfinity)
        )
    }

    #[must_use]
    pub fn is_negative_infinite(&self) -> bool {
        matches!(
            self.core.node.as_ref(),
            PolynomialNode::Constant(PolynomialCoeff::NegInfinity)
        )
    }

    #[must_use]
    pub fn variable_position(&self) -> Option<usize> {
        match self.core.node.as_ref() {
            PolynomialNode::Constant(_) => None,
            PolynomialNode::Polynomial { variable, .. } => Some(*variable),
        }
    }

    #[must_use]
    pub fn coefficient_count(&self) -> usize {
        match self.core.node.as_ref() {
            PolynomialNode::Constant(_) => 0,
            PolynomialNode::Polynomial { coefficients, .. } => coefficients.len(),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this value is constant or `position` is outside its coefficient list.
    pub fn coefficient(&self, position: usize) -> Self {
        let PolynomialNode::Polynomial { coefficients, .. } = self.core.node.as_ref() else {
            panic!("constant quasi-polynomial has no polynomial coefficients");
        };
        let node = coefficients
            .get(position)
            .expect("polynomial coefficient position out of bounds")
            .clone();
        Self {
            core: crate::cow::new(QPolynomialInner {
                local_space: self.local_space().clone(),
                node,
            }),
        }
    }

    pub(super) fn drop_params_mut(&mut self, position: usize, count: usize) {
        self.drop_dimensions(SpaceDim::Param, position, count, &mut || Ok(()))
            .expect("dropping parameters");
    }

    pub(super) fn align_params_to_mut(&mut self, model: &Space) {
        self.ctx().assert_same(model.ctx());
        self.align_params_with_tick(model, &mut || Ok(()))
            .expect("aligning parameters");
    }

    fn align_params_with_tick(&mut self, model: &Space, tick: &mut Tick<'_>) -> IslResult<()> {
        self.ctx().assert_same(model.ctx());
        tick()?;
        if parameters_match(self.local_space().space(), model) {
            return Ok(());
        }
        let source_parameters = self.local_space().space().n_param();
        let core = crate::cow::make_mut(&mut self.core);
        let reordering = core.local_space.align_params_to_mut(model);
        core.node = realign_polynomial_node(&core.node, source_parameters, &reordering, tick)?;
        Ok(())
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        if self.is_nan() || other.is_nan() {
            return false;
        }
        Rc::ptr_eq(&self.core, &other.core)
            || (self.local_space().plain_is_equal(other.local_space())
                && compare_nodes(&self.core.node, &other.core.node).is_eq())
    }

    // isl_qpolynomial_plain_cmp orders by domain, division rows, then the
    // recursive polynomial expression.
    pub(super) fn plain_cmp(&self, other: &Self) -> Ordering {
        self.ctx().assert_same(other.ctx());
        self.local_space()
            .space()
            .cmp(other.local_space().space())
            .then_with(|| compare_divisions(self.local_space(), other.local_space()))
            .then_with(|| compare_nodes(&self.core.node, &other.core.node))
    }
}

fn compare_divisions(left: &LocalSpace, right: &LocalSpace) -> Ordering {
    left.n_div().cmp(&right.n_div()).then_with(|| {
        // isl_local_cmp orders known definitions by the last nonzero
        // coefficient, then the integer row; unknown definitions follow.
        for index in 0..left.n_div() {
            let left = left.divisions().row(index);
            let right = right.divisions().row(index);
            match (left[0].is_zero(), right[0].is_zero()) {
                (true, true) => continue,
                (true, false) => return Ordering::Greater,
                (false, true) => return Ordering::Less,
                (false, false) => {}
            }
            let order = seq::last_non_zero(&left[1..])
                .cmp(&seq::last_non_zero(&right[1..]))
                .then_with(|| seq::cmp(left, right));
            if !order.is_eq() {
                return order;
            }
        }
        Ordering::Equal
    })
}

#[derive(Clone)]
struct PolynomialMonomial {
    powers: Vec<(usize, u32)>,
    coefficient: RationalCoeff,
}

fn realign_polynomial_node(
    node: &Rc<PolynomialNode>,
    source_parameters: usize,
    reordering: &crate::space::Reordering,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<PolynomialNode>> {
    tick()?;
    if matches!(node.as_ref(), PolynomialNode::Constant(_)) {
        return Ok(Rc::clone(node));
    }
    let mut monomials = Vec::new();
    collect_monomials(node, &mut Vec::new(), &mut monomials, tick)?;
    for monomial in &mut monomials {
        for (variable, _) in &mut monomial.powers {
            tick()?;
            *variable = if *variable < source_parameters {
                reordering.positions[*variable]
            } else {
                reordering.destination_len + (*variable - source_parameters)
            };
        }
        monomial
            .powers
            .sort_unstable_by_key(|(variable, _)| *variable);
    }
    build_polynomial_node(monomials, tick)
}

fn collect_monomials(
    node: &PolynomialNode,
    powers: &mut Vec<(usize, u32)>,
    monomials: &mut Vec<PolynomialMonomial>,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    tick()?;
    match node {
        PolynomialNode::Constant(PolynomialCoeff::Finite(coefficient)) => {
            if !coefficient.numerator.is_zero() {
                monomials.push(PolynomialMonomial {
                    powers: powers.clone(),
                    coefficient: coefficient.clone(),
                });
            }
        }
        PolynomialNode::Constant(_) => unreachable!("non-finite recursive coefficient"),
        PolynomialNode::Polynomial {
            variable,
            coefficients,
        } => {
            for (degree, coefficient) in coefficients.iter().enumerate() {
                if degree != 0 {
                    powers.push((
                        *variable,
                        u32::try_from(degree).expect("polynomial degree exceeds u32"),
                    ));
                }
                collect_monomials(coefficient, powers, monomials, tick)?;
                if degree != 0 {
                    powers.pop();
                }
            }
        }
    }
    Ok(())
}

fn build_polynomial_node(
    monomials: Vec<PolynomialMonomial>,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<PolynomialNode>> {
    tick()?;
    if monomials.is_empty() {
        return Ok(zero_polynomial_node());
    }
    let variable = monomials
        .iter()
        .flat_map(|monomial| monomial.powers.iter().map(|(variable, _)| *variable))
        .max();
    let Some(variable) = variable else {
        assert_eq!(
            monomials.len(),
            1,
            "parameter reordering produced duplicate polynomial constants"
        );
        return Ok(Rc::new(PolynomialNode::Constant(PolynomialCoeff::Finite(
            monomials
                .into_iter()
                .next()
                .expect("nonempty monomial list")
                .coefficient,
        ))));
    };
    let max_degree = monomials
        .iter()
        .map(|monomial| {
            monomial
                .powers
                .iter()
                .find_map(|(candidate, degree)| (*candidate == variable).then_some(*degree))
                .unwrap_or(0)
        })
        .max()
        .expect("nonempty monomial list");
    let mut groups = vec![Vec::new(); usize::try_from(max_degree).expect("u32 fits usize") + 1];
    for mut monomial in monomials {
        tick()?;
        let degree = monomial
            .powers
            .iter()
            .position(|(candidate, _)| *candidate == variable)
            .map_or(0, |position| monomial.powers.remove(position).1);
        groups[usize::try_from(degree).expect("u32 fits usize")].push(monomial);
    }
    let coefficients = groups
        .into_iter()
        .map(|group| build_polynomial_node(group, tick))
        .collect::<IslResult<_>>()?;
    Ok(PolynomialNode::normalized(variable, coefficients))
}

fn zero_polynomial_node() -> Rc<PolynomialNode> {
    Rc::new(PolynomialNode::Constant(PolynomialCoeff::Finite(
        RationalCoeff {
            numerator: Int::zero(),
            denominator: Int::one(),
        },
    )))
}

fn node_is_zero(node: &PolynomialNode) -> bool {
    matches!(node, PolynomialNode::Constant(value) if value.is_zero())
}

fn node_is_finite(node: &PolynomialNode) -> bool {
    match node {
        PolynomialNode::Constant(value) => value.is_finite(),
        PolynomialNode::Polynomial { .. } => true,
    }
}

#[cfg(test)]
fn max_variable(node: &PolynomialNode) -> Option<usize> {
    match node {
        PolynomialNode::Constant(_) => None,
        PolynomialNode::Polynomial {
            variable,
            coefficients,
        } => coefficients
            .iter()
            .filter_map(|coefficient| max_variable(coefficient))
            .max()
            .map_or(Some(*variable), |inner| Some((*variable).max(inner))),
    }
}

fn validate_domain(local_space: &LocalSpace) {
    assert!(
        local_space.is_set(),
        "quasi-polynomial domain must be set-shaped"
    );
}

#[derive(Clone, Debug)]
struct TermInner {
    local_space: LocalSpace,
    coefficient: RationalCoeff,
    exponents: Vec<u32>,
}

/// One exact quasi-polynomial term with a complete exponent vector.
pub struct Term {
    core: Rc<TermInner>,
}

impl Clone for Term {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
        }
    }
}

impl Term {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain is incompatible, the coefficient is not finite, or the exponent-vector width is invalid.
    pub fn new(local_space: LocalSpace, coefficient: Val, exponents: Vec<u32>) -> Self {
        local_space.ctx().assert_same(coefficient.ctx());
        validate_domain(&local_space);
        let variables = local_space.space().total_dim() + local_space.n_div();
        assert_eq!(
            exponents.len(),
            variables,
            "term exponent-vector width mismatch"
        );
        Self {
            core: crate::cow::new(TermInner {
                local_space,
                coefficient: RationalCoeff::from_val(coefficient),
                exponents,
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
    pub fn coefficient(&self) -> Val {
        Val::from_integers(
            self.ctx(),
            self.core.coefficient.numerator.clone(),
            self.core.coefficient.denominator.clone(),
        )
    }

    #[must_use]
    pub fn exponents(&self) -> &[u32] {
        &self.core.exponents
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core)
            || (self.local_space().plain_is_equal(other.local_space())
                && self.core.coefficient == other.core.coefficient
                && self.core.exponents == other.core.exponents)
    }
}

impl PolynomialNode {
    fn from_val(value: Val) -> Rc<Self> {
        Rc::new(Self::Constant(PolynomialCoeff::from_val(value)))
    }

    fn one() -> Rc<Self> {
        Rc::new(Self::Constant(PolynomialCoeff::Finite(RationalCoeff {
            numerator: Int::one(),
            denominator: Int::one(),
        })))
    }

    fn variable(variable: usize) -> Rc<Self> {
        Self::polynomial(variable, vec![zero_polynomial_node(), Self::one()])
    }

    fn sum(left: &Rc<Self>, right: &Rc<Self>, ctx: &Context) -> IslResult<Rc<Self>> {
        ctx.check_tick()?;
        match (left.as_ref(), right.as_ref()) {
            (Self::Constant(left), Self::Constant(right)) => {
                Ok(Self::from_val(left.to_val(ctx) + right.to_val(ctx)))
            }
            (Self::Constant(value), _) if !value.is_finite() => Ok(left.clone()),
            (_, Self::Constant(value)) if !value.is_finite() => Ok(right.clone()),
            _ if node_is_zero(left) => Ok(right.clone()),
            _ if node_is_zero(right) => Ok(left.clone()),
            (
                Self::Polynomial {
                    variable,
                    coefficients: left,
                },
                Self::Polynomial {
                    variable: other_var,
                    coefficients: right,
                },
            ) if variable == other_var => {
                let mut coefficients = Vec::with_capacity(left.len().max(right.len()));
                for (left, right) in left.iter().zip(right) {
                    coefficients.push(Self::sum(left, right, ctx)?);
                }
                let common = coefficients.len();
                coefficients.extend(left[common..].iter().chain(&right[common..]).cloned());
                Ok(Self::normalized(*variable, coefficients))
            }
            (
                Self::Polynomial {
                    variable,
                    coefficients,
                },
                _,
            ) if right.top_variable().is_none_or(|other| other < *variable) => {
                let mut coefficients = coefficients.clone();
                coefficients[0] = Self::sum(&coefficients[0], right, ctx)?;
                Ok(Self::normalized(*variable, coefficients))
            }
            _ => Self::sum(right, left, ctx),
        }
    }

    fn product(left: &Rc<Self>, right: &Rc<Self>, ctx: &Context) -> IslResult<Rc<Self>> {
        ctx.check_tick()?;
        if matches!(left.as_ref(), Self::Constant(PolynomialCoeff::NaN))
            || matches!(right.as_ref(), Self::Constant(PolynomialCoeff::NaN))
        {
            return Ok(Self::from_val(ctx.val_nan()));
        }
        if node_is_zero(left) || node_is_zero(right) {
            return Ok(zero_polynomial_node());
        }
        match (left.as_ref(), right.as_ref()) {
            (Self::Constant(left), Self::Constant(right)) => {
                Ok(Self::from_val(left.to_val(ctx) * right.to_val(ctx)))
            }
            (Self::Constant(value), _) | (_, Self::Constant(value)) if !value.is_finite() => {
                Ok(Self::from_val(ctx.val_nan()))
            }
            (
                Self::Polynomial {
                    variable,
                    coefficients: left,
                },
                Self::Polynomial {
                    variable: other_var,
                    coefficients: right,
                },
            ) if variable == other_var => {
                let mut coefficients = vec![zero_polynomial_node(); left.len() + right.len() - 1];
                for (i, left) in left.iter().enumerate() {
                    for (j, right) in right.iter().enumerate() {
                        let product = Self::product(left, right, ctx)?;
                        coefficients[i + j] = Self::sum(&coefficients[i + j], &product, ctx)?;
                    }
                }
                Ok(Self::normalized(*variable, coefficients))
            }
            (
                Self::Polynomial {
                    variable,
                    coefficients,
                },
                _,
            ) if right.top_variable().is_none_or(|other| other < *variable) => {
                let coefficients = coefficients
                    .iter()
                    .map(|coefficient| Self::product(coefficient, right, ctx))
                    .collect::<IslResult<_>>()?;
                Ok(Self::normalized(*variable, coefficients))
            }
            _ => Self::product(right, left, ctx),
        }
    }

    fn top_variable(&self) -> Option<usize> {
        match self {
            Self::Constant(_) => None,
            Self::Polynomial { variable, .. } => Some(*variable),
        }
    }

    fn pow(mut base: Rc<Self>, mut exponent: u32, ctx: &Context) -> IslResult<Rc<Self>> {
        ctx.check_tick()?;
        let mut result = None;
        while exponent != 0 {
            ctx.check_tick()?;
            if exponent & 1 != 0 {
                result = Some(match result {
                    None => base.clone(),
                    Some(result) => Self::product(&result, &base, ctx)?,
                });
            }
            exponent >>= 1;
            if exponent != 0 {
                base = Self::product(&base, &base, ctx)?;
            }
        }
        Ok(result.unwrap_or_else(Self::one))
    }

    fn affine(row: &[Int], denominator: &Int, ctx: &Context) -> IslResult<Rc<Self>> {
        let constant =
            |n: &Int| Self::from_val(Val::from_integers(ctx, n.clone(), denominator.clone()));
        let mut node = constant(&row[0]);
        for (variable, coefficient) in row[1..].iter().enumerate() {
            ctx.check_tick()?;
            if !coefficient.is_zero() {
                node = Self::polynomial(variable, vec![node, constant(coefficient)]);
            }
        }
        Ok(node)
    }

    fn transform(
        node: &Rc<Self>,
        ctx: &Context,
        replacement: &impl Fn(usize) -> Rc<Self>,
    ) -> IslResult<Rc<Self>> {
        ctx.check_tick()?;
        let Self::Polynomial {
            variable,
            coefficients,
        } = node.as_ref()
        else {
            return Ok(node.clone());
        };
        let factor = replacement(*variable);
        let mut result = zero_polynomial_node();
        for coefficient in coefficients.iter().rev() {
            let coefficient = Self::transform(coefficient, ctx, replacement)?;
            result = Self::sum(&Self::product(&result, &factor, ctx)?, &coefficient, ctx)?;
        }
        Ok(result)
    }

    fn substitute(
        node: &Rc<Self>,
        first: usize,
        subs: &[Rc<Self>],
        ctx: &Context,
    ) -> IslResult<Rc<Self>> {
        ctx.check_tick()?;
        if subs.is_empty() || node.top_variable().is_none_or(|variable| variable < first) {
            return Ok(node.clone());
        }
        Self::transform(node, ctx, &|variable| {
            variable
                .checked_sub(first)
                .and_then(|i| subs.get(i))
                .cloned()
                .unwrap_or_else(|| Self::variable(variable))
        })
    }

    fn expand(node: &Rc<Self>, first: usize, map: &[usize], ctx: &Context) -> IslResult<Rc<Self>> {
        ctx.check_tick()?;
        let Self::Polynomial {
            variable,
            coefficients,
        } = node.as_ref()
        else {
            return Ok(node.clone());
        };
        if *variable < first || map[*variable - first] == *variable - first {
            return Ok(node.clone());
        }
        let coefficients = coefficients
            .iter()
            .map(|coefficient| Self::expand(coefficient, first, map, ctx))
            .collect::<IslResult<_>>()?;
        Ok(Self::normalized(
            first + map[*variable - first],
            coefficients,
        ))
    }

    fn shift(
        node: &Rc<Self>,
        first: usize,
        count: usize,
        tick: &mut Tick<'_>,
    ) -> IslResult<Rc<Self>> {
        tick()?;
        match node.as_ref() {
            Self::Polynomial {
                variable,
                coefficients,
            } if *variable >= first && count != 0 => {
                let coefficients = coefficients
                    .iter()
                    .map(|coefficient| Self::shift(coefficient, first, count, tick))
                    .collect::<IslResult<_>>()?;
                Ok(Self::normalized(variable + count, coefficients))
            }
            _ => Ok(node.clone()),
        }
    }

    fn coeff(
        node: &Rc<Self>,
        position: usize,
        degree: usize,
        ctx: &Context,
    ) -> IslResult<Rc<Self>> {
        ctx.check_tick()?;
        match node.as_ref() {
            Self::Polynomial {
                variable,
                coefficients,
            } if *variable == position => Ok(coefficients
                .get(degree)
                .cloned()
                .unwrap_or_else(zero_polynomial_node)),
            Self::Polynomial {
                variable,
                coefficients,
            } if *variable > position => {
                let coefficients = coefficients
                    .iter()
                    .map(|coefficient| Self::coeff(coefficient, position, degree, ctx))
                    .collect::<IslResult<_>>()?;
                Ok(Self::normalized(*variable, coefficients))
            }
            _ if degree == 0 => Ok(node.clone()),
            _ => Ok(zero_polynomial_node()),
        }
    }

    fn degree(&self, first: usize, last: usize, tick: &mut Tick<'_>) -> IslResult<i32> {
        tick()?;
        match self {
            Self::Constant(value) => Ok(if value.is_zero() { -1 } else { 0 }),
            Self::Polynomial { variable, .. } if *variable < first => Ok(0),
            Self::Polynomial {
                variable,
                coefficients,
            } => {
                let mut maximum = -1;
                for (power, coefficient) in coefficients.iter().enumerate() {
                    let degree = coefficient.degree(first, last, tick)?;
                    if degree >= 0 {
                        let power = if *variable < last {
                            i32::try_from(power)
                                .map_err(|_| invalid("polynomial degree overflow"))?
                        } else {
                            0
                        };
                        maximum = maximum.max(
                            degree
                                .checked_add(power)
                                .ok_or_else(|| invalid("polynomial degree overflow"))?,
                        );
                    }
                }
                Ok(maximum)
            }
        }
    }

    fn mark_active(&self, active: &mut [bool], ctx: &Context) -> IslResult<()> {
        ctx.check_tick()?;
        if let Self::Polynomial {
            variable,
            coefficients,
        } = self
        {
            active[*variable] = true;
            for coefficient in coefficients {
                coefficient.mark_active(active, ctx)?;
            }
        }
        Ok(())
    }
}

impl QPolynomial {
    fn from_node(local_space: LocalSpace, node: Rc<PolynomialNode>) -> Self {
        Self {
            core: crate::cow::new(QPolynomialInner { local_space, node }),
        }
    }

    pub(super) fn from_affine(
        local_space: LocalSpace,
        row: &[Int],
        denominator: &Int,
    ) -> IslResult<Self> {
        let node = PolynomialNode::affine(row, denominator, local_space.ctx())?;
        Ok(Self::from_node(local_space, node))
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space {
        self.local_space().space()
    }

    #[must_use]
    pub fn space(&self) -> Space {
        scalar_expression_space(self.domain_space().clone())
    }

    #[must_use]
    pub fn dim(&self, dim: SetDim) -> usize {
        dim_size(self.domain_space(), dim)
    }

    #[must_use]
    pub fn n_div(&self) -> usize {
        self.local_space().n_div()
    }

    #[must_use]
    pub fn zero_on_domain(domain: SetSpace) -> Self {
        Self::val_on_domain(domain, 0)
    }

    #[must_use]
    pub fn one_on_domain(domain: SetSpace) -> Self {
        Self::val_on_domain(domain, 1)
    }

    #[must_use]
    pub fn infty_on_domain(domain: SetSpace) -> Self {
        let value = domain.ctx().val_infty();
        Self::val_on_domain(domain, value)
    }

    #[must_use]
    pub fn neginfty_on_domain(domain: SetSpace) -> Self {
        let value = domain.ctx().val_neg_infty();
        Self::val_on_domain(domain, value)
    }

    #[must_use]
    pub fn nan_on_domain(domain: SetSpace) -> Self {
        let value = domain.ctx().val_nan();
        Self::val_on_domain(domain, value)
    }

    #[must_use]
    pub fn val_on_domain(domain: SetSpace, val: impl IntoVal) -> Self {
        let val = val.into_val(domain.ctx());
        Self::constant(LocalSpace::from(domain.into_space()), val)
    }

    #[must_use]
    /// Construct the variable for the selected domain dimension.
    ///
    /// # Panics
    ///
    /// Panics if the selected position is outside its dimension category.
    pub fn var_on_domain(domain: SetSpace, dim: SetDim, pos: usize) -> Self {
        Self::try_var_on_domain(domain, dim, pos).expect("polynomial variable construction failed")
    }

    /// Construct the variable for the selected domain dimension.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid position or an interrupted computation.
    pub fn try_var_on_domain(domain: SetSpace, dim: SetDim, pos: usize) -> IslResult<Self> {
        domain.ctx().check_tick()?;
        let space = domain.into_space();
        if pos >= dim_size(&space, dim) {
            return Err(invalid("polynomial variable out of bounds"));
        }
        let position = dim_offset(&space, dim) + pos;
        Ok(Self::variable(LocalSpace::from(space), position))
    }

    #[must_use]
    pub fn is_cst(&self) -> bool {
        self.variable_position().is_none()
    }

    #[must_use]
    pub fn is_one(&self) -> bool {
        self.constant_value().is_some_and(|value| value.is_one())
    }

    #[must_use]
    pub fn is_infty(&self) -> bool {
        self.is_infinite()
    }

    #[must_use]
    pub fn is_neginfty(&self) -> bool {
        self.is_negative_infinite()
    }

    #[must_use]
    pub fn sgn(&self) -> i32 {
        self.constant_value().map_or(0, |value| val_sign(&value))
    }

    #[must_use]
    pub fn constant_val(&self) -> Val {
        let mut node = self.core.node.as_ref();
        loop {
            match node {
                PolynomialNode::Constant(value) => return value.to_val(self.ctx()),
                PolynomialNode::Polynomial { coefficients, .. } => node = &coefficients[0],
            }
        }
    }

    pub(super) fn reset_domain_space(mut self, space: Space) -> Self {
        self.ctx().assert_same(space.ctx());
        assert_eq!(space.total_dim(), self.domain_space().total_dim());
        crate::cow::make_mut(&mut self.core)
            .local_space
            .reset_equal_dim_space(space);
        self
    }

    #[must_use]
    /// Set the name of the selected dimension.
    ///
    /// # Panics
    ///
    /// Panics for an invalid position or an interrupted computation.
    pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self {
        self.try_set_dim_name(dim, pos, name)
            .expect("polynomial dimension naming failed")
    }

    /// Set the name of the selected dimension.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid position or an interrupted computation.
    pub fn try_set_dim_name<'a>(
        self,
        dim: SetDim,
        pos: usize,
        name: impl IntoName<'a>,
    ) -> IslResult<Self> {
        self.ctx().check_tick()?;
        if pos >= self.dim(dim) {
            return Err(invalid("polynomial dimension position out of bounds"));
        }
        let space = self
            .domain_space()
            .clone()
            .set_dim_name(space_dim(dim), pos, name);
        Ok(self.reset_domain_space(space))
    }

    #[must_use]
    /// Align the parameters to the model by identifier.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn align_params(self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        self.try_align_params(model)
            .expect("polynomial parameter alignment failed")
    }

    /// Align the parameters to the model by identifier.
    ///
    /// # Errors
    ///
    /// Returns an error if parameter alignment requires unnamed parameters to be matched or the context interrupts the computation.
    pub fn try_align_params(mut self, model: &Space) -> IslResult<Self> {
        self.ctx().assert_same(model.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        check_named_alignment(self.domain_space(), model);
        self.align_params_with_tick(model, &mut || ctx.check_tick())?;
        Ok(self)
    }

    pub(super) fn active_variables(&self) -> IslResult<Vec<bool>> {
        let total = self.domain_space().total_dim();
        let mut active = vec![false; total + self.n_div()];
        self.core.node.mark_active(&mut active, self.ctx())?;
        for i in (0..self.n_div()).rev() {
            self.ctx().check_tick()?;
            if active[total + i] {
                let row = self.local_space().divisions().row(i);
                for (active, coefficient) in active[..total + i].iter_mut().zip(&row[2..]) {
                    self.ctx().check_tick()?;
                    *active |= !coefficient.is_zero();
                }
            }
        }
        Ok(active)
    }

    #[must_use]
    /// Test whether the expression depends on any of the selected dimensions.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
        self.try_involves_dims(dim, range)
            .expect("polynomial dimension test failed")
    }

    /// Test whether the expression depends on any of the selected dimensions.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_involves_dims(
        &self,
        dim: SetDim,
        range: impl RangeBounds<usize>,
    ) -> IslResult<bool> {
        self.ctx().check_tick()?;
        let (first, count) = normalize_range(self.dim(dim), range)?;
        let first = first + dim_offset(self.domain_space(), dim);
        Ok(self.active_variables()?[first..first + count].contains(&true))
    }

    operation!(add, try_add, Self, other: impl std::borrow::Borrow<Self>);
    operation!(sub, try_sub, Self, other: impl std::borrow::Borrow<Self>);
    operation!(mul, try_mul, Self, other: impl std::borrow::Borrow<Self>);

    /// Add the two quasi-polynomials.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_add(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.combine(other, PolynomialNode::sum)
    }

    /// Subtract the second quasi-polynomial from the first.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_sub(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.try_add(other.try_neg()?)
    }

    /// Multiply the two quasi-polynomials.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have incompatible spaces or fold kinds or the context interrupts the computation.
    pub fn try_mul(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        self.combine(other, PolynomialNode::product)
    }

    fn combine(
        self,
        other: Self,
        operation: impl FnOnce(
            &Rc<PolynomialNode>,
            &Rc<PolynomialNode>,
            &Context,
        ) -> IslResult<Rc<PolynomialNode>>,
    ) -> IslResult<Self> {
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        if self.domain_space() != other.domain_space() {
            return Err(invalid("polynomial domain spaces differ"));
        }
        let left = Rc::unwrap_or_clone(self.core);
        let right = Rc::unwrap_or_clone(other.core);
        let ctx = left.local_space.ctx().clone();
        let first = left.local_space.space().total_dim();
        let left_divs = left.local_space.divisions();
        let right_divs = right.local_space.divisions();
        if Self::compatible_divs(left_divs, right_divs, &ctx)? {
            let node = operation(&left.node, &right.node, &ctx)?;
            return Self::from_node(left.local_space, node).remove_redundant_divs();
        }
        if Self::compatible_divs(right_divs, left_divs, &ctx)? {
            let node = operation(&left.node, &right.node, &ctx)?;
            return Self::from_node(right.local_space, node).remove_redundant_divs();
        }
        let (divisions, left_map, right_map) =
            crate::local_space::merge_divisions_with_tick(left_divs, right_divs, &mut || {
                ctx.check_tick()
            })?;
        let left_expanded = PolynomialNode::expand(&left.node, first, &left_map, &ctx)?;
        let right_expanded = PolynomialNode::expand(&right.node, first, &right_map, &ctx)?;
        let node = operation(&left_expanded, &right_expanded, &ctx)?;
        let (space, _) = left.local_space.into_parts();
        Self::from_node(LocalSpace::from_parts(space, divisions), node).remove_redundant_divs()
    }

    fn compatible_divs(left: &DenseRows, right: &DenseRows, ctx: &Context) -> IslResult<bool> {
        if left.rows() < right.rows() {
            return Ok(false);
        }
        for i in 0..right.rows() {
            ctx.check_tick()?;
            if left.row(i)[..right.columns()] != *right.row(i) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[must_use]
    /// Raise the expression to the given power.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn pow(self, power: u32) -> Self {
        self.try_pow(power).expect("polynomial power failed")
    }

    /// Raise the expression to the given power.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_pow(self, power: u32) -> IslResult<Self> {
        let node = PolynomialNode::pow(self.core.node.clone(), power, self.ctx())?;
        Self::from_node(self.local_space().clone(), node).remove_redundant_divs()
    }

    operation!(neg, try_neg, Self);

    /// Negate the expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_neg(self) -> IslResult<Self> {
        self.try_scale_val(-1)
    }

    #[must_use]
    /// Multiply by a rational value.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn scale_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.try_scale_val(value)
            .expect("polynomial scaling failed")
    }

    /// Multiply by a rational value.
    ///
    /// # Errors
    ///
    /// Returns an error if the factor is not rational or the context interrupts the computation.
    pub fn try_scale_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if !value.is_finite() {
            return Err(invalid("expecting rational factor"));
        }
        if value.is_zero() {
            return Ok(Self::zero_on_domain(set_space(self.domain_space().clone())));
        }
        let node = PolynomialNode::product(
            &self.core.node,
            &PolynomialNode::from_val(value),
            self.ctx(),
        )?;
        Ok(Self::from_node(self.local_space().clone(), node))
    }

    #[must_use]
    /// Divide by a nonzero rational value.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn scale_down_val(self, value: impl IntoVal) -> Self {
        let value = value.into_val(self.ctx());
        self.try_scale_down_val(value)
            .expect("polynomial scaling failed")
    }

    /// Divide by a nonzero rational value.
    ///
    /// # Errors
    ///
    /// Returns an error if the divisor is zero or not rational or the context interrupts the computation.
    pub fn try_scale_down_val(self, value: impl IntoVal) -> IslResult<Self> {
        let value = value.into_val(self.ctx());
        self.ctx().check_tick()?;
        if !value.is_finite() || value.is_zero() {
            return Err(invalid("expecting nonzero rational divisor"));
        }
        self.try_scale_val(value.inv())
    }

    #[must_use]
    /// Replace the selected variables with the given quasi-polynomials.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn substitute(self, dim: SetDim, first: usize, subs: &[Self]) -> Self {
        self.try_substitute(dim, first, subs)
            .expect("polynomial substitution failed")
    }

    /// Replace the selected variables with the given quasi-polynomials.
    ///
    /// # Errors
    ///
    /// Returns an error if the substitution has an incompatible space, range, or local divisions or the context interrupts the computation.
    pub fn try_substitute(self, dim: SetDim, first: usize, subs: &[Self]) -> IslResult<Self> {
        for sub in subs {
            self.ctx().assert_same(sub.ctx());
        }
        self.ctx().check_tick()?;
        if subs.is_empty() {
            return Ok(self);
        }
        if self.n_div() != 0 || first > self.dim(dim) || subs.len() > self.dim(dim) - first {
            return Err(invalid(
                "invalid polynomial substitution range or local divisions",
            ));
        }
        let mut nodes = Vec::with_capacity(subs.len());
        for sub in subs {
            self.ctx().check_tick()?;
            if sub.n_div() != 0 || self.domain_space() != sub.domain_space() {
                return Err(invalid("incompatible polynomial substitution"));
            }
            nodes.push(sub.core.node.clone());
        }
        let first = first + dim_offset(self.domain_space(), dim);
        let node = PolynomialNode::substitute(&self.core.node, first, &nodes, self.ctx())?;
        Ok(Self::from_node(self.local_space().clone(), node))
    }

    #[must_use]
    /// Return the total degree in the set dimensions.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn degree(&self) -> i32 {
        self.try_degree().expect("polynomial degree failed")
    }

    /// Return the degree in the set dimensions, with degree minus one for zero.
    ///
    /// # Errors
    ///
    /// Returns an error if the degree exceeds the result range or the context interrupts the computation.
    pub fn try_degree(&self) -> IslResult<i32> {
        self.core.node.degree(
            self.domain_space().n_param(),
            self.domain_space().total_dim(),
            &mut || self.ctx().check_tick(),
        )
    }

    #[must_use]
    /// Extract the coefficient of the selected variable to the given power.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn coeff(&self, dim: SetDim, pos: usize, degree: u32) -> Self {
        self.try_coeff(dim, pos, degree)
            .expect("polynomial coefficient failed")
    }

    /// Extract the coefficient of the selected variable to the given power.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_coeff(&self, dim: SetDim, pos: usize, degree: u32) -> IslResult<Self> {
        self.ctx().check_tick()?;
        if pos >= self.dim(dim) {
            return Err(invalid("polynomial coefficient position out of bounds"));
        }
        let variable = dim_offset(self.domain_space(), dim) + pos;
        let node = PolynomialNode::coeff(&self.core.node, variable, degree as usize, self.ctx())?;
        Ok(Self::from_node(self.local_space().clone(), node))
    }

    #[must_use]
    /// Evaluate at the point in the expression domain.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn eval(&self, point: &Point) -> Val {
        self.ctx().assert_same(point.ctx());
        self.try_eval(point).expect("polynomial evaluation failed")
    }

    /// Evaluate at the point in the expression domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the spaces are incompatible or the context interrupts the computation.
    pub fn try_eval(&self, point: &Point) -> IslResult<Val> {
        self.ctx().assert_same(point.ctx());
        self.ctx().check_tick()?;
        if self.domain_space() != point.space() {
            return Err(invalid("point and polynomial domain spaces differ"));
        }
        let Some((denominator, coordinates)) = point.rational_coordinates() else {
            return Ok(self.ctx().val_nan());
        };
        let ctx = self.ctx();
        let point = std::iter::once(denominator)
            .chain(coordinates)
            .cloned()
            .collect();
        let extension = crate::local_space::local_extend_point_vec_with_tick(
            self.local_space().divisions(),
            point,
            &mut || ctx.check_tick(),
        )?;
        let mut values = Vec::with_capacity(extension.len() - 1);
        for coordinate in &extension[1..] {
            ctx.check_tick()?;
            values.push(Val::from_integers(
                ctx,
                coordinate.clone(),
                denominator.clone(),
            ));
        }
        self.core.node.eval(&values, self.ctx())
    }
}

impl PolynomialNode {
    fn eval(&self, values: &[Val], ctx: &Context) -> IslResult<Val> {
        ctx.check_tick()?;
        match self {
            Self::Constant(value) => Ok(value.to_val(ctx)),
            Self::Polynomial {
                variable,
                coefficients,
            } => {
                let mut result = ctx.val(0);
                for coefficient in coefficients.iter().rev() {
                    result = result * values[*variable].clone() + coefficient.eval(values, ctx)?;
                }
                Ok(result)
            }
        }
    }
}

pub(super) fn val_sign(value: &Val) -> i32 {
    match value.sign() {
        Some(Ordering::Greater) => 1,
        Some(Ordering::Less) => -1,
        _ => 0,
    }
}

macro_rules! ring_operator {
    ($trait:ident, $method:ident, $try_method:ident) => {
        impl std::ops::$trait for QPolynomial {
            type Output = Self;
            fn $method(self, other: Self) -> Self {
                self.ctx().assert_same(other.ctx());
                self.$try_method(other)
                    .expect("polynomial arithmetic failed")
            }
        }
    };
}

ring_operator!(Add, add, try_add);
ring_operator!(Sub, sub, try_sub);
ring_operator!(Mul, mul, try_mul);

impl std::ops::Neg for QPolynomial {
    type Output = Self;
    fn neg(self) -> Self {
        QPolynomial::neg(self)
    }
}

fn normalize_div(row: &mut [Int]) {
    let gcd = seq::gcd_with(&row[0], &row[2..]);
    if gcd != 1 {
        row[0].div_exact_assign(&gcd);
        row[1] = row[1].div_floor(&gcd);
        seq::scale_down(&mut row[2..], &gcd);
    }
}

fn reduce_div(
    row: &mut [Int],
    later: &mut [Vec<Int>],
    column: usize,
    adjustment: &mut [Int],
    ctx: &Context,
) -> IslResult<()> {
    let denominator = row[0].clone();
    for i in 1..column {
        ctx.check_tick()?;
        let quotient = row[i].div_floor(&denominator);
        if quotient.is_zero() {
            continue;
        }
        row[i] -= &(&quotient * &denominator);
        let coefficient = adjustment[column - 1].clone();
        adjustment[i - 1].addmul(&quotient, &coefficient);
        for later in &mut *later {
            ctx.check_tick()?;
            let coefficient = later[column].clone();
            later[i].addmul(&quotient, &coefficient);
        }
    }
    Ok(())
}

fn needs_invert(row: &[Int], ctx: &Context) -> IslResult<bool> {
    for (i, coefficient) in row.iter().enumerate().skip(1).rev() {
        ctx.check_tick()?;
        if !coefficient.is_zero() {
            let comparison = (coefficient * &Int::from_i64(2)).cmp(&row[0]);
            if !comparison.is_eq() {
                return Ok(comparison.is_gt());
            }
            if i == 1 {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

impl QPolynomial {
    fn div_rows(&self) -> Vec<Vec<Int>> {
        (0..self.n_div())
            .map(|i| self.local_space().divisions().row(i).to_vec())
            .collect()
    }

    fn replace_divs(self, node: Rc<PolynomialNode>, rows: Vec<Vec<Int>>) -> Self {
        let space = self.domain_space().clone();
        let mut divisions = DenseRows::empty(2 + space.total_dim() + rows.len());
        for row in rows {
            divisions.push(row);
        }
        Self::from_node(LocalSpace::from_parts(space, divisions), node)
    }

    fn sort_divs(&self, mut node: Rc<PolynomialNode>, rows: &[Vec<Int>]) -> IslResult<Self> {
        let ctx = self.ctx();
        let first = self.domain_space().total_dim();
        let prefix = first + 2;

        // Pick the lowest definition whose dependencies have already been assigned
        // columns. Comparing the expanded rows also identifies duplicate divs.
        let mut positions = vec![None; rows.len()];
        let mut sorted: Vec<Vec<Int>> = Vec::with_capacity(rows.len());
        for _ in 0..rows.len() {
            ctx.check_tick()?;
            let mut best: Option<(usize, Vec<Int>)> = None;
            for (i, row) in rows.iter().enumerate() {
                ctx.check_tick()?;
                if positions[i].is_some() {
                    continue;
                }
                let mut expanded = row.clone();
                expanded[prefix..].fill(Int::zero());
                let mut ready = true;
                for (j, coefficient) in row[prefix..].iter().enumerate().take(i) {
                    ctx.check_tick()?;
                    if !coefficient.is_zero() {
                        let Some(position) = positions[j] else {
                            ready = false;
                            break;
                        };
                        expanded[prefix + position] += coefficient;
                    }
                }
                if ready
                    && best.as_ref().is_none_or(|(_, best)| {
                        seq::last_non_zero(&expanded)
                            .cmp(&seq::last_non_zero(best))
                            .then_with(|| seq::cmp(&expanded, best))
                            .is_lt()
                    })
                {
                    best = Some((i, expanded));
                }
            }
            let (i, row) = best.ok_or_else(|| invalid("unordered polynomial divisions"))?;
            if let Some(position) = sorted.iter().position(|other| *other == row) {
                positions[i] = Some(position);
            } else {
                positions[i] = Some(sorted.len());
                sorted.push(row);
            }
        }
        if positions
            .iter()
            .enumerate()
            .any(|(i, position)| *position != Some(i))
        {
            node = PolynomialNode::transform(&node, ctx, &|variable| {
                PolynomialNode::variable(if variable < first {
                    variable
                } else {
                    first + positions[variable - first].expect("assigned division")
                })
            })?;
        }
        let width = prefix + sorted.len();
        for row in &mut sorted {
            ctx.check_tick()?;
            row.truncate(width);
        }
        Ok(self.clone().replace_divs(node, sorted))
    }

    fn substitute_non_divs(
        &self,
        node: &mut Rc<PolynomialNode>,
        rows: &mut Vec<Vec<Int>>,
    ) -> IslResult<()> {
        let first = self.domain_space().total_dim();
        let mut i = 0;
        while i < rows.len() {
            self.ctx().check_tick()?;
            if rows[i][0] != 1 {
                i += 1;
                continue;
            }
            let column = 2 + first + i;
            let row = rows.remove(i);
            for later in &mut rows[i..] {
                self.ctx().check_tick()?;
                let coefficient = later[column].clone();
                if !coefficient.is_zero() {
                    for (current, replacement) in later[1..column].iter_mut().zip(&row[1..]) {
                        self.ctx().check_tick()?;
                        current.addmul(&coefficient, replacement);
                    }
                    later[column] = Int::zero();
                    normalize_div(later);
                }
            }
            let replacement = PolynomialNode::affine(&row[1..column], &Int::one(), self.ctx())?;
            *node = PolynomialNode::substitute(node, first + i, &[replacement], self.ctx())?;
            *node = PolynomialNode::drop_variables(node, first + i, 1, &mut || {
                self.ctx().check_tick()
            })?;
            for row in &mut *rows {
                self.ctx().check_tick()?;
                row.remove(column);
            }
        }
        Ok(())
    }

    fn reduce_divs(mut self) -> IslResult<Self> {
        let first = self.domain_space().total_dim();
        let ctx = self.ctx().clone();
        while self.n_div() != 0 {
            ctx.check_tick()?;
            let mut rows = self.div_rows();
            let count = rows.len();
            let mut substitutions = Vec::with_capacity(count);
            for i in 0..count {
                ctx.check_tick()?;
                let (row, later) = rows[i..].split_first_mut().expect("division row");
                if row[0].is_zero() {
                    return Err(invalid("unknown polynomial division"));
                }
                let column = 2 + first + i;
                let mut adjustment = vec![Int::zero(); column];
                adjustment[column - 1] = Int::one();
                normalize_div(row);
                reduce_div(row, later, column, &mut adjustment, &ctx)?;
                if needs_invert(row, &ctx)? {
                    seq::neg(&mut row[1..column]);
                    let offset = &row[0] - &Int::one();
                    row[1] += &offset;
                    adjustment[column - 1].neg_assign();
                    for row in &mut *later {
                        ctx.check_tick()?;
                        row[column].neg_assign();
                    }
                    reduce_div(row, later, column, &mut adjustment, &ctx)?;
                }
                substitutions.push(PolynomialNode::affine(&adjustment, &Int::one(), &ctx)?);
            }
            let mut node =
                PolynomialNode::substitute(&self.core.node, first, &substitutions, &ctx)?;
            self.substitute_non_divs(&mut node, &mut rows)?;
            self = self.sort_divs(node, &rows)?;
            if self.n_div() == count {
                break;
            }
        }
        self.remove_redundant_divs()
    }

    fn remove_redundant_divs(mut self) -> IslResult<Self> {
        if self.n_div() == 0 {
            return Ok(self);
        }
        let first = self.domain_space().total_dim();
        let active = self.active_variables()?;
        let inactive: Vec<_> = active[first..]
            .iter()
            .enumerate()
            .filter_map(|(i, used)| (!used).then_some(i))
            .collect();
        if inactive.is_empty() {
            return Ok(self);
        }
        let mut rows = self.div_rows();
        let mut node = self.core.node.clone();
        for i in inactive.into_iter().rev() {
            self.ctx().check_tick()?;
            rows.remove(i);
            for row in &mut rows {
                self.ctx().check_tick()?;
                row.remove(first + 2 + i);
            }
            node = PolynomialNode::drop_variables(&node, first + i, 1, &mut || {
                self.ctx().check_tick()
            })?;
        }
        self = self.replace_divs(node, rows);
        Ok(self)
    }

    #[must_use]
    /// Convert an affine expression and normalize its floor divisions.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn from_aff(aff: Aff) -> Self {
        Self::try_from_aff(aff).expect("affine polynomial conversion failed")
    }

    #[expect(
        clippy::needless_pass_by_value,
        reason = "conversion consumes its source handle"
    )]
    /// Convert an affine expression and normalize its floor divisions.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_from_aff(aff: Aff) -> IslResult<Self> {
        aff.ctx().check_tick()?;
        let Some((denominator, row)) = aff.finite_parts() else {
            return Ok(Self::constant(
                aff.local_space().clone(),
                aff.ctx().val_nan(),
            ));
        };
        Self::from_affine(aff.local_space().clone(), row, denominator)?.reduce_divs()
    }

    #[must_use]
    /// Test whether the quasi-polynomial can be represented by an affine expression.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn isa_aff(&self) -> bool {
        self.try_isa_aff().expect("polynomial affine test failed")
    }

    /// Test whether the quasi-polynomial can be represented by an affine expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_isa_aff(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        Ok(!self.is_infty()
            && !self.is_neginfty()
            && self.core.node.degree(
                0,
                self.domain_space().total_dim() + self.n_div(),
                &mut || self.ctx().check_tick(),
            )? <= 1)
    }

    operation!(as_aff, try_as_aff, Aff);

    /// Convert a quasi-affine polynomial to an affine expression.
    ///
    /// # Errors
    ///
    /// Returns an error if the expression cannot be represented by an affine expression or the context interrupts the computation.
    pub fn try_as_aff(self) -> IslResult<Aff> {
        self.ctx().check_tick()?;
        if !self.try_isa_aff()? {
            return Err(invalid("polynomial is not affine"));
        }
        if self.is_nan() {
            return Ok(Aff::nan_on_domain(self.local_space().clone()));
        }
        let mut denominator = Int::one();
        let mut coefficients =
            vec![Int::zero(); 1 + self.domain_space().total_dim() + self.n_div()];
        self.try_foreach_term(|term| {
            let (numerator, term_den) = (
                &term.core.coefficient.numerator,
                &term.core.coefficient.denominator,
            );
            let common = denominator.lcm(term_den);
            seq::scale(&mut coefficients, &common.div_exact(&denominator));
            let position = term
                .exponents()
                .iter()
                .position(|&exp| exp != 0)
                .map_or(0, |i| i + 1);
            coefficients[position] = numerator * &common.div_exact(term_den);
            denominator = common;
            Ok(())
        })?;
        Ok(Aff::from_coefficients(
            self.local_space().clone(),
            Val::from_integer(self.ctx(), denominator),
            IntVec::from_ints(self.ctx(), coefficients),
        ))
    }

    #[must_use]
    /// Convert the affine bound on the selected dimension to a quasi-polynomial.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn from_constraint(constraint: Constraint, dim: SetDim, pos: usize) -> Self {
        Self::try_from_constraint(constraint, dim, pos)
            .expect("constraint polynomial conversion failed")
    }

    #[expect(
        clippy::needless_pass_by_value,
        reason = "conversion consumes its source handle"
    )]
    /// Convert the affine bound on the selected dimension to a quasi-polynomial.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_from_constraint(constraint: Constraint, dim: SetDim, pos: usize) -> IslResult<Self> {
        Self::try_from_aff(constraint.try_bound(dim, pos)?)
    }

    #[must_use]
    /// Construct a quasi-polynomial with the given term.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn from_term(term: Term) -> Self {
        Self::try_from_term(term).expect("term polynomial conversion failed")
    }

    /// Construct a quasi-polynomial with the given term.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_from_term(term: Term) -> IslResult<Self> {
        term.ctx().check_tick()?;
        let TermInner {
            local_space,
            coefficient,
            exponents,
        } = Rc::unwrap_or_clone(term.core);
        let mut node = Rc::new(PolynomialNode::Constant(PolynomialCoeff::Finite(
            coefficient,
        )));
        if !node_is_zero(&node) {
            for (variable, exponent) in exponents.into_iter().enumerate() {
                local_space.ctx().check_tick()?;
                if exponent != 0 {
                    let mut coefficients = Vec::new();
                    let capacity = usize::try_from(exponent)
                        .ok()
                        .and_then(|power| power.checked_add(1))
                        .ok_or_else(|| invalid("polynomial degree exceeds storage capacity"))?;
                    coefficients
                        .try_reserve_exact(capacity)
                        .map_err(|_| invalid("polynomial degree exceeds storage capacity"))?;
                    let zero = zero_polynomial_node();
                    for _ in 0..exponent {
                        local_space.ctx().check_tick()?;
                        coefficients.push(zero.clone());
                    }
                    coefficients.push(node);
                    node = PolynomialNode::normalized(variable, coefficients);
                }
            }
        }
        Ok(Self::from_node(local_space, node))
    }

    /// Nonzero terms in polynomial traversal order.
    /// # Panics
    /// Panics for nonfinite expressions or interruption.
    pub fn terms(&self) -> impl ExactSizeIterator<Item = Term> + use<> {
        self.try_terms().expect("term traversal failed")
    }
    /// # Errors
    /// Returns an error for nonfinite expressions or interruption.
    pub fn try_terms(&self) -> IslResult<impl ExactSizeIterator<Item = Term> + use<>> {
        let mut terms = Vec::new();
        self.try_foreach_term(|term| {
            terms.push(term);
            Ok(())
        })?;
        Ok(terms.into_iter())
    }
    fn try_foreach_term(&self, mut f: impl FnMut(Term) -> IslResult<()>) -> IslResult<()> {
        let mut exponents = vec![0; self.domain_space().total_dim() + self.n_div()];
        self.core
            .node
            .foreach_term(self.local_space(), &mut exponents, &mut f)
    }

    #[must_use]
    /// Insert dimensions at the given position.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn insert_dims(self, dim: SetDim, pos: usize, count: usize) -> Self {
        self.try_insert_dims(dim, pos, count)
            .expect("polynomial dimension insertion failed")
    }

    /// Insert dimensions at the given position.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_insert_dims(mut self, dim: SetDim, pos: usize, count: usize) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        if pos > self.dim(dim) {
            return Err(invalid("polynomial dimension position out of bounds"));
        }
        let first = dim_offset(self.domain_space(), dim) + pos;
        let inner = crate::cow::make_mut(&mut self.core);
        inner.node = PolynomialNode::shift(&inner.node, first, count, &mut || ctx.check_tick())?;
        inner
            .local_space
            .insert_dims_mut(space_dim(dim), pos, count);
        Ok(self)
    }

    #[must_use]
    /// Append dimensions to the selected tuple or parameter list.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn add_dims(self, dim: SetDim, count: usize) -> Self {
        self.try_add_dims(dim, count)
            .expect("polynomial dimension insertion failed")
    }

    /// Append dimensions to the selected tuple or parameter list.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension insertion is invalid or the context interrupts the computation.
    pub fn try_add_dims(self, dim: SetDim, count: usize) -> IslResult<Self> {
        let pos = self.dim(dim);
        self.try_insert_dims(dim, pos, count)
    }

    #[must_use]
    /// Drop the selected dimensions and their terms.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self {
        self.try_drop_dims(dim, range)
            .expect("polynomial dimension drop failed")
    }

    /// Drop the selected dimensions and their terms.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_drop_dims(mut self, dim: SetDim, range: impl RangeBounds<usize>) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let (pos, count) = normalize_range(self.dim(dim), range)?;
        self.drop_dimensions(space_dim(dim), pos, count, &mut || ctx.check_tick())?;
        Ok(self)
    }

    fn drop_dimensions(
        &mut self,
        dim: SpaceDim,
        pos: usize,
        count: usize,
        tick: &mut Tick<'_>,
    ) -> IslResult<()> {
        let position = if dim == SpaceDim::Param {
            pos
        } else {
            self.domain_space().n_param() + pos
        };
        let inner = crate::cow::make_mut(&mut self.core);
        inner.node = PolynomialNode::drop_variables(&inner.node, position, count, tick)?;
        inner.local_space.drop_dims_mut(dim, pos, count);
        Ok(())
    }

    #[must_use]
    /// Move the selected dimensions between parameters and the set tuple.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn move_dims(
        self,
        dst: SetDim,
        dst_pos: usize,
        src: SetDim,
        src_range: impl RangeBounds<usize>,
    ) -> Self {
        self.try_move_dims(dst, dst_pos, src, src_range)
            .expect("polynomial dimension move failed")
    }

    /// Move the selected dimensions between parameters and the set tuple.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_move_dims(
        mut self,
        dst: SetDim,
        dst_pos: usize,
        src: SetDim,
        src_range: impl RangeBounds<usize>,
    ) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let (src_pos, count) = normalize_range(self.dim(src), src_range)?;
        if dst_pos > self.dim(dst) || (dst == src && count != 0 && dst_pos != src_pos) {
            return Err(invalid("invalid polynomial dimension move"));
        }
        let destination = dim_offset(self.domain_space(), dst) + dst_pos;
        let source = dim_offset(self.domain_space(), src) + src_pos;
        self = self.reorder_block(destination, source, count)?;
        crate::cow::make_mut(&mut self.core)
            .local_space
            .move_dims_mut(space_dim(dst), dst_pos, space_dim(src), src_pos, count);
        if count == 0 {
            return Ok(self);
        }
        self.reduce_divs()
    }

    fn reorder_block(mut self, destination: usize, source: usize, count: usize) -> IslResult<Self> {
        if count == 0 || source == destination || destination == source + count {
            return Ok(self);
        }
        let target = if destination > source {
            destination - count
        } else {
            destination
        };
        let position = |value| {
            if (source..source + count).contains(&value) {
                target + value - source
            } else if (source + count..destination).contains(&value) {
                value - count
            } else if (destination..source).contains(&value) {
                value + count
            } else {
                value
            }
        };
        let node = PolynomialNode::transform(&self.core.node, self.ctx(), &|var| {
            PolynomialNode::variable(position(var))
        })?;
        crate::cow::make_mut(&mut self.core).node = node;
        Ok(self)
    }

    operation!(domain_reverse, try_domain_reverse, Self);

    /// Reverse the relation wrapped by the domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the domain does not wrap a relation or the context interrupts the computation.
    pub fn try_domain_reverse(mut self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let old = set_space(self.domain_space().clone());
        if !old.is_wrapping() {
            return Err(invalid("polynomial domain is not a wrapped relation"));
        }
        let unwrapped = old.clone().unwrap();
        let param = self.dim(SetDim::Param);
        let input = unwrapped.as_space().dim(SpaceDim::In).unwrap_or(0);
        let output = unwrapped.as_space().dim(SpaceDim::Out).unwrap_or(0);
        self = self.reorder_block(param, param + input, output)?;
        let inner = crate::cow::make_mut(&mut self.core);
        let (_, mut divisions) = inner.local_space.clone().into_parts();
        if input != 0 && output != 0 {
            divisions.move_columns(2 + param, 2 + param + input, output);
        }
        inner.local_space = LocalSpace::from_parts(old.wrapped_reverse().into_space(), divisions);
        self.reduce_divs()
    }

    operation!(project_domain_on_params, try_project_domain_on_params, Self);

    /// Project the expression domain onto its parameter space.
    ///
    /// # Errors
    ///
    /// Returns an error if the expression still depends on set dimensions or the context interrupts the computation.
    pub fn try_project_domain_on_params(self) -> IslResult<Self> {
        if self.try_involves_dims(SetDim::Set, ..)? {
            return Err(invalid("polynomial involves domain dimensions"));
        }
        let result = self.try_drop_dims(SetDim::Set, ..)?;
        let space = result.domain_space().clone().params();
        Ok(result.reset_domain_space(space))
    }

    operation!(homogenize, try_homogenize, Self);

    /// Raise each term to the same total degree using a new set dimension.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    ///
    /// # Panics
    ///
    /// Panics if the total degree cannot be represented.
    pub fn try_homogenize(self) -> IslResult<Self> {
        let degree = self.try_degree()?;
        let polynomial = self.try_insert_dims(SetDim::Set, 0, 1)?;
        if degree <= 0 {
            return Ok(polynomial);
        }
        let mut result = zero_polynomial_node();
        polynomial.try_foreach_term(|mut term| {
            let start = polynomial.dim(SetDim::Param);
            let end = polynomial.domain_space().total_dim();
            let inner = crate::cow::make_mut(&mut term.core);
            let degree = u32::try_from(degree).expect("positive total degree");
            inner.exponents[start] = degree - inner.exponents[start..end].iter().sum::<u32>();
            let term = Self::try_from_term(term)?;
            result = PolynomialNode::sum(&result, &term.core.node, polynomial.ctx())?;
            Ok(())
        })?;
        Ok(Self::from_node(polynomial.local_space().clone(), result))
    }

    /// Visit the polynomial and the domain extended with its floor divisions.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn as_polynomial_on_domain(&self, domain: &BasicSet, mut f: impl FnMut(BasicSet, Self)) {
        self.ctx().assert_same(domain.ctx());
        self.try_as_polynomial_on_domain(domain, |domain, poly| {
            f(domain, poly);
            Ok(())
        })
        .expect("polynomial domain lifting failed");
    }

    /// Visit the polynomial and the domain extended with its floor divisions.
    ///
    /// # Errors
    ///
    /// Returns an error if the spaces are incompatible or the context interrupts the computation. Callback errors are propagated.
    pub fn try_as_polynomial_on_domain(
        &self,
        domain: &BasicSet,
        f: impl FnOnce(BasicSet, Self) -> IslResult<()>,
    ) -> IslResult<()> {
        self.ctx().assert_same(domain.ctx());
        self.ctx().check_tick()?;
        if self.domain_space() != domain.space() {
            return Err(invalid("polynomial and basic set domain spaces differ"));
        }
        if self.n_div() == 0 {
            return f(domain.clone(), self.clone());
        }
        let domain = self.local_space().lift_basic_set(domain.clone())?;
        let polynomial = Self::from_node(
            LocalSpace::from(domain.space().clone()),
            self.core.node.clone(),
        );
        f(domain, polynomial)
    }

    operation!(substitute_equalities, try_substitute_equalities, Self, equalities: impl std::borrow::Borrow<BasicSet>);
    operation!(gist, try_gist, Self, context: impl std::borrow::Borrow<Set>);
    operation!(gist_params, try_gist_params, Self, context: impl std::borrow::Borrow<Set>);

    /// Simplify the expression with the given equalities.
    ///
    /// # Errors
    ///
    /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
    pub fn try_substitute_equalities(
        self,
        equalities: impl std::borrow::Borrow<BasicSet>,
    ) -> IslResult<Self> {
        let equalities = equalities.borrow().clone();
        self.ctx().assert_same(equalities.ctx());
        self.ctx().check_tick()?;
        if self.domain_space() != equalities.space() {
            return Err(invalid("polynomial and equality domains differ"));
        }
        let count = self.n_div();
        self.substitute_equalities_lifted(&equalities.add_set_dims(count))
    }

    fn substitute_equalities_lifted(self, equalities: &BasicSet) -> IslResult<Self> {
        self.ctx().assert_same(equalities.ctx());
        let ctx = self.ctx();
        ctx.check_tick()?;
        if equalities.n_equality() == 0 {
            return Ok(self);
        }
        let width = 1 + self.domain_space().total_dim() + self.n_div();
        let mut divisions = self.div_rows();
        let mut node = self.core.node.clone();
        for constraint in equalities.constraints() {
            ctx.check_tick()?;
            if constraint.kind() != crate::ConstraintKind::Equality {
                continue;
            }
            let mut row = constraint.coefficients().into_values();
            let Some(pivot) = seq::last_non_zero(&row) else {
                continue;
            };
            if pivot == 0 || pivot >= width {
                continue;
            }
            row.truncate(width);
            for div in &mut divisions {
                ctx.check_tick()?;
                if !div[pivot + 1].is_zero() {
                    let (denominator, coefficients) = div.split_first_mut().expect("division row");
                    seq::elim(coefficients, &row, pivot, Some(denominator));
                    normalize_div(div);
                }
            }
            let denominator = -std::mem::replace(&mut row[pivot], Int::zero());
            let replacement = PolynomialNode::affine(&row, &denominator, ctx)?;
            node = PolynomialNode::substitute(&node, pivot - 1, &[replacement], ctx)?;
        }
        self.substitute_non_divs(&mut node, &mut divisions)?;
        self.sort_divs(node, &divisions)?.reduce_divs()
    }

    /// Simplify the expression using the given context.
    ///
    /// # Errors
    ///
    /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
    pub fn try_gist(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        self.ctx().check_tick()?;
        if self.domain_space() != context.space() {
            return Err(invalid("polynomial and gist context spaces differ"));
        }
        if self.is_cst() {
            return Ok(self);
        }
        let context = self.local_space().lift_set(context)?;
        self.substitute_equalities_lifted(&context.affine_hull()?)
    }

    /// Simplify the expression using the given parameter constraints.
    ///
    /// # Errors
    ///
    /// Returns an error if the domain or parameters are incompatible or the context interrupts the computation.
    pub fn try_gist_params(self, context: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        self.ctx().check_tick()?;
        let context =
            Set::universe(set_space(self.domain_space().clone())).intersect_params(context)?;
        self.try_align_params(context.space())?.try_gist(context)
    }
}

impl PolynomialNode {
    fn foreach_term(
        &self,
        space: &LocalSpace,
        exponents: &mut [u32],
        f: &mut impl FnMut(Term) -> IslResult<()>,
    ) -> IslResult<()> {
        space.ctx().check_tick()?;
        match self {
            Self::Constant(value) if value.is_zero() => Ok(()),
            Self::Constant(PolynomialCoeff::Finite(coefficient)) => f(Term {
                core: crate::cow::new(TermInner {
                    local_space: space.clone(),
                    coefficient: coefficient.clone(),
                    exponents: exponents.to_vec(),
                }),
            }),
            Self::Constant(_) => Err(invalid("cannot handle NaN/infty polynomial")),
            Self::Polynomial {
                variable,
                coefficients,
            } => {
                for (exponent, coefficient) in coefficients.iter().enumerate() {
                    exponents[*variable] = u32::try_from(exponent)
                        .map_err(|_| invalid("polynomial exponent overflow"))?;
                    coefficient.foreach_term(space, exponents, f)?;
                }
                exponents[*variable] = 0;
                Ok(())
            }
        }
    }
}

impl Term {
    #[must_use]
    pub fn dim(&self, dim: LocalSpaceDim) -> usize {
        self.local_space().dim(dim)
    }

    #[must_use]
    /// Return the exponent of the selected variable.
    ///
    /// # Panics
    ///
    /// Panics if the selected position is outside its dimension category.
    pub fn exponent(&self, dim: LocalSpaceDim, pos: usize) -> u32 {
        assert!(pos < self.dim(dim), "term dimension out of bounds");
        let space = self.local_space().space();
        let offset = match dim {
            LocalSpaceDim::Param => 0,
            LocalSpaceDim::Set => space.n_param(),
            LocalSpaceDim::Div => space.total_dim(),
            LocalSpaceDim::In | LocalSpaceDim::Out => unreachable!("term domain is set-shaped"),
        };
        self.exponents()[offset + pos]
    }

    #[must_use]
    /// Return the affine expression inside the selected floor division.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn div(&self, pos: usize) -> Aff {
        self.try_div(pos).expect("term division lookup failed")
    }

    /// Return the affine expression inside the selected floor division.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_div(&self, pos: usize) -> IslResult<Aff> {
        self.ctx().check_tick()?;
        if pos >= self.local_space().n_div() {
            return Err(invalid("term division position out of bounds"));
        }
        let row = self.local_space().divisions().row(pos);
        Ok(Aff::from_coefficients(
            self.local_space().clone(),
            Val::from_integer(self.ctx(), row[0].clone()),
            IntVec::from_ints(self.ctx(), row[1..].to_vec()),
        ))
    }
}

impl BasicMap {
    #[must_use]
    /// Convert the quasi-polynomial to its graph.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn from_qpolynomial(qp: QPolynomial) -> Self {
        Self::try_from_qpolynomial(qp).expect("polynomial graph conversion failed")
    }

    /// Convert the quasi-polynomial to its graph.
    ///
    /// # Errors
    ///
    /// Returns an error if the polynomial is not quasi-affine or the context interrupts the computation.
    pub fn try_from_qpolynomial(qp: QPolynomial) -> IslResult<Self> {
        Self::from_aff(qp.try_as_aff()?).map_err(Into::into)
    }
}

impl PwDimValue for QPolynomial {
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

impl QPolynomial {
    pub(super) fn terms_of_sign(&self, signs: &[i32], target: i32) -> IslResult<Self> {
        let mut node = zero_polynomial_node();
        self.try_foreach_term(|term| {
            let mut sign = val_sign(&term.coefficient());
            for (&sign_here, &exponent) in signs.iter().zip(term.exponents()) {
                self.ctx().check_tick()?;
                if exponent % 2 != 0 {
                    sign *= if sign_here > 0 { 1 } else { -1 };
                }
            }
            if sign == target {
                let term = Self::try_from_term(term)?;
                node = PolynomialNode::sum(&node, &term.core.node, self.ctx())?;
            }
            Ok(())
        })?;
        Ok(Self::from_node(self.local_space().clone(), node))
    }

    pub(super) fn make_divs_pos(self, signs: &[i32]) -> IslResult<Self> {
        let ctx = self.ctx();
        let first = self.domain_space().total_dim();
        let mut rows = self.div_rows();
        let mut node = self.core.node.clone();
        for i in 0..rows.len() {
            ctx.check_tick()?;
            let (row, later) = rows[i..].split_first_mut().expect("division row");
            let denominator = row[0].clone();
            let column = 2 + first + i;
            let mut adjustment = vec![Int::zero(); column];
            if row[1] < denominator {
                adjustment[0] = &row[1].div_floor(&denominator) - &Int::one();
                row[1].submul(&denominator, &adjustment[0]);
            }
            for (j, value) in row[2..column].iter_mut().enumerate() {
                ctx.check_tick()?;
                let sign = signs.get(j).copied().unwrap_or(1);
                if (sign > 0 && *value < 0) || (sign < 0 && *value > 0) {
                    adjustment[1 + j] = if sign < 0 {
                        value.div_ceil(&denominator)
                    } else {
                        value.div_floor(&denominator)
                    };
                    value.submul(&denominator, &adjustment[1 + j]);
                }
            }
            for row in later {
                ctx.check_tick()?;
                let coefficient = row[column].clone();
                if !coefficient.is_zero() {
                    for (value, adjustment) in row[1..column].iter_mut().zip(&adjustment) {
                        ctx.check_tick()?;
                        value.addmul(&coefficient, adjustment);
                    }
                }
            }
            adjustment[column - 1] = Int::one();
            let affine = PolynomialNode::affine(&adjustment, &Int::one(), ctx)?;
            node = PolynomialNode::substitute(&node, first + i, &[affine], ctx)?;
        }
        Ok(self.replace_divs(node, rows))
    }

    pub(super) fn drop_floors(self, down: bool) -> IslResult<Self> {
        let ctx = self.ctx();
        let first = self.domain_space().total_dim();
        let mut node = self.core.node.clone();
        for i in (0..self.n_div()).rev() {
            ctx.check_tick()?;
            let division = self.local_space().divisions().row(i);
            let mut row = division[1..2 + first + i].to_vec();
            if down {
                row[0] -= &(&division[0] - &Int::one());
            }
            let value = PolynomialNode::affine(&row, &division[0], ctx)?;
            node = PolynomialNode::substitute(&node, first + i, &[value], ctx)?;
        }
        Ok(Self::from_node(
            LocalSpace::from(self.domain_space().clone()),
            node,
        ))
    }

    pub(super) fn fix_div(self, i: usize, value: &Int) -> IslResult<Self> {
        let ctx = self.ctx();
        let column = 2 + self.domain_space().total_dim() + i;
        let mut rows = self.div_rows();
        rows.remove(i);
        for row in &mut rows {
            ctx.check_tick()?;
            let coefficient = row.remove(column);
            row[1].addmul(&coefficient, value);
        }
        let constant = PolynomialNode::from_val(Val::from_integer(ctx, value.clone()));
        let node = PolynomialNode::substitute(&self.core.node, column - 2, &[constant], ctx)?;
        let node = PolynomialNode::drop_variables(&node, column - 2, 1, &mut || ctx.check_tick())?;
        Ok(self.replace_divs(node, rows))
    }

    pub(super) fn lift_with_domain(&self, space: &Space) -> IslResult<Self> {
        self.ctx().assert_same(space.ctx());
        self.ctx().check_tick()?;
        let extra = space.total_dim() - self.domain_space().total_dim();
        self.clone()
            .try_add_dims(SetDim::Set, extra)
            .map(|value| value.reset_domain_space(space.clone()))
    }

    pub(super) fn try_opt_on_domain(&self, mut domain: Set, maximize: bool) -> IslResult<Val> {
        self.ctx().assert_same(domain.ctx());
        let ctx = self.ctx();
        ctx.check_tick()?;
        if let Some(value) = self.constant_value() {
            return Ok(value);
        }
        let total = self.domain_space().total_dim();
        let n_param = self.dim(SetDim::Param);
        for (i, active) in self.active_variables()?.into_iter().take(total).enumerate() {
            ctx.check_tick()?;
            if !active {
                let (dim, pos) = if i < n_param {
                    (SetDim::Param, i)
                } else {
                    (SetDim::Set, i - n_param)
                };
                domain = domain.eliminate(dim, pos, 1)?.fix_si(dim, pos, 0)?;
            }
        }
        let mut optimum = None;
        for point in domain.points()? {
            let point = point?;
            ctx.check_tick()?;
            let value = self.try_eval(&point)?;
            optimum = Some(match optimum.take() {
                None => value,
                Some(previous) => {
                    if maximize {
                        Val::max(previous, value)
                    } else {
                        Val::min(previous, value)
                    }
                }
            });
        }
        Ok(optimum.unwrap_or_else(|| ctx.val(0)))
    }
}

macro_rules! dimension_convenience {
    () => {
        #[must_use]
        pub fn add_params(self, count: usize) -> Self {
            self.add_dims(SetDim::Param, count)
        }
        #[must_use]
        pub fn add_domain_dims(self, count: usize) -> Self {
            self.add_dims(SetDim::Set, count)
        }
        #[must_use]
        pub fn insert_params(self, pos: usize, count: usize) -> Self {
            self.insert_dims(SetDim::Param, pos, count)
        }
        #[must_use]
        pub fn insert_domain_dims(self, pos: usize, count: usize) -> Self {
            self.insert_dims(SetDim::Set, pos, count)
        }
        #[must_use]
        pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self {
            self.drop_dims(SetDim::Param, range)
        }
        #[must_use]
        pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
            self.drop_dims(SetDim::Set, range)
        }
        #[must_use]
        pub fn move_params_to_domain(self, pos: usize, range: impl RangeBounds<usize>) -> Self {
            self.move_dims(SetDim::Set, pos, SetDim::Param, range)
        }
        #[must_use]
        pub fn move_domain_to_params(self, pos: usize, range: impl RangeBounds<usize>) -> Self {
            self.move_dims(SetDim::Param, pos, SetDim::Set, range)
        }
    };
}
pub(super) use dimension_convenience;

impl QPolynomial {
    dimension_convenience!();
}

impl QPolynomial {
    pub(super) fn apply_inverse_matrix(
        self,
        space: Space,
        inverse: &crate::math::raw_mat::RawMat,
    ) -> IslResult<Self> {
        self.ctx().assert_same(space.ctx());
        let ctx = self.ctx();
        ctx.check_tick()?;
        let original = self.domain_space().total_dim();
        let target = space.total_dim();
        let denominator = &inverse.row(0)[0];
        let mut subs = Vec::with_capacity(original + self.n_div());
        for i in 0..original {
            ctx.check_tick()?;
            subs.push(PolynomialNode::affine(
                inverse.row(i + 1),
                denominator,
                ctx,
            )?);
        }
        for i in 0..self.n_div() {
            ctx.check_tick()?;
            subs.push(PolynomialNode::variable(target + i));
        }
        let node = PolynomialNode::substitute(&self.core.node, 0, &subs, ctx)?;
        let mut divisions = DenseRows::empty(2 + target + self.n_div());
        for i in 0..self.n_div() {
            ctx.check_tick()?;
            let source = self.local_space().divisions().row(i);
            let mut row = vec![Int::zero(); divisions.columns()];
            row[0] = &source[0] * denominator;
            for (j, value) in row[1..2 + target].iter_mut().enumerate() {
                for (k, coefficient) in source[1..2 + original].iter().enumerate() {
                    ctx.check_tick()?;
                    value.addmul(coefficient, &inverse.row(k)[j]);
                }
            }
            for (value, coefficient) in row[2 + target..].iter_mut().zip(&source[2 + original..]) {
                ctx.check_tick()?;
                *value = coefficient * denominator;
            }
            divisions.push(row);
        }
        Self::from_node(LocalSpace::from_parts(space, divisions), node).reduce_divs()
    }
}

#[cfg(test)]
mod arithmetic_tests {
    use super::*;

    #[test]
    fn arithmetic_normalizes_nodes_and_special_values() {
        let ctx = Context::new();
        let domain = SetSpace::anonymous(&ctx, 1, 1);
        let parameter = QPolynomial::var_on_domain(domain.clone(), SetDim::Param, 0);
        let variable = QPolynomial::var_on_domain(domain.clone(), SetDim::Set, 0);
        let one = QPolynomial::one_on_domain(domain.clone());
        let polynomial = parameter * variable.clone() + one.clone();
        let dropped = polynomial.drop_params(..);
        assert_eq!(dropped.constant_value(), Some(ctx.val(1)));
        assert_eq!(dropped.coefficient_count(), 0);

        let zero = QPolynomial::zero_on_domain(domain.clone());
        let infinity = QPolynomial::infty_on_domain(domain.clone());
        let negative_infinity = QPolynomial::neginfty_on_domain(domain.clone());
        let nan = QPolynomial::nan_on_domain(domain);
        assert!(nan.clone().pow(0).is_one());
        assert!(zero.clone().pow(0).is_one());
        assert!((zero.clone() * infinity.clone()).is_zero());
        assert!((zero * nan).is_nan());
        assert!((variable * infinity.clone()).is_nan());
        assert!((infinity.clone() + negative_infinity).is_nan());
        assert!((one.clone().scale_val(-2) * infinity).is_neginfty());
        assert_eq!(
            one.scale_down_val(-2).constant_value(),
            Some(ctx.val_fraction(-1, 2))
        );
    }

    #[test]
    fn nested_floors_merge_duplicate_dependencies() {
        let ctx = Context::new();
        let space = ctx.set_space(0, 1).into_space();
        let local = LocalSpace::from(space).add_division(2, ctx.int_vec([0, 1]));
        let left = local
            .clone()
            .add_division(2, ctx.int_vec([0, 1, 0]))
            .add_division(5, ctx.int_vec([0, 0, 1, 1]));
        let right = local.add_division(5, ctx.int_vec([0, 0, 2]));
        let left = QPolynomial::from_aff(Aff::from_coefficients(
            left,
            1,
            ctx.int_vec([0, 0, 0, 0, 1]),
        ));
        let right =
            QPolynomial::from_aff(Aff::from_coefficients(right, 1, ctx.int_vec([0, 0, 0, 1])));
        assert_eq!(left.n_div(), 2);
        assert!(left.plain_is_equal(&right));
    }

    #[test]
    fn affine_floor_inversion_cancels_the_division() {
        let ctx = Context::new();
        let domain = SetSpace::anonymous(&ctx, 0, 1);
        let floor = |offset| {
            let local = LocalSpace::from(domain.as_space().clone())
                .add_division(2, ctx.int_vec([offset, 1]));
            QPolynomial::from_aff(Aff::from_coefficients(local, 1, ctx.int_vec([0, 0, 1])))
        };
        let sum = floor(0) + floor(1);
        assert_eq!(sum.n_div(), 0);
        assert!(sum.plain_is_equal(QPolynomial::var_on_domain(domain, SetDim::Set, 0)));
    }
}
