use crate::aff::{
    expression_domain_space, multi_result_tuple, parameters_match, scalar_expression_space,
};
use crate::expression::{domains_are_disjoint, pieces_plain_is_equal};
use crate::expression::{indexed_entries_equal, remove_indexed_entry};
use crate::int::Int;
use crate::math::seq;
use crate::space::TupleKey;
use crate::val::ValOwned;
use crate::{Context, LocalSpace, Set, SetSpace, Space, Val};
use core::cmp::Ordering;
use core::fmt;
use std::collections::HashMap;

use std::rc::Rc;

#[derive(Clone, Debug, Eq, PartialEq)]
struct RationalCoeff {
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
enum PolynomialCoeff {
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
enum PolynomialNode {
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
struct QPolynomialInner {
    local_space: LocalSpace,
    node: Rc<PolynomialNode>,
}

/// An exact recursive quasi-polynomial over a set-shaped local space.
pub struct QPolynomial {
    core: Rc<QPolynomialInner>,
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
        let zero = PolynomialCoeff::Finite(RationalCoeff {
            numerator: Int::zero(),
            denominator: Int::one(),
        });
        let one = PolynomialCoeff::Finite(RationalCoeff {
            numerator: Int::one(),
            denominator: Int::one(),
        });
        Self {
            core: crate::cow::new(QPolynomialInner {
                local_space,
                node: PolynomialNode::polynomial(
                    position,
                    vec![
                        Rc::new(PolynomialNode::Constant(zero)),
                        Rc::new(PolynomialNode::Constant(one)),
                    ],
                ),
            }),
        }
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

    fn align_params_to_mut(&mut self, model: &Space) {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.local_space().space(), model) {
            return;
        }
        let source_parameters = self.local_space().space().n_param();
        let core = crate::cow::make_mut(&mut self.core);
        let reordering = core.local_space.align_params_to_mut(model);
        core.node = realign_polynomial_node(&core.node, source_parameters, &reordering);
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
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
    fn plain_cmp(&self, other: &Self) -> Ordering {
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
) -> Rc<PolynomialNode> {
    if matches!(node.as_ref(), PolynomialNode::Constant(_)) {
        return Rc::clone(node);
    }
    let mut monomials = Vec::new();
    collect_monomials(node, &mut Vec::new(), &mut monomials);
    for monomial in &mut monomials {
        for (variable, _) in &mut monomial.powers {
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
    build_polynomial_node(monomials)
}

fn collect_monomials(
    node: &PolynomialNode,
    powers: &mut Vec<(usize, u32)>,
    monomials: &mut Vec<PolynomialMonomial>,
) {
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
                collect_monomials(coefficient, powers, monomials);
                if degree != 0 {
                    powers.pop();
                }
            }
        }
    }
}

fn build_polynomial_node(monomials: Vec<PolynomialMonomial>) -> Rc<PolynomialNode> {
    if monomials.is_empty() {
        return zero_polynomial_node();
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
        return Rc::new(PolynomialNode::Constant(PolynomialCoeff::Finite(
            monomials
                .into_iter()
                .next()
                .expect("nonempty monomial list")
                .coefficient,
        )));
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
        let degree = monomial
            .powers
            .iter()
            .position(|(candidate, _)| *candidate == variable)
            .map_or(0, |position| monomial.powers.remove(position).1);
        groups[usize::try_from(degree).expect("u32 fits usize")].push(monomial);
    }
    PolynomialNode::polynomial(
        variable,
        groups.into_iter().map(build_polynomial_node).collect(),
    )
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
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        Rc::ptr_eq(&self.core, &other.core)
            || (self.local_space().plain_is_equal(other.local_space())
                && self.core.coefficient == other.core.coefficient
                && self.core.exponents == other.core.exponents)
    }
}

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

    #[must_use]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = QPolynomial> + '_ {
        self.core.elements.iter().cloned().map(|element| {
            crate::cow::record_iterator_item();
            element
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `value` has a different domain.
    pub fn add_piece(mut self, value: QPolynomial) -> Self {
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

    fn align_params_to_mut(&mut self, model: &Space) {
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

    fn fold_same_space_mut(&mut self, other: Self) {
        self.ctx().assert_same(other.ctx());
        assert_eq!(self.kind(), other.kind(), "fold-kind mismatch");
        assert_eq!(
            self.domain_space(),
            other.domain_space(),
            "fold domain spaces do not match"
        );
        // isl_qpolynomial_fold_fold_on_domain propagates a singleton NaN.
        // The raw C fold-fold operation only concatenates the two lists.
        if self.is_empty() || other.involves_nan() {
            *self = other;
            return;
        }
        if other.is_empty() || self.involves_nan() {
            return;
        }
        let other = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        crate::cow::make_mut(&mut self.core)
            .elements
            .extend(other.elements);
    }

    fn involves_nan(&self) -> bool {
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
    pub fn plain_is_equal(&self, other: &Self) -> bool {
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

struct PwQPolynomialPieceCore {
    domain: Set,
    value: QPolynomial,
}

impl Clone for PwQPolynomialPieceCore {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwQPolynomialInner {
    space: Space,
    domain_space: Space,
    pieces: Vec<PwQPolynomialPieceCore>,
}

impl Clone for PwQPolynomialInner {
    fn clone(&self) -> Self {
        Self {
            space: self.space.clone(),
            domain_space: self.domain_space.clone(),
            pieces: self.pieces.clone(),
        }
    }
}

/// A quasi-polynomial defined piecewise over one set space.
pub struct PwQPolynomial {
    core: Rc<PwQPolynomialInner>,
}

impl Clone for PwQPolynomial {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
        }
    }
}
impl PwQPolynomial {
    fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if parameters_match(&self.core.domain_space, model) {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        core.domain_space.align_params_to_mut(model);
        for piece in &mut core.pieces {
            piece.domain.align_params_to_mut(model);
            piece.value.align_params_to_mut(model);
        }
        self
    }
}

impl PwQPolynomial {
    #[must_use]
    pub fn empty(space: SetSpace) -> Self {
        let domain_space = space.into_space();
        Self::empty_with_domain(scalar_expression_space(domain_space.clone()), domain_space)
    }

    /// Create a zero piecewise quasi-polynomial on the full one-output space.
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
            core: crate::cow::new(PwQPolynomialInner {
                space,
                domain_space,
                pieces: Vec::new(),
            }),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.domain_space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        &self.core.space
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_id<'name>(mut self, id: impl crate::IntoIdArg<'name>) -> Self {
        let tuple = multi_result_tuple(self.space());
        let space = self.space().clone().set_tuple_id(tuple, id);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space {
        &self.core.domain_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.pieces.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.pieces.is_empty()
    }

    #[must_use]
    /// Whether all pairs of piece domains are provably disjoint.
    pub fn is_disjoint(&self) -> bool {
        domains_are_disjoint(self.core.pieces.iter().map(|piece| &piece.domain))
    }

    #[must_use]
    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, QPolynomial)> + '_ {
        self.core.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone(), piece.value.clone())
        })
    }

    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set, value: QPolynomial) -> Self {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(value.ctx());
        if domain.is_empty() || value.is_zero() {
            return self;
        }
        assert_eq!(self.domain_space(), domain.space(), "piece domain mismatch");
        assert_eq!(
            self.domain_space(),
            value.local_space().space(),
            "piece value domain mismatch"
        );
        crate::cow::make_mut(&mut self.core)
            .pieces
            .push(PwQPolynomialPieceCore { domain, value });
        self
    }

    fn involves_nan(&self) -> bool {
        self.core.pieces.iter().any(|piece| piece.value.is_nan())
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.space() == other.space()
            && pieces_plain_is_equal(
                self.core
                    .pieces
                    .iter()
                    .map(|piece| (&piece.domain, &piece.value)),
                other
                    .core
                    .pieces
                    .iter()
                    .map(|piece| (&piece.domain, &piece.value)),
                QPolynomial::plain_is_equal,
            )
    }
}

impl fmt::Debug for PwQPolynomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwQPolynomial")
            .field("space", &self.core.space)
            .field("piece_count", &self.core.pieces.len())
            .finish_non_exhaustive()
    }
}

struct PwQPolynomialFoldPieceCore {
    domain: Set,
    value: QPolynomialFold,
}

impl Clone for PwQPolynomialFoldPieceCore {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwQPolynomialFoldInner {
    kind: FoldKind,
    space: Space,
    domain_space: Space,
    pieces: Vec<PwQPolynomialFoldPieceCore>,
}

impl Clone for PwQPolynomialFoldInner {
    fn clone(&self) -> Self {
        Self {
            kind: self.kind,
            space: self.space.clone(),
            domain_space: self.domain_space.clone(),
            pieces: self.pieces.clone(),
        }
    }
}

/// A min/max quasi-polynomial fold defined piecewise over one set space.
pub struct PwQPolynomialFold {
    core: Rc<PwQPolynomialFoldInner>,
}

impl Clone for PwQPolynomialFold {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
        }
    }
}
impl PwQPolynomialFold {
    fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if parameters_match(&self.core.domain_space, model) {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        core.domain_space.align_params_to_mut(model);
        for piece in &mut core.pieces {
            piece.domain.align_params_to_mut(model);
            piece.value.align_params_to_mut(model);
        }
        self
    }
}

impl PwQPolynomialFold {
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
            core: crate::cow::new(PwQPolynomialFoldInner {
                kind,
                space,
                domain_space,
                pieces: Vec::new(),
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
    pub fn space(&self) -> &Space {
        &self.core.space
    }

    #[must_use]
    #[track_caller]
    pub fn set_range_tuple_id<'name>(mut self, id: impl crate::IntoIdArg<'name>) -> Self {
        let tuple = multi_result_tuple(self.space());
        let space = self.space().clone().set_tuple_id(tuple, id);
        crate::cow::make_mut(&mut self.core).space = space;
        self
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space {
        &self.core.domain_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.pieces.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.pieces.is_empty()
    }

    #[must_use]
    /// Whether all pairs of piece domains are provably disjoint.
    pub fn is_disjoint(&self) -> bool {
        domains_are_disjoint(self.core.pieces.iter().map(|piece| &piece.domain))
    }

    #[must_use]
    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, QPolynomialFold)> + '_ {
        self.core.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone(), piece.value.clone())
        })
    }

    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set, value: QPolynomialFold) -> Self {
        self.ctx().assert_same(domain.ctx());
        self.ctx().assert_same(value.ctx());
        if domain.is_empty() || value.is_empty() {
            return self;
        }
        assert_eq!(self.kind(), value.kind(), "fold-kind mismatch");
        assert_eq!(self.domain_space(), domain.space(), "piece domain mismatch");
        assert_eq!(
            self.domain_space(),
            value.domain_space(),
            "fold domain mismatch"
        );
        crate::cow::make_mut(&mut self.core)
            .pieces
            .push(PwQPolynomialFoldPieceCore { domain, value });
        self
    }

    fn fold_same_space_mut(&mut self, other: Self) {
        self.ctx().assert_same(other.ctx());
        assert_eq!(self.kind(), other.kind(), "fold-kind mismatch");
        assert_eq!(
            self.space(),
            other.space(),
            "piecewise fold spaces do not match"
        );
        let other = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = crate::cow::make_mut(&mut self.core);
        for piece in other.pieces {
            if let Some(position) = core
                .pieces
                .iter()
                .position(|existing| existing.domain.plain_is_equal(&piece.domain))
            {
                core.pieces[position].value.fold_same_space_mut(piece.value);
            } else {
                assert!(
                    core.pieces
                        .iter()
                        .all(|existing| existing.domain.is_plainly_disjoint(&piece.domain)),
                    "piecewise fold domains require intersection and subtraction"
                );
                core.pieces.push(piece);
            }
        }
    }

    fn involves_nan(&self) -> bool {
        self.core
            .pieces
            .iter()
            .any(|piece| piece.value.involves_nan())
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.kind == other.core.kind
            && self.space() == other.space()
            && pieces_plain_is_equal(
                self.core
                    .pieces
                    .iter()
                    .map(|piece| (&piece.domain, &piece.value)),
                other
                    .core
                    .pieces
                    .iter()
                    .map(|piece| (&piece.domain, &piece.value)),
                QPolynomialFold::plain_is_equal,
            )
    }
}

impl fmt::Debug for PwQPolynomialFold {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwQPolynomialFold")
            .field("kind", &self.core.kind)
            .field("space", &self.core.space)
            .field("piece_count", &self.core.pieces.len())
            .finish_non_exhaustive()
    }
}

#[derive(Clone)]
struct UnionPwQPolynomialInner {
    parameter_space: Space,
    entries: Vec<PwQPolynomial>,
    index: HashMap<TupleKey, usize>,
}

/// A quasi-polynomial over heterogeneous set spaces.
#[derive(Clone)]
pub struct UnionPwQPolynomial(Rc<UnionPwQPolynomialInner>);

impl UnionPwQPolynomial {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self(crate::cow::new(UnionPwQPolynomialInner {
            parameter_space,
            entries: Vec::new(),
            index: HashMap::new(),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space {
        &self.0.parameter_space
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.entries.is_empty()
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = PwQPolynomial> + '_ {
        self.0.entries.iter().cloned().inspect(|_| {
            crate::cow::record_iterator_item();
        })
    }

    fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.parameter_space(), model) {
            return self;
        }
        let parameter_space = self.parameter_space().align_params_to(model).0;
        let mut inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        inner.entries = inner
            .entries
            .into_iter()
            .map(|entry| entry.align_params_to(model))
            .collect();
        inner.index = inner
            .entries
            .iter()
            .enumerate()
            .map(|(position, entry)| (entry.domain_space().tuple_key(), position))
            .collect();
        inner.parameter_space = parameter_space;
        self.0 = crate::cow::new(inner);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter alignment is impossible or the union already contains an
    /// entry on the same domain space.
    pub fn add_piece(mut self, value: PwQPolynomial) -> Self {
        self.ctx().assert_same(value.ctx());
        if value.is_empty() {
            return self;
        }
        self = self.align_params_to(value.domain_space());
        let value = value.align_params_to(self.parameter_space());
        let key = value.domain_space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.0);
        match inner.index.entry(key) {
            std::collections::hash_map::Entry::Occupied(_) => {
                panic!("additional part must live on a separate domain space");
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(inner.entries.len());
                inner.entries.push(value);
            }
        }
        self
    }

    /// Compare corresponding entries after aligning the parameter spaces.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts or the parameter
    /// spaces cannot be aligned by identifier.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.len() != other.len() {
            return false;
        }
        let left = self.clone().align_params_to(other.parameter_space());
        let right = other.clone().align_params_to(left.parameter_space());
        indexed_entries_equal(
            &left.0.entries,
            &left.0.index,
            &right.0.entries,
            &right.0.index,
            PwQPolynomial::plain_is_equal,
        )
    }
}

impl std::ops::Add<PwQPolynomial> for UnionPwQPolynomial {
    type Output = Self;

    fn add(self, rhs: PwQPolynomial) -> Self::Output {
        Self::add_piece(self, rhs)
    }
}

impl fmt::Debug for UnionPwQPolynomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwQPolynomial")
            .field("parameter_space", &self.0.parameter_space)
            .field("entry_count", &self.0.entries.len())
            .finish()
    }
}

#[derive(Clone)]
struct UnionPwQPolynomialFoldInner {
    kind: FoldKind,
    parameter_space: Space,
    entries: Vec<PwQPolynomialFold>,
    index: HashMap<TupleKey, usize>,
}

/// A min/max quasi-polynomial fold over heterogeneous set spaces.
#[derive(Clone)]
pub struct UnionPwQPolynomialFold(Rc<UnionPwQPolynomialFoldInner>);

impl UnionPwQPolynomialFold {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(kind: FoldKind, parameter_space: Space) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self(crate::cow::new(UnionPwQPolynomialFoldInner {
            kind,
            parameter_space,
            entries: Vec::new(),
            index: HashMap::new(),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space {
        &self.0.parameter_space
    }

    #[must_use]
    pub fn kind(&self) -> FoldKind {
        self.0.kind
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.0.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.entries.is_empty()
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = PwQPolynomialFold> + '_ {
        self.0.entries.iter().cloned().inspect(|_| {
            crate::cow::record_iterator_item();
        })
    }

    fn align_params_to(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        if parameters_match(self.parameter_space(), model) {
            return self;
        }
        let parameter_space = self.parameter_space().align_params_to(model).0;
        let mut inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
        inner.entries = inner
            .entries
            .into_iter()
            .map(|entry| entry.align_params_to(model))
            .collect();
        inner.index = inner
            .entries
            .iter()
            .enumerate()
            .map(|(position, entry)| (entry.domain_space().tuple_key(), position))
            .collect();
        inner.parameter_space = parameter_space;
        self.0 = crate::cow::new(inner);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if fold kinds differ, parameter alignment is impossible, or distinct
    /// piece domains cannot be proven disjoint. Partial overlap requires set algebra.
    pub fn add_piece(mut self, value: PwQPolynomialFold) -> Self {
        self.ctx().assert_same(value.ctx());
        if value.is_empty() {
            return self;
        }
        assert_eq!(self.kind(), value.kind(), "fold-kind mismatch");
        self = self.align_params_to(value.domain_space());
        let value = value.align_params_to(self.parameter_space());
        let key = value.domain_space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.0);
        if let Some(&position) = inner.index.get(&key) {
            inner.entries[position].fold_same_space_mut(value);
            if inner.entries[position].is_empty() {
                remove_indexed_entry(&mut inner.entries, &mut inner.index, position, |entry| {
                    entry.domain_space().tuple_key()
                });
            }
        } else {
            inner.index.insert(key, inner.entries.len());
            inner.entries.push(value);
        }
        self
    }

    /// Compare corresponding entries after aligning the parameter spaces.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts or the parameter
    /// spaces cannot be aligned by identifier.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.len() != other.len() {
            return false;
        }
        let left = self.clone().align_params_to(other.parameter_space());
        let right = other.clone().align_params_to(left.parameter_space());
        indexed_entries_equal(
            &left.0.entries,
            &left.0.index,
            &right.0.entries,
            &right.0.index,
            PwQPolynomialFold::plain_is_equal,
        )
    }
}

impl std::ops::Add<PwQPolynomialFold> for UnionPwQPolynomialFold {
    type Output = Self;

    fn add(self, rhs: PwQPolynomialFold) -> Self::Output {
        Self::add_piece(self, rhs)
    }
}

impl fmt::Debug for UnionPwQPolynomialFold {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwQPolynomialFold")
            .field("kind", &self.0.kind)
            .field("parameter_space", &self.0.parameter_space)
            .field("entry_count", &self.0.entries.len())
            .finish()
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
    use crate::{BasicSet, Constraint, SpaceTuple};
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn set_space(ctx: &Context, dimensions: usize) -> SetSpace {
        SetSpace::try_from_space(ctx.set_space(0, dimensions)).expect("set space")
    }
    fn piecewise_polynomial(space: Space, constant: i64) -> PwQPolynomial {
        let value = space.ctx().val(constant);
        let polynomial = QPolynomial::constant(LocalSpace::from(space.clone()), value);
        let checked = SetSpace::try_from_space(space).expect("set space");
        let domain = Set::universe(checked.clone());
        PwQPolynomial::empty(checked).add_piece(domain, polynomial)
    }

    fn piecewise_fold(space: Space, constant: i64) -> PwQPolynomialFold {
        let value = space.ctx().val(constant);
        let polynomial = QPolynomial::constant(LocalSpace::from(space.clone()), value);
        let checked = SetSpace::try_from_space(space).expect("set space");
        let domain = Set::universe(checked.clone());
        let fold = QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(polynomial);
        PwQPolynomialFold::empty(FoldKind::Max, checked).add_piece(domain, fold)
    }

    fn singleton_domain(ctx: &Context, space: Space, point: i64) -> Set {
        let local = LocalSpace::from(space);
        let equality = Constraint::equality(local.clone(), ctx.int_vec([-point, 1]));
        Set::from_basic_set(BasicSet::from_constraints(local, vec![equality]))
    }

    fn piecewise_polynomial_on_point(
        ctx: &Context,
        space: Space,
        point: i64,
        constant: i64,
    ) -> PwQPolynomial {
        let domain = singleton_domain(ctx, space.clone(), point);
        let polynomial = QPolynomial::constant(LocalSpace::from(space.clone()), ctx.val(constant));
        PwQPolynomial::empty(SetSpace::try_from_space(space).expect("set space"))
            .add_piece(domain, polynomial)
    }

    #[test]
    fn recursive_polynomials_and_terms_are_reconstructable() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 2));
            let constant = QPolynomial::constant(local.clone(), ctx.val_fraction(3, 2));
            assert_eq!(constant.node_kind(), QPolynomialNodeKind::Constant);
            assert_eq!(constant.constant_value(), Some(ctx.val_fraction(3, 2)));
            assert_eq!(constant.variable_position(), None);
            assert_eq!(constant.coefficient_count(), 0);

            let variable = QPolynomial::variable(local.clone(), 0);
            assert_eq!(variable.node_kind(), QPolynomialNodeKind::Polynomial);
            assert_eq!(variable.variable_position(), Some(0));
            assert_eq!(variable.coefficient_count(), 2);
            assert_eq!(variable.coefficient(0).constant_value(), Some(ctx.val(0)));
            assert_eq!(variable.coefficient(1).constant_value(), Some(ctx.val(1)));

            let zero = QPolynomial::constant(local.clone(), ctx.val(0));
            assert!(zero.is_zero());

            let recursive = QPolynomial::from_coefficients(
                local.clone(),
                1,
                vec![constant.clone(), variable.clone()],
            );
            assert_eq!(recursive.variable_position(), Some(1));
            assert!(recursive.coefficient(0).plain_is_equal(&constant));
            assert!(recursive.coefficient(1).plain_is_equal(&variable));

            let term = Term::new(local.clone(), ctx.val_fraction(-5, 7), vec![2, 3]);
            assert_eq!(term.coefficient(), ctx.val_fraction(-5, 7));
            assert_eq!(term.exponents(), &[2, 3]);
            assert!(term.clone().plain_is_equal(&term));

            assert_panics(|| {
                let _ = Term::new(local.clone(), ctx.val(1), vec![1]);
            });
            let nan = QPolynomial::constant(local.clone(), ctx.val_nan());
            let infinity = QPolynomial::constant(local.clone(), ctx.val_infty());
            let negative_infinity = QPolynomial::constant(local, ctx.val_neg_infty());
            assert!(nan.is_nan());
            assert!(!nan.plain_is_equal(&nan));
            assert!(infinity.is_infinite());
            assert!(negative_infinity.is_negative_infinite());

            assert_panics(|| {
                let map_local = LocalSpace::from(ctx.map_space(0, 1, 1));
                let _ = QPolynomial::constant(map_local, ctx.val(0));
            });
        });
    }

    #[test]
    fn polynomial_coefficient_extraction_shares_subtrees() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 3));
            let coefficient = QPolynomial::from_coefficients(
                local.clone(),
                1,
                vec![
                    QPolynomial::constant(local.clone(), ctx.val_fraction(7, 3)),
                    QPolynomial::variable(local.clone(), 0),
                ],
            );
            let parent = QPolynomial::from_coefficients(
                local,
                2,
                vec![coefficient.clone(), coefficient.clone()],
            );
            crate::storage::reset_int_clones();
            let extracted = parent.coefficient(1);
            assert_eq!(crate::storage::int_clones(), 0);
            assert!(Rc::ptr_eq(&extracted.core.node, &coefficient.core.node));
            assert!(Rc::ptr_eq(
                &parent.coefficient(0).core.node,
                &extracted.core.node
            ));
            assert!(extracted.plain_is_equal(&coefficient));
        });
    }

    #[test]
    fn nonfinite_polynomial_constants_remain_root_constants_after_alignment() {
        Context::with(|ctx| {
            let original = ctx
                .set_space(2, 1)
                .set_dim_name(crate::SpaceDim::Param, 0, "a")
                .set_dim_name(crate::SpaceDim::Param, 1, "b");
            let model = ctx
                .params_space(2)
                .set_dim_name(crate::SpaceDim::Param, 0, "b")
                .set_dim_name(crate::SpaceDim::Param, 1, "a");
            let local = LocalSpace::from(original);
            let finite = QPolynomial::constant(local.clone(), ctx.val(1));
            for value in [ctx.val_nan(), ctx.val_infty(), ctx.val_neg_infty()] {
                let root = QPolynomial::constant(local.clone(), value.clone());
                for coefficients in [
                    vec![root.clone(), finite.clone()],
                    vec![finite.clone(), root.clone()],
                ] {
                    assert!(
                        catch_unwind(AssertUnwindSafe(|| QPolynomial::from_coefficients(
                            local.clone(),
                            2,
                            coefficients
                        )))
                        .is_err()
                    );
                }
                let mut aligned = root.clone();
                aligned.align_params_to_mut(&model);
                assert!(Rc::ptr_eq(&root.core.node, &aligned.core.node));
                assert_eq!(aligned.node_kind(), QPolynomialNodeKind::Constant);
                assert_eq!(aligned.coefficient_count(), 0);
                assert_eq!(aligned.is_nan(), value.is_nan());
                assert_eq!(aligned.is_infinite(), value.is_pos_infinity());
                assert_eq!(aligned.is_negative_infinite(), value.is_neg_infinity());
                assert_eq!(
                    aligned
                        .local_space()
                        .space()
                        .dim_name(crate::SpaceDim::Param, 0),
                    Some("b")
                );
            }
        });
    }

    #[test]
    fn fold_equality_sorts_elements_and_preserves_duplicates() {
        Context::with(|ctx| {
            let space = set_space(&ctx, 1);
            let local = LocalSpace::from(space.as_space().clone());
            let one = QPolynomial::constant(local.clone(), ctx.val(1));
            let variable = QPolynomial::variable(local.clone(), 0);
            let div_two =
                QPolynomial::variable(local.clone().add_division(2, ctx.int_vec([0, 1])), 1);
            let div_three = QPolynomial::variable(local.add_division(3, ctx.int_vec([0, 1])), 1);
            let left = QPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(one.clone())
                .add_piece(variable.clone())
                .add_piece(div_two.clone())
                .add_piece(div_three.clone())
                .add_piece(one.clone());
            let right = QPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(div_three)
                .add_piece(one.clone())
                .add_piece(div_two.clone())
                .add_piece(one)
                .add_piece(variable);
            assert!(left.plain_is_equal(&right));
            let changed = right.clone().add_piece(div_two);
            assert!(!left.plain_is_equal(&changed));
        });
    }

    #[test]
    fn nan_fold_is_a_single_absorbing_element() {
        Context::with(|ctx| {
            let space = set_space(&ctx, 1);
            let local = LocalSpace::from(space.as_space().clone());
            let finite = QPolynomial::variable(local.clone(), 0);
            let nan = QPolynomial::constant(local, ctx.val_nan());
            let finite_fold =
                QPolynomialFold::empty(FoldKind::Max, space.clone()).add_piece(finite.clone());
            let nan_fold = finite_fold.clone().add_piece(nan.clone()).add_piece(finite);
            assert_eq!(finite_fold.len(), 1);
            assert!(!finite_fold.involves_nan());
            assert_eq!(nan_fold.len(), 1);
            assert!(nan_fold.iter().next().unwrap().is_nan());
            assert!(!nan_fold.plain_is_equal(&nan_fold));
            let mut merged = finite_fold.clone();
            merged.fold_same_space_mut(nan_fold.clone());
            assert_eq!(merged.len(), 1);
            assert!(merged.involves_nan());
            merged.fold_same_space_mut(finite_fold);
            assert_eq!(merged.len(), 1);
            assert!(merged.iter().next().unwrap().is_nan());
        });
    }

    #[test]
    fn polynomial_folds_piecewise_forms_and_unions_retain_semantic_state() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let value = QPolynomial::variable(local.clone(), 0);
            let fold = QPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1))
                .add_piece(value.clone())
                .add_piece(QPolynomial::constant(local.clone(), ctx.val(4)));
            assert_eq!(fold.kind(), FoldKind::Max);
            assert_eq!(fold.len(), 2);
            assert!(
                fold.iter()
                    .next()
                    .expect("first fold polynomial")
                    .plain_is_equal(&value)
            );

            let positive = BasicSet::from_constraints(
                local.clone(),
                vec![Constraint::inequality(local.clone(), ctx.int_vec([0, 1]))],
            );
            let domain = Set::from_basic_set(positive);
            let piecewise =
                PwQPolynomial::empty(set_space(&ctx, 1)).add_piece(domain.clone(), value);
            assert_eq!(piecewise.len(), 1);
            assert!(piecewise.is_disjoint());
            assert_eq!(piecewise.pieces().count(), 1);
            assert!(piecewise.clone().plain_is_equal(&piecewise));

            let piecewise_fold =
                PwQPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1)).add_piece(domain, fold);
            assert_eq!(piecewise_fold.kind(), FoldKind::Max);
            assert!(piecewise_fold.is_disjoint());
            assert!(piecewise_fold.clone().plain_is_equal(&piecewise_fold));

            assert_panics(|| {
                let _ = UnionPwQPolynomial::empty(ctx.params_space(1)).add_piece(piecewise.clone());
            });

            let union = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise);
            assert_eq!(union.len(), 1);
            assert_eq!(union.entries().count(), 1);
            assert!(union.clone().plain_is_equal(&union));

            let union_fold = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold);
            assert_eq!(union_fold.kind(), FoldKind::Max);
            assert_eq!(union_fold.entries().count(), 1);
            assert!(union_fold.clone().plain_is_equal(&union_fold));
        });
    }
    #[test]
    fn piecewise_polynomial_normalization_matches_c_fixture() {
        let fixture = include_str!("../tests/fixtures/piecewise_semantics.txt");
        Context::with(|ctx| {
            let runtime = ctx.set_space(0, 1);
            let space = SetSpace::try_from_space(runtime.clone()).unwrap();
            let p0 = singleton_domain(&ctx, runtime.clone(), 0);
            let p2 = singleton_domain(&ctx, runtime.clone(), 2);
            let merged = p0.clone().append_same_space(p2.clone());
            let local = LocalSpace::from(runtime);
            let value = QPolynomial::constant(local.clone(), ctx.val(3));
            let split = PwQPolynomial::empty(space.clone())
                .add_piece(p0.clone(), value.clone())
                .add_piece(p2.clone(), value.clone());
            let reverse = PwQPolynomial::empty(space.clone())
                .add_piece(p2.clone(), value.clone())
                .add_piece(p0.clone(), value.clone());
            let combined =
                PwQPolynomial::empty(space.clone()).add_piece(merged.clone(), value.clone());
            let skipped = PwQPolynomial::empty(space.clone())
                .add_piece(Set::empty(space.clone()), value.clone());
            let zero = PwQPolynomial::empty(space.clone()).add_piece(
                Set::universe(space.clone()),
                QPolynomial::constant(local, ctx.val(0)),
            );
            assert!(split.is_disjoint());
            assert_eq!(split.len(), 2);
            assert_eq!(combined.len(), 1);
            assert_eq!(
                format!(
                    "POLY|{},{},{},{}",
                    u8::from(split.plain_is_equal(&reverse)),
                    u8::from(split.plain_is_equal(&combined)),
                    skipped.len(),
                    zero.len()
                ),
                fixture.lines().nth(2).unwrap(),
            );

            let fold = QPolynomialFold::empty(FoldKind::Max, space.clone()).add_piece(value);
            let split = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(p0.clone(), fold.clone())
                .add_piece(p2.clone(), fold.clone());
            let reverse = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(p2, fold.clone())
                .add_piece(p0, fold.clone());
            let combined = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(merged, fold.clone());
            let skipped = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(Set::empty(space.clone()), fold);
            let empty_value = PwQPolynomialFold::empty(FoldKind::Max, space.clone()).add_piece(
                Set::universe(space.clone()),
                QPolynomialFold::empty(FoldKind::Max, space),
            );
            assert!(split.is_disjoint());
            assert_eq!(
                format!(
                    "FOLD|{},{},{},{}",
                    u8::from(split.plain_is_equal(&reverse)),
                    u8::from(split.plain_is_equal(&combined)),
                    skipped.len(),
                    empty_value.len()
                ),
                fixture.lines().nth(3).unwrap(),
            );
        });
    }

    #[test]
    fn owned_polynomial_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let values = (0..3)
                .map(|value| QPolynomial::constant(local.clone(), ctx.val(value)))
                .collect::<Vec<_>>();
            let fold = QPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1))
                .add_piece(values[0].clone())
                .add_piece(values[1].clone())
                .add_piece(values[2].clone());

            reset_iterator_items();
            let mut elements = fold.iter();
            assert_eq!(iterator_items(), 0);
            assert_eq!(elements.len(), 3);
            assert_eq!(
                elements
                    .next()
                    .expect("first fold element")
                    .constant_value(),
                Some(ctx.val(0))
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(elements.count(), 2);
            assert_eq!(iterator_items(), 3);

            let domain = Set::universe(set_space(&ctx, 1));
            let piecewise = PwQPolynomial::empty(set_space(&ctx, 1))
                .add_piece(domain.clone(), values[0].clone())
                .add_piece(domain.clone(), values[1].clone())
                .add_piece(domain.clone(), values[2].clone());

            reset_iterator_items();
            let mut pieces = piecewise.pieces();
            assert_eq!(iterator_items(), 0);
            assert_eq!(pieces.len(), 2);
            assert_eq!(
                pieces
                    .next()
                    .expect("first polynomial piece")
                    .1
                    .constant_value(),
                Some(ctx.val(1))
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(pieces.count(), 1);
            assert_eq!(iterator_items(), 2);

            let piecewise_fold = PwQPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1))
                .add_piece(domain.clone(), fold.clone())
                .add_piece(domain.clone(), fold.clone())
                .add_piece(domain, fold);

            reset_iterator_items();
            let mut fold_pieces = piecewise_fold.pieces();
            assert_eq!(iterator_items(), 0);
            assert_eq!(fold_pieces.len(), 3);
            assert_eq!(fold_pieces.next().expect("first fold piece").1.len(), 3);
            assert_eq!(iterator_items(), 1);
            assert_eq!(fold_pieces.count(), 2);
            assert_eq!(iterator_items(), 3);

            reset_iterator_items();
            assert!(piecewise.clone().plain_is_equal(&piecewise));
            assert!(piecewise_fold.clone().plain_is_equal(&piecewise_fold));
            assert_eq!(iterator_items(), 0);
        });
    }

    #[test]
    fn owned_polynomial_union_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let make_union_values = |name, constant| {
                let runtime = ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, name);
                let typed = SetSpace::try_from_space(runtime.clone()).expect("set space");
                let polynomial =
                    QPolynomial::constant(LocalSpace::from(runtime), ctx.val(constant));
                let domain = Set::universe(typed.clone());
                let piecewise = PwQPolynomial::empty(typed.clone())
                    .add_piece(domain.clone(), polynomial.clone());
                let fold =
                    QPolynomialFold::empty(FoldKind::Max, typed.clone()).add_piece(polynomial);
                let piecewise_fold =
                    PwQPolynomialFold::empty(FoldKind::Max, typed).add_piece(domain, fold);
                (piecewise, piecewise_fold)
            };
            let mut union_polynomials = UnionPwQPolynomial::empty(ctx.params_space(0));
            let mut union_folds = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0));
            for (name, constant) in [("A", 1), ("B", 2), ("C", 3)] {
                let (polynomial, fold) = make_union_values(name, constant);
                union_polynomials = union_polynomials.add_piece(polynomial);
                union_folds = union_folds.add_piece(fold);
            }

            reset_iterator_items();
            let mut union_polynomial_entries = union_polynomials.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(union_polynomial_entries.len(), 3);
            assert_eq!(
                union_polynomial_entries
                    .next()
                    .expect("first union polynomial")
                    .len(),
                1
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(union_polynomial_entries.count(), 2);
            assert_eq!(iterator_items(), 3);

            reset_iterator_items();
            let mut union_fold_entries = union_folds.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(union_fold_entries.len(), 3);
            assert_eq!(
                union_fold_entries.next().expect("first union fold").len(),
                1
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(union_fold_entries.count(), 2);
            assert_eq!(iterator_items(), 3);

            reset_iterator_items();
            assert!(union_polynomials.clone().plain_is_equal(&union_polynomials));
            assert!(union_folds.clone().plain_is_equal(&union_folds));
            assert_eq!(iterator_items(), 0);
        });
    }

    #[test]
    fn polynomial_union_equality_ignores_entry_order_and_aligns_parameters() {
        Context::with(|ctx| {
            let space = |names: [&str; 2], name: &str| {
                ctx.set_space(2, 1)
                    .set_dim_name(crate::SpaceDim::Param, 0, names[0])
                    .set_dim_name(crate::SpaceDim::Param, 1, names[1])
                    .set_tuple_name(SpaceTuple::Set, name)
            };
            let left = UnionPwQPolynomial::empty(ctx.params_space(0))
                .add_piece(piecewise_polynomial(space(["p", "q"], "A"), 3))
                .add_piece(piecewise_polynomial(space(["p", "q"], "B"), 5));
            let right = UnionPwQPolynomial::empty(ctx.params_space(0))
                .add_piece(piecewise_polynomial(space(["q", "p"], "B"), 5))
                .add_piece(piecewise_polynomial(space(["q", "p"], "A"), 3));
            assert!(left.plain_is_equal(&right));
            assert!(right.plain_is_equal(&left));
            let left = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold(space(["p", "q"], "A"), 3))
                .add_piece(piecewise_fold(space(["p", "q"], "B"), 5));
            let right = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold(space(["q", "p"], "B"), 5))
                .add_piece(piecewise_fold(space(["q", "p"], "A"), 3));
            assert!(left.plain_is_equal(&right));
            assert!(right.plain_is_equal(&left));
        });
    }

    #[test]
    fn polynomial_union_same_key_insertion_uses_family_merge_policy() {
        Context::with(|ctx| {
            let runtime = ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "S");
            let polynomial_union = UnionPwQPolynomial::empty(ctx.params_space(0))
                .add_piece(piecewise_polynomial_on_point(&ctx, runtime.clone(), 0, 3));
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    polynomial_union
                        .clone()
                        .add_piece(piecewise_polynomial_on_point(&ctx, runtime.clone(), 1, 5))
                }))
                .is_err()
            );
            assert_eq!(polynomial_union.len(), 1);

            assert_panics(|| {
                let _ = UnionPwQPolynomial::empty(ctx.params_space(0))
                    .add_piece(piecewise_polynomial(runtime.clone(), 3))
                    .add_piece(piecewise_polynomial(runtime.clone(), 5));
            });

            let checked = SetSpace::try_from_space(runtime.clone()).expect("set space");
            let domain = Set::universe(checked.clone());
            let make_fold = |constant| {
                let polynomial =
                    QPolynomial::constant(LocalSpace::from(runtime.clone()), ctx.val(constant));
                let fold =
                    QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(polynomial);
                PwQPolynomialFold::empty(FoldKind::Max, checked.clone())
                    .add_piece(domain.clone(), fold)
            };
            let fold_union = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(make_fold(3))
                .add_piece(make_fold(5));
            assert_eq!(fold_union.len(), 1);
            let merged_fold = fold_union.entries().next().expect("merged fold entry");
            assert_eq!(merged_fold.len(), 1);
            assert_eq!(
                merged_fold
                    .pieces()
                    .next()
                    .expect("merged fold piece")
                    .1
                    .len(),
                2
            );
        });
    }

    #[test]
    fn polynomial_union_hash_indexes_are_linear_and_collision_safe() {
        Context::with(|ctx| {
            const COUNT: usize = 256;
            let polynomials = (0..COUNT)
                .map(|position| {
                    piecewise_polynomial(
                        ctx.set_space(0, 1).set_tuple_id(
                            SpaceTuple::Set,
                            ctx.id(format!("polynomial-{position}")),
                        ),
                        1,
                    )
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union = polynomials.into_iter().fold(
                UnionPwQPolynomial::empty(ctx.params_space(0)),
                UnionPwQPolynomial::add_piece,
            );
            assert_eq!(union.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "polynomial union lookup cost was hashes={hashes}, equalities={equalities}"
            );

            let folds = (0..COUNT)
                .map(|position| {
                    piecewise_fold(
                        ctx.set_space(0, 1)
                            .set_tuple_id(SpaceTuple::Set, ctx.id(format!("fold-{position}"))),
                        1,
                    )
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union_fold = folds.into_iter().fold(
                UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0)),
                UnionPwQPolynomialFold::add_piece,
            );
            assert_eq!(union_fold.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "polynomial fold union lookup cost was hashes={hashes}, equalities={equalities}"
            );

            with_forced_tuple_key_collisions(|| {
                let first = piecewise_polynomial(
                    ctx.set_space(0, 1)
                        .set_tuple_id(SpaceTuple::Set, ctx.id("collision-a")),
                    1,
                );
                let second = piecewise_polynomial(
                    ctx.set_space(0, 2)
                        .set_tuple_id(SpaceTuple::Set, ctx.id("collision-b")),
                    2,
                );
                let collision_union = UnionPwQPolynomial::empty(ctx.params_space(0))
                    .add_piece(first)
                    .add_piece(second);
                assert_eq!(collision_union.len(), 2);

                let first_fold = piecewise_fold(
                    ctx.set_space(0, 1)
                        .set_tuple_id(SpaceTuple::Set, ctx.id("fold-collision-a")),
                    1,
                );
                let second_fold = piecewise_fold(
                    ctx.set_space(0, 2)
                        .set_tuple_id(SpaceTuple::Set, ctx.id("fold-collision-b")),
                    2,
                );
                let collision_fold =
                    UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                        .add_piece(first_fold)
                        .add_piece(second_fold);
                assert_eq!(collision_fold.len(), 2);
            });
        });
    }

    #[test]
    fn polynomial_union_empty_insertion_is_cow_neutral() {
        Context::with(|ctx| {
            let witness = ctx
                .params_space(1)
                .set_dim_id(crate::SpaceDim::Param, 0, ctx.id("p"));
            let empty = PwQPolynomial::empty(
                SetSpace::try_from_space(ctx.set_space(2, 1)).expect("set space"),
            );
            let union = UnionPwQPolynomial::empty(witness.clone());
            let sibling = union.clone();
            reset_outer_allocations();
            let unchanged = union.add_piece(empty);
            assert_eq!(outer_allocations(), 0);
            assert!(unchanged.plain_is_equal(&sibling));

            let empty_wrong_kind = PwQPolynomialFold::empty(
                FoldKind::Min,
                SetSpace::try_from_space(ctx.set_space(2, 1)).expect("set space"),
            );
            let fold_union = UnionPwQPolynomialFold::empty(FoldKind::Max, witness);
            let fold_sibling = fold_union.clone();
            reset_outer_allocations();
            let fold_unchanged = fold_union.add_piece(empty_wrong_kind);
            assert_eq!(outer_allocations(), 0);
            assert!(fold_unchanged.plain_is_equal(&fold_sibling));

            let first = piecewise_polynomial(
                ctx.set_space(0, 1)
                    .set_tuple_id(SpaceTuple::Set, ctx.id("first")),
                1,
            );
            let second = piecewise_polynomial(
                ctx.set_space(0, 1)
                    .set_tuple_id(SpaceTuple::Set, ctx.id("second")),
                2,
            );
            let shared = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(first);
            let preserved = shared.clone();
            reset_outer_allocations();
            let changed = shared.add_piece(second);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(preserved.len(), 1);
            assert_eq!(changed.len(), 2);
        });
    }

    #[test]
    fn polynomial_union_alignment_reorders_recursive_variables() {
        Context::with(|ctx| {
            let p = ctx.id("p");
            let q = ctx.id("q");
            let tuple = ctx.id("S");
            let witness = ctx
                .params_space(1)
                .set_dim_id(crate::SpaceDim::Param, 0, p.clone());
            let source = ctx
                .set_space(2, 1)
                .set_dim_id(crate::SpaceDim::Param, 0, q.clone())
                .set_dim_id(crate::SpaceDim::Param, 1, p.clone())
                .set_tuple_id(SpaceTuple::Set, tuple);
            let local = LocalSpace::from(source.clone());
            let zero = QPolynomial::constant(local.clone(), ctx.val(0));
            let q_variable = QPolynomial::variable(local.clone(), 0);
            let product = QPolynomial::from_coefficients(local, 1, vec![zero, q_variable]);
            let checked = SetSpace::try_from_space(source).expect("set-shaped polynomial domain");
            let domain = Set::universe(checked.clone());
            let piecewise =
                PwQPolynomial::empty(checked.clone()).add_piece(domain.clone(), product.clone());
            let union = UnionPwQPolynomial::empty(witness.clone()).add_piece(piecewise);
            let aligned_piecewise = union.entries().next().expect("aligned polynomial entry");
            let (_, aligned) = aligned_piecewise
                .pieces()
                .next()
                .expect("aligned polynomial piece");
            assert_eq!(aligned.variable_position(), Some(1));
            assert_eq!(aligned.coefficient(1).variable_position(), Some(0));
            assert_eq!(aligned.coefficient(0).constant_value(), Some(ctx.val(0)));
            assert_eq!(
                union.parameter_space().dim_id(crate::SpaceDim::Param, 0),
                Some(&q)
            );
            assert_eq!(
                union.parameter_space().dim_id(crate::SpaceDim::Param, 1),
                Some(&p)
            );

            let fold = QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(product);
            let piecewise_fold =
                PwQPolynomialFold::empty(FoldKind::Max, checked).add_piece(domain, fold);
            let fold_union =
                UnionPwQPolynomialFold::empty(FoldKind::Max, witness).add_piece(piecewise_fold);
            let aligned_piecewise = fold_union.entries().next().expect("aligned fold entry");
            let (_, aligned_fold) = aligned_piecewise
                .pieces()
                .next()
                .expect("aligned fold piece");
            let aligned_fold_polynomial = aligned_fold
                .iter()
                .next()
                .expect("aligned folded polynomial");
            assert_eq!(aligned_fold_polynomial.variable_position(), Some(1));
            assert_eq!(
                aligned_fold_polynomial.coefficient(1).variable_position(),
                Some(0)
            );
        });
    }

    #[test]
    fn nan_bearing_polynomial_union_alias_equality_matches_c() {
        Context::with(|ctx| {
            let checked = set_space(&ctx, 1);
            let runtime = checked.as_space().clone();
            let domain = Set::universe(checked.clone());
            let nan = QPolynomial::constant(LocalSpace::from(runtime.clone()), ctx.val_nan());
            let fold =
                QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(nan.clone());
            let piecewise =
                PwQPolynomial::empty(checked.clone()).add_piece(domain.clone(), nan.clone());
            let piecewise_fold =
                PwQPolynomialFold::empty(FoldKind::Max, checked).add_piece(domain, fold.clone());
            let union = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise.clone());
            let fold_union = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold.clone());

            assert!(!nan.plain_is_equal(&nan.clone()));
            assert!(!fold.plain_is_equal(&fold.clone()));
            assert!(!piecewise.plain_is_equal(&piecewise.clone()));
            assert!(!piecewise_fold.plain_is_equal(&piecewise_fold.clone()));
            assert!(union.plain_is_equal(&union.clone()));
            assert!(fold_union.plain_is_equal(&fold_union.clone()));
            assert!(!union.plain_is_equal(
                &UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise)
            ));
            assert!(
                !fold_union.plain_is_equal(
                    &UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                        .add_piece(piecewise_fold)
                )
            );

            let equal_left = QPolynomial::constant(LocalSpace::from(runtime.clone()), ctx.val(7));
            let equal_right = QPolynomial::constant(LocalSpace::from(runtime), ctx.val(7));
            assert!(equal_left.plain_is_equal(&equal_right));
        });
    }
}
