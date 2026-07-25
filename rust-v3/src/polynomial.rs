use crate::aff::parameters_match;
use crate::space::TupleKey;
use crate::storage::Int;
use crate::val::ValOwned;
use crate::{Context, Dyn, LocalSpace, Set, SetSpace, Space, SpaceTuple, TupleSpec, Val};
use core::fmt;
use core::marker::PhantomData;
use std::collections::HashMap;

use std::rc::Rc;

#[derive(Clone, Debug, Eq, PartialEq)]
struct RationalCoeff {
    numerator: Int,
    denominator: Int,
}

impl RationalCoeff {
    fn from_val(value: Val<'_>) -> Self {
        let ValOwned::Finite(numerator, denominator) = value.into_owned() else {
            panic!("polynomial coefficients must be finite rationals");
        };
        Self {
            numerator: Int(numerator),
            denominator: Int(denominator),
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
    fn from_val(value: Val<'_>) -> Self {
        match value.into_owned() {
            ValOwned::Finite(numerator, denominator) => Self::Finite(RationalCoeff {
                numerator: Int(numerator),
                denominator: Int(denominator),
            }),
            ValOwned::PosInfinity => Self::PosInfinity,
            ValOwned::NegInfinity => Self::NegInfinity,
            ValOwned::NaN => Self::NaN,
        }
    }

    fn to_val<'id>(&self, ctx: &Context<'id>) -> Val<'id> {
        match self {
            Self::Finite(value) => {
                Val::from_integers(ctx, value.numerator.0.clone(), value.denominator.0.clone())
            }
            Self::PosInfinity => ctx.val_infty(),
            Self::NegInfinity => ctx.val_neg_infty(),
            Self::NaN => ctx.val_nan(),
        }
    }

    fn is_zero(&self) -> bool {
        matches!(self, Self::Finite(value) if value.numerator.is_zero())
    }

    #[cfg(test)]
    fn is_finite(&self) -> bool {
        matches!(self, Self::Finite(_))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PolynomialNode {
    Constant(PolynomialCoeff),
    Polynomial {
        variable: usize,
        coefficients: Vec<PolynomialNode>,
    },
}

/// The recursive node kind of a quasi-polynomial.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum QPolynomialNodeKind {
    Constant,
    Polynomial,
}

#[derive(Clone, Debug)]
struct QPolynomialInner<'id> {
    local_space: LocalSpace<'id>,
    node: PolynomialNode,
}

/// An exact recursive quasi-polynomial over a set-shaped local space.
pub struct QPolynomial<'id, D = Dyn> {
    core: Rc<QPolynomialInner<'id>>,
    marker: PhantomData<fn() -> D>,
}

impl<'id, D> Clone for QPolynomial<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec> QPolynomial<'id, D> {
    #[must_use]
    #[track_caller]
    pub fn constant(local_space: LocalSpace<'id>, value: Val<'id>) -> Self {
        validate_domain::<D>(&local_space);
        Self {
            core: crate::cow::new(QPolynomialInner {
                local_space,
                node: PolynomialNode::Constant(PolynomialCoeff::from_val(value)),
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the local space is not a compatible set domain or `position` is outside its variables.
    pub fn variable(local_space: LocalSpace<'id>, position: usize) -> Self {
        validate_domain::<D>(&local_space);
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
                node: PolynomialNode::Polynomial {
                    variable: position,
                    coefficients: vec![
                        PolynomialNode::Constant(zero),
                        PolynomialNode::Constant(one),
                    ],
                },
            }),
            marker: PhantomData,
        }
    }

    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn from_coefficients(
        local_space: LocalSpace<'id>,
        variable: usize,
        coefficients: Vec<Self>,
    ) -> Self {
        validate_domain::<D>(&local_space);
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
            coefficients
                .iter()
                .all(|coefficient| node_is_finite(&coefficient.core.node)),
            "recursive polynomial coefficients must be finite"
        );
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
                node: PolynomialNode::Polynomial {
                    variable,
                    coefficients: coefficients
                        .into_iter()
                        .map(|coefficient| coefficient.core.node.clone())
                        .collect(),
                },
            }),
            marker: PhantomData,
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
    pub fn node_kind(&self) -> QPolynomialNodeKind {
        match &self.core.node {
            PolynomialNode::Constant(_) => QPolynomialNodeKind::Constant,
            PolynomialNode::Polynomial { .. } => QPolynomialNodeKind::Polynomial,
        }
    }

    #[must_use]
    pub fn constant_value(&self) -> Option<Val<'id>> {
        let PolynomialNode::Constant(value) = &self.core.node else {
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
        node_involves_nan(&self.core.node)
    }

    #[must_use]
    pub fn is_infinite(&self) -> bool {
        matches!(
            self.core.node,
            PolynomialNode::Constant(PolynomialCoeff::PosInfinity)
        )
    }

    #[must_use]
    pub fn is_negative_infinite(&self) -> bool {
        matches!(
            self.core.node,
            PolynomialNode::Constant(PolynomialCoeff::NegInfinity)
        )
    }

    #[must_use]
    pub fn variable_position(&self) -> Option<usize> {
        match &self.core.node {
            PolynomialNode::Constant(_) => None,
            PolynomialNode::Polynomial { variable, .. } => Some(*variable),
        }
    }

    #[must_use]
    pub fn coefficient_count(&self) -> usize {
        match &self.core.node {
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
        let PolynomialNode::Polynomial { coefficients, .. } = &self.core.node else {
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
            marker: PhantomData,
        }
    }

    fn align_params_to_mut(&mut self, model: &Space<'id>) {
        if parameters_match(self.local_space().space(), model) {
            return;
        }
        let source_parameters = self.local_space().space().n_param();
        let core = crate::cow::make_mut(&mut self.core);
        let reordering = core.local_space.align_params_to_mut(model);
        core.node = realign_polynomial_node(&core.node, source_parameters, &reordering);
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.is_nan() || other.is_nan() {
            return false;
        }
        Rc::ptr_eq(&self.core, &other.core)
            || (self.local_space().plain_is_equal(other.local_space())
                && self.core.node == other.core.node)
    }

    #[must_use]
    pub fn erase(self) -> QPolynomial<'id, Dyn> {
        self.retype()
    }
    pub(crate) fn retype<T>(self) -> QPolynomial<'id, T> {
        QPolynomial {
            core: self.core,
            marker: PhantomData,
        }
    }

    /// # Errors
    ///
    /// Returns `self` when its runtime set tuple does not match `T`.
    pub fn try_refine<T: TupleSpec>(self) -> Result<QPolynomial<'id, T>, Self> {
        if T::matches(self.local_space().space(), SpaceTuple::Set) {
            Ok(QPolynomial {
                core: self.core,
                marker: PhantomData,
            })
        } else {
            Err(self)
        }
    }
}

#[derive(Clone)]
struct PolynomialMonomial {
    powers: Vec<(usize, u32)>,
    coefficient: PolynomialCoeff,
}

fn realign_polynomial_node(
    node: &PolynomialNode,
    source_parameters: usize,
    reordering: &crate::space::Reordering,
) -> PolynomialNode {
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
        PolynomialNode::Constant(coefficient) => {
            if !coefficient.is_zero() {
                monomials.push(PolynomialMonomial {
                    powers: powers.clone(),
                    coefficient: coefficient.clone(),
                });
            }
        }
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

fn build_polynomial_node(monomials: Vec<PolynomialMonomial>) -> PolynomialNode {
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
        return PolynomialNode::Constant(
            monomials
                .into_iter()
                .next()
                .expect("nonempty monomial list")
                .coefficient,
        );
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
    PolynomialNode::Polynomial {
        variable,
        coefficients: groups.into_iter().map(build_polynomial_node).collect(),
    }
}

fn zero_polynomial_node() -> PolynomialNode {
    PolynomialNode::Constant(PolynomialCoeff::Finite(RationalCoeff {
        numerator: Int::zero(),
        denominator: Int::one(),
    }))
}

fn node_is_zero(node: &PolynomialNode) -> bool {
    matches!(node, PolynomialNode::Constant(value) if value.is_zero())
}

#[cfg(test)]
fn node_is_finite(node: &PolynomialNode) -> bool {
    match node {
        PolynomialNode::Constant(value) => value.is_finite(),
        PolynomialNode::Polynomial { coefficients, .. } => coefficients.iter().all(node_is_finite),
    }
}

fn node_involves_nan(node: &PolynomialNode) -> bool {
    match node {
        PolynomialNode::Constant(PolynomialCoeff::NaN) => true,
        PolynomialNode::Constant(_) => false,
        PolynomialNode::Polynomial { coefficients, .. } => {
            coefficients.iter().any(node_involves_nan)
        }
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
            .filter_map(max_variable)
            .max()
            .map_or(Some(*variable), |inner| Some((*variable).max(inner))),
    }
}

fn validate_domain<D: TupleSpec>(local_space: &LocalSpace<'_>) {
    assert!(
        local_space.is_set(),
        "quasi-polynomial domain must be set-shaped"
    );
    assert!(
        D::matches(local_space.space(), SpaceTuple::Set),
        "quasi-polynomial tuple descriptor mismatch"
    );
}

#[derive(Clone, Debug)]
struct TermInner<'id> {
    local_space: LocalSpace<'id>,
    coefficient: RationalCoeff,
    exponents: Vec<u32>,
}

/// One exact quasi-polynomial term with a complete exponent vector.
pub struct Term<'id, D = Dyn> {
    core: Rc<TermInner<'id>>,
    marker: PhantomData<fn() -> D>,
}

impl<'id, D> Clone for Term<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec> Term<'id, D> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain is incompatible, the coefficient is not finite, or the exponent-vector width is invalid.
    pub fn new(local_space: LocalSpace<'id>, coefficient: Val<'id>, exponents: Vec<u32>) -> Self {
        validate_domain::<D>(&local_space);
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
            marker: PhantomData,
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
    pub fn coefficient(&self) -> Val<'id> {
        Val::from_integers(
            self.ctx(),
            self.core.coefficient.numerator.0.clone(),
            self.core.coefficient.denominator.0.clone(),
        )
    }

    #[must_use]
    pub fn exponents(&self) -> &[u32] {
        &self.core.exponents
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.core, &other.core)
            || (self.local_space().plain_is_equal(other.local_space())
                && self.core.coefficient == other.core.coefficient
                && self.core.exponents == other.core.exponents)
    }

    #[must_use]
    pub fn erase(self) -> Term<'id, Dyn> {
        Term {
            core: self.core,
            marker: PhantomData,
        }
    }
}

/// The semantic reduction represented by a quasi-polynomial fold.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum FoldKind {
    Min,
    Max,
}

struct QPolynomialFoldInner<'id> {
    kind: FoldKind,
    domain_space: Space<'id>,
    elements: Vec<QPolynomial<'id, Dyn>>,
}

impl<'id> Clone for QPolynomialFoldInner<'id> {
    fn clone(&self) -> Self {
        Self {
            kind: self.kind,
            domain_space: self.domain_space.clone(),
            elements: self.elements.clone(),
        }
    }
}

/// A finite min/max fold of quasi-polynomials on one domain space.
pub struct QPolynomialFold<'id, D = Dyn> {
    core: Rc<QPolynomialFoldInner<'id>>,
    marker: PhantomData<fn() -> D>,
}

impl<'id, D> Clone for QPolynomialFold<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}
impl<'id, D> QPolynomialFold<'id, D> {
    fn retype<T>(self) -> QPolynomialFold<'id, T> {
        QPolynomialFold {
            core: self.core,
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec> QPolynomialFold<'id, D> {
    #[must_use]
    pub fn empty(kind: FoldKind, space: SetSpace<'id, D>) -> Self {
        Self {
            core: crate::cow::new(QPolynomialFoldInner {
                kind,
                domain_space: space.into_space(),
                elements: Vec::new(),
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.domain_space.ctx()
    }

    #[must_use]
    pub fn kind(&self) -> FoldKind {
        self.core.kind
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space<'id> {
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
    pub fn iter(&self) -> impl ExactSizeIterator<Item = QPolynomial<'id, D>> + '_ {
        self.core.elements.iter().cloned().map(|element| {
            crate::cow::record_iterator_item();
            element.retype()
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `value` has a different domain.
    pub fn add_piece(mut self, value: QPolynomial<'id, D>) -> Self {
        assert_eq!(
            self.domain_space(),
            value.local_space().space(),
            "fold element has a different domain"
        );
        crate::cow::make_mut(&mut self.core)
            .elements
            .push(value.erase());
        self
    }

    fn align_params_to_mut(&mut self, model: &Space<'id>) {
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
        assert_eq!(self.kind(), other.kind(), "fold-kind mismatch");
        assert_eq!(
            self.domain_space(),
            other.domain_space(),
            "fold domain spaces do not match"
        );
        let other = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        crate::cow::make_mut(&mut self.core)
            .elements
            .extend(other.elements);
    }

    fn involves_nan(&self) -> bool {
        self.core.elements.iter().any(QPolynomial::is_nan)
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.kind == other.core.kind
            && self.core.domain_space == other.core.domain_space
            && self.core.elements.len() == other.core.elements.len()
            && self
                .core
                .elements
                .iter()
                .zip(&other.core.elements)
                .all(|(left, right)| left.plain_is_equal(right))
    }

    #[must_use]
    pub fn erase(self) -> QPolynomialFold<'id, Dyn> {
        self.retype()
    }
}

impl<'id, D: TupleSpec> std::ops::Add<QPolynomial<'id, D>> for QPolynomialFold<'id, D> {
    type Output = Self;

    fn add(self, rhs: QPolynomial<'id, D>) -> Self::Output {
        Self::add_piece(self, rhs)
    }
}

impl<D> fmt::Debug for QPolynomialFold<'_, D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("QPolynomialFold")
            .field("kind", &self.core.kind)
            .field("domain_space", &self.core.domain_space)
            .field("element_count", &self.core.elements.len())
            .finish_non_exhaustive()
    }
}

struct PwQPolynomialPieceCore<'id> {
    domain: Set<'id, Dyn>,
    value: QPolynomial<'id, Dyn>,
}

impl<'id> Clone for PwQPolynomialPieceCore<'id> {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwQPolynomialInner<'id> {
    domain_space: Space<'id>,
    pieces: Vec<PwQPolynomialPieceCore<'id>>,
    disjoint: bool,
}

impl<'id> Clone for PwQPolynomialInner<'id> {
    fn clone(&self) -> Self {
        Self {
            domain_space: self.domain_space.clone(),
            pieces: self.pieces.clone(),
            disjoint: self.disjoint,
        }
    }
}

/// A quasi-polynomial defined piecewise over one set space.
pub struct PwQPolynomial<'id, D = Dyn> {
    core: Rc<PwQPolynomialInner<'id>>,
    marker: PhantomData<fn() -> D>,
}

impl<'id, D> Clone for PwQPolynomial<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}
impl<'id, D> PwQPolynomial<'id, D> {
    fn align_params_to(mut self, model: &Space<'id>) -> Self {
        if parameters_match(&self.core.domain_space, model) {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.domain_space.align_params_to_mut(model);
        for piece in &mut core.pieces {
            piece.domain.align_params_to_mut(model);
            piece.value.align_params_to_mut(model);
        }
        self
    }

    fn retype<T>(self) -> PwQPolynomial<'id, T> {
        PwQPolynomial {
            core: self.core,
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec> PwQPolynomial<'id, D> {
    #[must_use]
    pub fn empty(space: SetSpace<'id, D>) -> Self {
        Self {
            core: crate::cow::new(PwQPolynomialInner {
                domain_space: space.into_space(),
                pieces: Vec::new(),
                disjoint: true,
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.domain_space.ctx()
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space<'id> {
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
    pub fn is_disjoint(&self) -> bool {
        self.core.disjoint
    }

    #[must_use]
    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<'id, D>, QPolynomial<'id, D>)> + '_ {
        self.core.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone().retype(), piece.value.clone().retype())
        })
    }

    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set<'id, D>, value: QPolynomial<'id, D>) -> Self {
        assert_eq!(self.domain_space(), domain.space(), "piece domain mismatch");
        assert_eq!(
            self.domain_space(),
            value.local_space().space(),
            "piece value domain mismatch"
        );
        let inner = crate::cow::make_mut(&mut self.core);
        inner.pieces.push(PwQPolynomialPieceCore {
            domain: domain.erase(),
            value: value.erase(),
        });
        inner.disjoint = false;
        self
    }

    fn union_add_same_space_mut(&mut self, other: Self) {
        assert_eq!(
            self.domain_space(),
            other.domain_space(),
            "piecewise quasi-polynomial domain spaces do not match"
        );
        assert!(
            self.core.pieces.iter().all(|left| {
                other
                    .core
                    .pieces
                    .iter()
                    .all(|right| left.domain.is_plainly_disjoint(&right.domain))
            }),
            "piecewise quasi-polynomial domains are not provably disjoint"
        );
        let other = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = crate::cow::make_mut(&mut self.core);
        core.pieces.extend(other.pieces);
        core.disjoint &= other.disjoint;
    }

    fn involves_nan(&self) -> bool {
        self.core.pieces.iter().any(|piece| piece.value.is_nan())
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.domain_space == other.core.domain_space
            && self.core.disjoint == other.core.disjoint
            && self.core.pieces.len() == other.core.pieces.len()
            && self
                .core
                .pieces
                .iter()
                .zip(&other.core.pieces)
                .all(|(left, right)| {
                    left.domain.plain_is_equal(&right.domain)
                        && left.value.plain_is_equal(&right.value)
                })
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).disjoint = true;
        self
    }

    #[must_use]
    pub fn erase(self) -> PwQPolynomial<'id, Dyn> {
        self.retype()
    }
}

impl<D> fmt::Debug for PwQPolynomial<'_, D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwQPolynomial")
            .field("domain_space", &self.core.domain_space)
            .field("piece_count", &self.core.pieces.len())
            .field("disjoint", &self.core.disjoint)
            .finish_non_exhaustive()
    }
}

struct PwQPolynomialFoldPieceCore<'id> {
    domain: Set<'id, Dyn>,
    value: QPolynomialFold<'id, Dyn>,
}

impl<'id> Clone for PwQPolynomialFoldPieceCore<'id> {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwQPolynomialFoldInner<'id> {
    kind: FoldKind,
    domain_space: Space<'id>,
    pieces: Vec<PwQPolynomialFoldPieceCore<'id>>,
    disjoint: bool,
}

impl<'id> Clone for PwQPolynomialFoldInner<'id> {
    fn clone(&self) -> Self {
        Self {
            kind: self.kind,
            domain_space: self.domain_space.clone(),
            pieces: self.pieces.clone(),
            disjoint: self.disjoint,
        }
    }
}

/// A min/max quasi-polynomial fold defined piecewise over one set space.
pub struct PwQPolynomialFold<'id, D = Dyn> {
    core: Rc<PwQPolynomialFoldInner<'id>>,
    marker: PhantomData<fn() -> D>,
}

impl<'id, D> Clone for PwQPolynomialFold<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}
impl<'id, D> PwQPolynomialFold<'id, D> {
    fn align_params_to(mut self, model: &Space<'id>) -> Self {
        if parameters_match(&self.core.domain_space, model) {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.domain_space.align_params_to_mut(model);
        for piece in &mut core.pieces {
            piece.domain.align_params_to_mut(model);
            piece.value.align_params_to_mut(model);
        }
        self
    }

    fn retype<T>(self) -> PwQPolynomialFold<'id, T> {
        PwQPolynomialFold {
            core: self.core,
            marker: PhantomData,
        }
    }
}

impl<'id, D: TupleSpec> PwQPolynomialFold<'id, D> {
    #[must_use]
    pub fn empty(kind: FoldKind, space: SetSpace<'id, D>) -> Self {
        Self {
            core: crate::cow::new(PwQPolynomialFoldInner {
                kind,
                domain_space: space.into_space(),
                pieces: Vec::new(),
                disjoint: true,
            }),
            marker: PhantomData,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.domain_space.ctx()
    }

    #[must_use]
    pub fn kind(&self) -> FoldKind {
        self.core.kind
    }

    #[must_use]
    pub fn domain_space(&self) -> &Space<'id> {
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
    pub fn is_disjoint(&self) -> bool {
        self.core.disjoint
    }

    #[must_use]
    pub fn pieces(
        &self,
    ) -> impl ExactSizeIterator<Item = (Set<'id, D>, QPolynomialFold<'id, D>)> + '_ {
        self.core.pieces.iter().map(|piece| {
            crate::cow::record_iterator_item();
            (piece.domain.clone().retype(), piece.value.clone().retype())
        })
    }

    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set<'id, D>, value: QPolynomialFold<'id, D>) -> Self {
        assert_eq!(self.kind(), value.kind(), "fold-kind mismatch");
        assert_eq!(self.domain_space(), domain.space(), "piece domain mismatch");
        assert_eq!(
            self.domain_space(),
            value.domain_space(),
            "fold domain mismatch"
        );
        let inner = crate::cow::make_mut(&mut self.core);
        inner.pieces.push(PwQPolynomialFoldPieceCore {
            domain: domain.erase(),
            value: value.erase(),
        });
        inner.disjoint = false;
        self
    }

    fn fold_same_space_mut(&mut self, other: Self) {
        assert_eq!(self.kind(), other.kind(), "fold-kind mismatch");
        assert_eq!(
            self.domain_space(),
            other.domain_space(),
            "piecewise fold domain spaces do not match"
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
                core.disjoint &= core
                    .pieces
                    .iter()
                    .all(|existing| existing.domain.is_plainly_disjoint(&piece.domain));
                core.pieces.push(piece);
            }
        }
        core.disjoint &= other.disjoint;
    }

    fn involves_nan(&self) -> bool {
        self.core
            .pieces
            .iter()
            .any(|piece| piece.value.involves_nan())
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        self.core.kind == other.core.kind
            && self.core.domain_space == other.core.domain_space
            && self.core.disjoint == other.core.disjoint
            && self.core.pieces.len() == other.core.pieces.len()
            && self
                .core
                .pieces
                .iter()
                .zip(&other.core.pieces)
                .all(|(left, right)| {
                    left.domain.plain_is_equal(&right.domain)
                        && left.value.plain_is_equal(&right.value)
                })
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).disjoint = true;
        self
    }

    #[must_use]
    pub fn erase(self) -> PwQPolynomialFold<'id, Dyn> {
        self.retype()
    }
}

impl<D> fmt::Debug for PwQPolynomialFold<'_, D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwQPolynomialFold")
            .field("kind", &self.core.kind)
            .field("domain_space", &self.core.domain_space)
            .field("piece_count", &self.core.pieces.len())
            .finish_non_exhaustive()
    }
}

#[derive(Clone)]
struct UnionPwQPolynomialInner<'id> {
    parameter_space: Space<'id>,
    entries: Vec<PwQPolynomial<'id, Dyn>>,
    index: HashMap<TupleKey<'id>, usize>,
}

/// A quasi-polynomial over heterogeneous set spaces.
#[derive(Clone)]
pub struct UnionPwQPolynomial<'id>(Rc<UnionPwQPolynomialInner<'id>>);

impl<'id> UnionPwQPolynomial<'id> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(parameter_space: Space<'id>) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self(crate::cow::new(UnionPwQPolynomialInner {
            parameter_space,
            entries: Vec::new(),
            index: HashMap::new(),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space<'id> {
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
    pub fn entries(&self) -> impl ExactSizeIterator<Item = PwQPolynomial<'id, Dyn>> + '_ {
        self.0.entries.iter().cloned().inspect(|_| {
            crate::cow::record_iterator_item();
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter alignment is impossible or a same-key member has a domain that is not
    /// provably disjoint from the value's domain.
    pub fn add_piece(mut self, value: PwQPolynomial<'id, Dyn>) -> Self {
        if value.is_empty() {
            return self;
        }
        let value = value.align_params_to(self.parameter_space());
        if !parameters_match(self.parameter_space(), value.domain_space()) {
            let parameter_space = value.domain_space().parameter_space();
            let mut inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
            inner.entries = inner
                .entries
                .into_iter()
                .map(|entry| entry.align_params_to(&parameter_space))
                .collect();
            inner.parameter_space = parameter_space;
            self.0 = crate::cow::new(inner);
        }
        let key = value.domain_space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.0);
        match inner.index.entry(key) {
            std::collections::hash_map::Entry::Occupied(entry) => {
                inner.entries[*entry.get()].union_add_same_space_mut(value);
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(inner.entries.len());
                inner.entries.push(value);
            }
        }
        self
    }

    fn involves_nan(&self) -> bool {
        self.0.entries.iter().any(PwQPolynomial::involves_nan)
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        self.0.parameter_space == other.0.parameter_space
            && self.0.entries.len() == other.0.entries.len()
            && self
                .0
                .entries
                .iter()
                .zip(&other.0.entries)
                .all(|(left, right)| left.plain_is_equal(right))
    }
}

impl<'id> std::ops::Add<PwQPolynomial<'id, Dyn>> for UnionPwQPolynomial<'id> {
    type Output = Self;

    fn add(self, rhs: PwQPolynomial<'id, Dyn>) -> Self::Output {
        Self::add_piece(self, rhs)
    }
}

impl fmt::Debug for UnionPwQPolynomial<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnionPwQPolynomial")
            .field("parameter_space", &self.0.parameter_space)
            .field("entry_count", &self.0.entries.len())
            .finish()
    }
}

#[derive(Clone)]
struct UnionPwQPolynomialFoldInner<'id> {
    kind: FoldKind,
    parameter_space: Space<'id>,
    entries: Vec<PwQPolynomialFold<'id, Dyn>>,
    index: HashMap<TupleKey<'id>, usize>,
}

/// A min/max quasi-polynomial fold over heterogeneous set spaces.
#[derive(Clone)]
pub struct UnionPwQPolynomialFold<'id>(Rc<UnionPwQPolynomialFoldInner<'id>>);

impl<'id> UnionPwQPolynomialFold<'id> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `parameter_space` is not parameter-only.
    pub fn empty(kind: FoldKind, parameter_space: Space<'id>) -> Self {
        assert!(parameter_space.is_params(), "expected a parameter space");
        Self(crate::cow::new(UnionPwQPolynomialFoldInner {
            kind,
            parameter_space,
            entries: Vec::new(),
            index: HashMap::new(),
        }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.parameter_space.ctx()
    }

    #[must_use]
    pub fn parameter_space(&self) -> &Space<'id> {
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
    pub fn entries(&self) -> impl ExactSizeIterator<Item = PwQPolynomialFold<'id, Dyn>> + '_ {
        self.0.entries.iter().cloned().inspect(|_| {
            crate::cow::record_iterator_item();
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if fold kinds differ or parameter alignment is impossible.
    pub fn add_piece(mut self, value: PwQPolynomialFold<'id, Dyn>) -> Self {
        if value.is_empty() {
            return self;
        }
        assert_eq!(self.kind(), value.kind(), "fold-kind mismatch");
        let value = value.align_params_to(self.parameter_space());
        if !parameters_match(self.parameter_space(), value.domain_space()) {
            let parameter_space = value.domain_space().parameter_space();
            let mut inner = Rc::try_unwrap(self.0).unwrap_or_else(|shared| (*shared).clone());
            inner.entries = inner
                .entries
                .into_iter()
                .map(|entry| entry.align_params_to(&parameter_space))
                .collect();
            inner.parameter_space = parameter_space;
            self.0 = crate::cow::new(inner);
        }
        let key = value.domain_space().tuple_key();
        let inner = crate::cow::make_mut(&mut self.0);
        match inner.index.entry(key) {
            std::collections::hash_map::Entry::Occupied(entry) => {
                inner.entries[*entry.get()].fold_same_space_mut(value);
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(inner.entries.len());
                inner.entries.push(value);
            }
        }
        self
    }

    fn involves_nan(&self) -> bool {
        self.0.entries.iter().any(PwQPolynomialFold::involves_nan)
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        self.0.kind == other.0.kind
            && self.0.parameter_space == other.0.parameter_space
            && self.0.entries.len() == other.0.entries.len()
            && self
                .0
                .entries
                .iter()
                .zip(&other.0.entries)
                .all(|(left, right)| left.plain_is_equal(right))
    }
}

impl<'id> std::ops::Add<PwQPolynomialFold<'id, Dyn>> for UnionPwQPolynomialFold<'id> {
    type Output = Self;

    fn add(self, rhs: PwQPolynomialFold<'id, Dyn>) -> Self::Output {
        Self::add_piece(self, rhs)
    }
}

impl fmt::Debug for UnionPwQPolynomialFold<'_> {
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
    use crate::{BasicSet, Constraint};
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn set_space<'id>(ctx: &Context<'id>, dimensions: usize) -> SetSpace<'id, Dyn> {
        SetSpace::try_from_space(ctx.set_space(0, dimensions)).expect("set space")
    }
    fn piecewise_polynomial<'id>(space: Space<'id>, constant: i64) -> PwQPolynomial<'id, Dyn> {
        let value = space.ctx().val(constant);
        let polynomial = QPolynomial::<Dyn>::constant(LocalSpace::from_space(space.clone()), value);
        let checked = SetSpace::<Dyn>::try_from_space(space).expect("set space");
        let domain = Set::universe(checked.clone());
        PwQPolynomial::empty(checked)
            .add_piece(domain, polynomial)
            .mark_disjoint()
    }

    fn piecewise_fold<'id>(space: Space<'id>, constant: i64) -> PwQPolynomialFold<'id, Dyn> {
        let value = space.ctx().val(constant);
        let polynomial = QPolynomial::<Dyn>::constant(LocalSpace::from_space(space.clone()), value);
        let checked = SetSpace::<Dyn>::try_from_space(space).expect("set space");
        let domain = Set::universe(checked.clone());
        let fold = QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(polynomial);
        PwQPolynomialFold::empty(FoldKind::Max, checked)
            .add_piece(domain, fold)
            .mark_disjoint()
    }

    fn singleton_domain<'id>(ctx: &Context<'id>, space: Space<'id>, point: i64) -> Set<'id, Dyn> {
        let local = LocalSpace::from_space(space);
        let equality = Constraint::equality(local.clone(), ctx.int_vec([-point, 1]));
        Set::from_basic_set(BasicSet::from_constraints(local, vec![equality]))
    }

    fn piecewise_polynomial_on_point<'id>(
        ctx: &Context<'id>,
        space: Space<'id>,
        point: i64,
        constant: i64,
    ) -> PwQPolynomial<'id, Dyn> {
        let domain = singleton_domain(ctx, space.clone(), point);
        let polynomial =
            QPolynomial::<Dyn>::constant(LocalSpace::from_space(space.clone()), ctx.val(constant));
        PwQPolynomial::empty(SetSpace::try_from_space(space).expect("set space"))
            .add_piece(domain, polynomial)
            .mark_disjoint()
    }

    #[test]
    fn recursive_polynomials_and_terms_are_reconstructable() {
        Context::with(|ctx| {
            let local = LocalSpace::from_space(ctx.set_space(0, 2));
            let constant = QPolynomial::<Dyn>::constant(local.clone(), ctx.val_fraction(3, 2));
            assert_eq!(constant.node_kind(), QPolynomialNodeKind::Constant);
            assert_eq!(constant.constant_value(), Some(ctx.val_fraction(3, 2)));
            assert_eq!(constant.variable_position(), None);
            assert_eq!(constant.coefficient_count(), 0);

            let variable = QPolynomial::<Dyn>::variable(local.clone(), 0);
            assert_eq!(variable.node_kind(), QPolynomialNodeKind::Polynomial);
            assert_eq!(variable.variable_position(), Some(0));
            assert_eq!(variable.coefficient_count(), 2);
            assert_eq!(variable.coefficient(0).constant_value(), Some(ctx.val(0)));
            assert_eq!(variable.coefficient(1).constant_value(), Some(ctx.val(1)));

            let zero = QPolynomial::<Dyn>::constant(local.clone(), ctx.val(0));
            assert!(zero.is_zero());

            let recursive = QPolynomial::from_coefficients(
                local.clone(),
                1,
                vec![constant.clone(), variable.clone()],
            );
            assert_eq!(recursive.variable_position(), Some(1));
            assert!(recursive.coefficient(0).plain_is_equal(&constant));
            assert!(recursive.coefficient(1).plain_is_equal(&variable));

            let term = Term::<Dyn>::new(local.clone(), ctx.val_fraction(-5, 7), vec![2, 3]);
            assert_eq!(term.coefficient(), ctx.val_fraction(-5, 7));
            assert_eq!(term.exponents(), &[2, 3]);
            assert!(term.clone().plain_is_equal(&term));

            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = Term::<Dyn>::new(local.clone(), ctx.val(1), vec![1]);
                }))
                .is_err()
            );
            let nan = QPolynomial::<Dyn>::constant(local.clone(), ctx.val_nan());
            let infinity = QPolynomial::<Dyn>::constant(local.clone(), ctx.val_infty());
            let negative_infinity = QPolynomial::<Dyn>::constant(local, ctx.val_neg_infty());
            assert!(nan.is_nan());
            assert!(!nan.plain_is_equal(&nan));
            assert!(infinity.is_infinite());
            assert!(negative_infinity.is_negative_infinite());

            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let map_local = LocalSpace::from_space(ctx.map_space(0, 1, 1));
                    let _ = QPolynomial::<Dyn>::constant(map_local, ctx.val(0));
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = QPolynomial::<crate::Fixed<(), 2>>::constant(
                        LocalSpace::from_space(ctx.set_space(0, 1)),
                        ctx.val(0),
                    );
                }))
                .is_err()
            );
        });
    }

    #[test]
    fn polynomial_folds_piecewise_forms_and_unions_retain_semantic_state() {
        Context::with(|ctx| {
            let local = LocalSpace::from_space(ctx.set_space(0, 1));
            let value = QPolynomial::<Dyn>::variable(local.clone(), 0);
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
            let piecewise = PwQPolynomial::empty(set_space(&ctx, 1))
                .add_piece(domain.clone(), value)
                .mark_disjoint();
            assert_eq!(piecewise.len(), 1);
            assert!(piecewise.is_disjoint());
            assert_eq!(piecewise.pieces().count(), 1);
            assert!(piecewise.clone().plain_is_equal(&piecewise));

            let piecewise_fold = PwQPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1))
                .add_piece(domain, fold)
                .mark_disjoint();
            assert_eq!(piecewise_fold.kind(), FoldKind::Max);
            assert!(piecewise_fold.is_disjoint());
            assert!(piecewise_fold.clone().plain_is_equal(&piecewise_fold));

            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = UnionPwQPolynomial::empty(ctx.params_space(1))
                        .add_piece(piecewise.clone().erase());
                }))
                .is_err()
            );

            let union = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise.erase());
            assert_eq!(union.len(), 1);
            assert_eq!(union.entries().count(), 1);
            assert!(union.clone().plain_is_equal(&union));

            let union_fold = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold.erase());
            assert_eq!(union_fold.kind(), FoldKind::Max);
            assert_eq!(union_fold.entries().count(), 1);
            assert!(union_fold.clone().plain_is_equal(&union_fold));
        });
    }
    #[test]
    fn owned_polynomial_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let local = LocalSpace::from_space(ctx.set_space(0, 1));
            let values = (0..3)
                .map(|value| QPolynomial::<Dyn>::constant(local.clone(), ctx.val(value)))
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
            assert_eq!(pieces.len(), 3);
            assert_eq!(
                pieces
                    .next()
                    .expect("first polynomial piece")
                    .1
                    .constant_value(),
                Some(ctx.val(0))
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(pieces.count(), 2);
            assert_eq!(iterator_items(), 3);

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
                let typed = SetSpace::<Dyn>::try_from_space(runtime.clone()).expect("set space");
                let polynomial =
                    QPolynomial::constant(LocalSpace::from_space(runtime), ctx.val(constant));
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
            for (name, constant) in [("A", 0), ("B", 1), ("C", 2)] {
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
    fn polynomial_union_same_key_insertion_uses_family_merge_policy() {
        Context::with(|ctx| {
            let runtime = ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "S");
            let polynomial_union = UnionPwQPolynomial::empty(ctx.params_space(0))
                .add_piece(piecewise_polynomial_on_point(&ctx, runtime.clone(), 0, 3))
                .add_piece(piecewise_polynomial_on_point(&ctx, runtime.clone(), 1, 5));
            assert_eq!(polynomial_union.len(), 1);
            let merged_polynomial = polynomial_union
                .entries()
                .next()
                .expect("merged polynomial entry");
            assert_eq!(merged_polynomial.len(), 2);
            assert!(merged_polynomial.is_disjoint());

            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = UnionPwQPolynomial::empty(ctx.params_space(0))
                        .add_piece(piecewise_polynomial(runtime.clone(), 3))
                        .add_piece(piecewise_polynomial(runtime.clone(), 5));
                }))
                .is_err()
            );

            let checked = SetSpace::<Dyn>::try_from_space(runtime.clone()).expect("set space");
            let domain = Set::universe(checked.clone());
            let make_fold = |constant| {
                let polynomial = QPolynomial::<Dyn>::constant(
                    LocalSpace::from_space(runtime.clone()),
                    ctx.val(constant),
                );
                let fold =
                    QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(polynomial);
                PwQPolynomialFold::empty(FoldKind::Max, checked.clone())
                    .add_piece(domain.clone(), fold)
                    .mark_disjoint()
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
                SetSpace::<Dyn>::try_from_space(ctx.set_space(2, 1)).expect("set space"),
            );
            let union = UnionPwQPolynomial::empty(witness.clone());
            let sibling = union.clone();
            reset_outer_allocations();
            let unchanged = union.add_piece(empty);
            assert_eq!(outer_allocations(), 0);
            assert!(unchanged.plain_is_equal(&sibling));

            let empty_wrong_kind = PwQPolynomialFold::empty(
                FoldKind::Min,
                SetSpace::<Dyn>::try_from_space(ctx.set_space(2, 1)).expect("set space"),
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
            let local = LocalSpace::from_space(source.clone());
            let zero = QPolynomial::<Dyn>::constant(local.clone(), ctx.val(0));
            let q_variable = QPolynomial::<Dyn>::variable(local.clone(), 0);
            let product = QPolynomial::from_coefficients(local, 1, vec![zero, q_variable]);
            let checked =
                SetSpace::<Dyn>::try_from_space(source).expect("set-shaped polynomial domain");
            let domain = Set::universe(checked.clone());
            let piecewise = PwQPolynomial::empty(checked.clone())
                .add_piece(domain.clone(), product.clone())
                .mark_disjoint();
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
                Some(&p)
            );
            assert_eq!(
                union.parameter_space().dim_id(crate::SpaceDim::Param, 1),
                Some(&q)
            );

            let fold = QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(product);
            let piecewise_fold = PwQPolynomialFold::empty(FoldKind::Max, checked)
                .add_piece(domain, fold)
                .mark_disjoint();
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
    fn nan_bearing_clone_identity_never_makes_polynomial_families_reflexive() {
        Context::with(|ctx| {
            let checked = set_space(&ctx, 1);
            let runtime = checked.as_space().clone();
            let domain = Set::universe(checked.clone());
            let nan = QPolynomial::<Dyn>::constant(
                LocalSpace::from_space(runtime.clone()),
                ctx.val_nan(),
            );
            let fold =
                QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(nan.clone());
            let piecewise = PwQPolynomial::empty(checked.clone())
                .add_piece(domain.clone(), nan.clone())
                .mark_disjoint();
            let piecewise_fold = PwQPolynomialFold::empty(FoldKind::Max, checked)
                .add_piece(domain, fold.clone())
                .mark_disjoint();
            let union = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise.clone());
            let fold_union = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold.clone());

            assert!(!nan.plain_is_equal(&nan.clone()));
            assert!(!fold.plain_is_equal(&fold.clone()));
            assert!(!piecewise.plain_is_equal(&piecewise.clone()));
            assert!(!piecewise_fold.plain_is_equal(&piecewise_fold.clone()));
            assert!(!union.plain_is_equal(&union.clone()));
            assert!(!fold_union.plain_is_equal(&fold_union.clone()));

            let equal_left =
                QPolynomial::<Dyn>::constant(LocalSpace::from_space(runtime.clone()), ctx.val(7));
            let equal_right =
                QPolynomial::<Dyn>::constant(LocalSpace::from_space(runtime), ctx.val(7));
            assert!(equal_left.plain_is_equal(&equal_right));
        });
    }
}
