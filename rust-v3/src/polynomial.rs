use crate::aff::{parameters_match, tuples_match};
use crate::storage::Int;
use crate::val::ValOwned;
use crate::{Context, Dyn, LocalSpace, Set, SetSpace, Space, SpaceTuple, TupleSpec, Val};
use core::cell::OnceCell;
use core::fmt;
use core::marker::PhantomData;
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
    fn from_val(value: Val) -> Self {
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

    fn to_val(&self, ctx: &Context) -> Val {
        match self {
            Self::Finite(value) => {
                Val::from_integers(ctx, value.numerator.0.clone(), value.denominator.0.clone())
            }
            Self::PosInfinity => Val::pos_infinity(ctx),
            Self::NegInfinity => Val::neg_infinity(ctx),
            Self::NaN => Val::nan(ctx),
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
struct QPolynomialInner {
    local_space: LocalSpace,
    node: PolynomialNode,
}

/// An exact recursive quasi-polynomial over a set-shaped local space.
pub struct QPolynomial<D = Dyn> {
    core: Rc<QPolynomialInner>,
    marker: PhantomData<fn() -> D>,
}

impl<D> Clone for QPolynomial<D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec> QPolynomial<D> {
    #[must_use]
    #[track_caller]
    pub fn constant(local_space: LocalSpace, value: Val) -> Self {
        validate_domain::<D>(&local_space);
        local_space.ctx().assert_same(value.ctx());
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
    pub fn variable(local_space: LocalSpace, position: usize) -> Self {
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
        local_space: LocalSpace,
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
            local_space.ctx().assert_same(coefficient.ctx());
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
    pub fn ctx(&self) -> &Context {
        self.core.local_space.ctx()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace {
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
    pub fn constant_value(&self) -> Option<Val> {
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

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        !self.is_nan()
            && !other.is_nan()
            && self.local_space().plain_is_equal(other.local_space())
            && self.core.node == other.core.node
    }

    #[must_use]
    pub fn erase(self) -> QPolynomial<Dyn> {
        self.retype()
    }
    pub(crate) fn retype<T>(self) -> QPolynomial<T> {
        QPolynomial {
            core: self.core,
            marker: PhantomData,
        }
    }

    /// # Errors
    ///
    /// Returns `self` when its runtime set tuple does not match `T`.
    pub fn try_refine<T: TupleSpec>(self) -> Result<QPolynomial<T>, Self> {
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

fn validate_domain<D: TupleSpec>(local_space: &LocalSpace) {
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
struct TermInner {
    local_space: LocalSpace,
    coefficient: RationalCoeff,
    exponents: Vec<u32>,
}

/// One exact quasi-polynomial term with a complete exponent vector.
pub struct Term<D = Dyn> {
    core: Rc<TermInner>,
    marker: PhantomData<fn() -> D>,
}

impl<D> Clone for Term<D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec> Term<D> {
    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the domain or context is incompatible, the coefficient is not finite, or the exponent-vector width is invalid.
    pub fn new(local_space: LocalSpace, coefficient: Val, exponents: Vec<u32>) -> Self {
        validate_domain::<D>(&local_space);
        local_space.ctx().assert_same(coefficient.ctx());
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
        self.local_space().plain_is_equal(other.local_space())
            && self.core.coefficient == other.core.coefficient
            && self.core.exponents == other.core.exponents
    }

    #[must_use]
    pub fn erase(self) -> Term<Dyn> {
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

struct QPolynomialFoldInner {
    kind: FoldKind,
    domain_space: Space,
    elements: Vec<QPolynomial<Dyn>>,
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

/// A finite min/max fold of quasi-polynomials on one domain space.
pub struct QPolynomialFold<D = Dyn> {
    core: Rc<QPolynomialFoldInner>,
    views: OnceCell<Vec<QPolynomial<D>>>,
}

impl<D> Clone for QPolynomialFold<D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<D> QPolynomialFold<D> {
    fn retype<T>(self) -> QPolynomialFold<T> {
        QPolynomialFold {
            core: self.core,
            views: OnceCell::new(),
        }
    }
}

impl<D: TupleSpec> QPolynomialFold<D> {
    fn views(&self) -> &[QPolynomial<D>] {
        self.views
            .get_or_init(|| {
                self.core
                    .elements
                    .iter()
                    .map(|element| element.clone().retype())
                    .collect()
            })
            .as_slice()
    }
    #[must_use]
    pub fn empty(kind: FoldKind, space: SetSpace<D>) -> Self {
        Self {
            core: crate::cow::new(QPolynomialFoldInner {
                kind,
                domain_space: space.into_space(),
                elements: Vec::new(),
            }),
            views: OnceCell::new(),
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the fold.
    pub fn at(&self, position: usize) -> &QPolynomial<D> {
        self.views()
            .get(position)
            .expect("quasi-polynomial fold position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &QPolynomial<D>> {
        self.views().iter()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `value` belongs to another context or has a different domain.
    pub fn add_piece(mut self, value: QPolynomial<D>) -> Self {
        self.ctx().assert_same(value.ctx());
        assert_eq!(
            self.domain_space(),
            value.local_space().space(),
            "fold element has a different domain"
        );
        crate::cow::make_mut(&mut self.core)
            .elements
            .push(value.erase());
        self.views = OnceCell::new();
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.kind() == other.kind()
            && self.domain_space() == other.domain_space()
            && self.len() == other.len()
            && self
                .iter()
                .zip(other.iter())
                .all(|(left, right)| left.plain_is_equal(right))
    }

    #[must_use]
    pub fn erase(self) -> QPolynomialFold<Dyn> {
        self.retype()
    }
}

impl<D: TupleSpec> std::ops::Add<QPolynomial<D>> for QPolynomialFold<D> {
    type Output = Self;

    fn add(self, rhs: QPolynomial<D>) -> Self::Output {
        Self::add_piece(self, rhs)
    }
}

impl<D> fmt::Debug for QPolynomialFold<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("QPolynomialFold")
            .field("kind", &self.core.kind)
            .field("domain_space", &self.core.domain_space)
            .field("element_count", &self.core.elements.len())
            .finish_non_exhaustive()
    }
}

struct PwQPolynomialPieceCore {
    domain: Set<Dyn>,
    value: QPolynomial<Dyn>,
}

impl Clone for PwQPolynomialPieceCore {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwQPolynomialPiece<D> {
    domain: Set<D>,
    value: QPolynomial<D>,
}

struct PwQPolynomialInner {
    domain_space: Space,
    pieces: Vec<PwQPolynomialPieceCore>,
    disjoint: bool,
}

impl Clone for PwQPolynomialInner {
    fn clone(&self) -> Self {
        Self {
            domain_space: self.domain_space.clone(),
            pieces: self.pieces.clone(),
            disjoint: self.disjoint,
        }
    }
}

/// A quasi-polynomial defined piecewise over one set space.
pub struct PwQPolynomial<D = Dyn> {
    core: Rc<PwQPolynomialInner>,
    views: OnceCell<Vec<PwQPolynomialPiece<D>>>,
}

impl<D> Clone for PwQPolynomial<D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<D> PwQPolynomial<D> {
    fn retype<T>(self) -> PwQPolynomial<T> {
        PwQPolynomial {
            core: self.core,
            views: OnceCell::new(),
        }
    }
}

impl<D: TupleSpec> PwQPolynomial<D> {
    fn views(&self) -> &[PwQPolynomialPiece<D>] {
        self.views
            .get_or_init(|| {
                self.core
                    .pieces
                    .iter()
                    .map(|piece| PwQPolynomialPiece {
                        domain: piece.domain.clone().retype(),
                        value: piece.value.clone().retype(),
                    })
                    .collect()
            })
            .as_slice()
    }
    #[must_use]
    pub fn empty(space: SetSpace<D>) -> Self {
        Self {
            core: crate::cow::new(PwQPolynomialInner {
                domain_space: space.into_space(),
                pieces: Vec::new(),
                disjoint: true,
            }),
            views: OnceCell::new(),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.core.domain_space.ctx()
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
    pub fn is_disjoint(&self) -> bool {
        self.core.disjoint
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (&Set<D>, &QPolynomial<D>)> {
        self.views()
            .iter()
            .map(|piece| (&piece.domain, &piece.value))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the piece list.
    pub fn piece(&self, position: usize) -> (&Set<D>, &QPolynomial<D>) {
        let piece = self
            .views()
            .get(position)
            .expect("piecewise quasi-polynomial position out of bounds");
        (&piece.domain, &piece.value)
    }

    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set<D>, value: QPolynomial<D>) -> Self {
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
        self.views = OnceCell::new();
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.domain_space() == other.domain_space()
            && self.is_disjoint() == other.is_disjoint()
            && self.len() == other.len()
            && self.pieces().zip(other.pieces()).all(
                |((left_domain, left_value), (right_domain, right_value))| {
                    left_domain.plain_is_equal(right_domain)
                        && left_value.plain_is_equal(right_value)
                },
            )
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).disjoint = true;
        self
    }

    #[must_use]
    pub fn erase(self) -> PwQPolynomial<Dyn> {
        self.retype()
    }
}

impl<D> fmt::Debug for PwQPolynomial<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwQPolynomial")
            .field("domain_space", &self.core.domain_space)
            .field("piece_count", &self.core.pieces.len())
            .field("disjoint", &self.core.disjoint)
            .finish_non_exhaustive()
    }
}

struct PwQPolynomialFoldPieceCore {
    domain: Set<Dyn>,
    value: QPolynomialFold<Dyn>,
}

impl Clone for PwQPolynomialFoldPieceCore {
    fn clone(&self) -> Self {
        Self {
            domain: self.domain.clone(),
            value: self.value.clone(),
        }
    }
}

struct PwQPolynomialFoldPiece<D> {
    domain: Set<D>,
    value: QPolynomialFold<D>,
}

struct PwQPolynomialFoldInner {
    kind: FoldKind,
    domain_space: Space,
    pieces: Vec<PwQPolynomialFoldPieceCore>,
    disjoint: bool,
}

impl Clone for PwQPolynomialFoldInner {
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
pub struct PwQPolynomialFold<D = Dyn> {
    core: Rc<PwQPolynomialFoldInner>,
    views: OnceCell<Vec<PwQPolynomialFoldPiece<D>>>,
}

impl<D> Clone for PwQPolynomialFold<D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<D> PwQPolynomialFold<D> {
    fn retype<T>(self) -> PwQPolynomialFold<T> {
        PwQPolynomialFold {
            core: self.core,
            views: OnceCell::new(),
        }
    }
}

impl<D: TupleSpec> PwQPolynomialFold<D> {
    fn views(&self) -> &[PwQPolynomialFoldPiece<D>] {
        self.views
            .get_or_init(|| {
                self.core
                    .pieces
                    .iter()
                    .map(|piece| PwQPolynomialFoldPiece {
                        domain: piece.domain.clone().retype(),
                        value: piece.value.clone().retype(),
                    })
                    .collect()
            })
            .as_slice()
    }
    #[must_use]
    pub fn empty(kind: FoldKind, space: SetSpace<D>) -> Self {
        Self {
            core: crate::cow::new(PwQPolynomialFoldInner {
                kind,
                domain_space: space.into_space(),
                pieces: Vec::new(),
                disjoint: true,
            }),
            views: OnceCell::new(),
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

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (&Set<D>, &QPolynomialFold<D>)> {
        self.views()
            .iter()
            .map(|piece| (&piece.domain, &piece.value))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the piece list.
    pub fn piece(&self, position: usize) -> (&Set<D>, &QPolynomialFold<D>) {
        let piece = self
            .views()
            .get(position)
            .expect("piecewise quasi-polynomial fold position out of bounds");
        (&piece.domain, &piece.value)
    }

    #[cfg(test)]
    #[must_use]
    #[track_caller]
    pub(crate) fn add_piece(mut self, domain: Set<D>, value: QPolynomialFold<D>) -> Self {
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
        self.views = OnceCell::new();
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.kind() == other.kind()
            && self.domain_space() == other.domain_space()
            && self.is_disjoint() == other.is_disjoint()
            && self.len() == other.len()
            && self.pieces().zip(other.pieces()).all(
                |((left_domain, left_value), (right_domain, right_value))| {
                    left_domain.plain_is_equal(right_domain)
                        && left_value.plain_is_equal(right_value)
                },
            )
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).disjoint = true;
        self
    }

    #[must_use]
    pub fn erase(self) -> PwQPolynomialFold<Dyn> {
        self.retype()
    }
}

impl<D> fmt::Debug for PwQPolynomialFold<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PwQPolynomialFold")
            .field("kind", &self.core.kind)
            .field("domain_space", &self.core.domain_space)
            .field("piece_count", &self.core.pieces.len())
            .finish_non_exhaustive()
    }
}

#[derive(Clone)]
struct UnionPwQPolynomialInner {
    parameter_space: Space,
    entries: Vec<PwQPolynomial<Dyn>>,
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the union.
    pub fn entry(&self, position: usize) -> &PwQPolynomial<Dyn> {
        self.0
            .entries
            .get(position)
            .expect("union quasi-polynomial entry out of bounds")
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = &PwQPolynomial<Dyn>> {
        self.0.entries.iter()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if contexts or parameter spaces differ, or the union already contains the value's tuple key.
    pub fn add_piece(mut self, value: PwQPolynomial<Dyn>) -> Self {
        validate_union_entry(&self.0.parameter_space, value.domain_space());
        assert!(
            !self.0.entries.iter().any(|entry| {
                tuples_match(
                    entry.domain_space(),
                    SpaceTuple::Set,
                    value.domain_space(),
                    SpaceTuple::Set,
                )
            }),
            "duplicate union quasi-polynomial tuple key"
        );
        crate::cow::make_mut(&mut self.0).entries.push(value);
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.parameter_space() == other.parameter_space()
            && self.len() == other.len()
            && self
                .entries()
                .zip(other.entries())
                .all(|(left, right)| left.plain_is_equal(right))
    }
}

impl std::ops::Add<PwQPolynomial<Dyn>> for UnionPwQPolynomial {
    type Output = Self;

    fn add(self, rhs: PwQPolynomial<Dyn>) -> Self::Output {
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
    entries: Vec<PwQPolynomialFold<Dyn>>,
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the union.
    pub fn entry(&self, position: usize) -> &PwQPolynomialFold<Dyn> {
        self.0
            .entries
            .get(position)
            .expect("union quasi-polynomial fold entry out of bounds")
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = &PwQPolynomialFold<Dyn>> {
        self.0.entries.iter()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if fold kinds, contexts, or parameter spaces differ, or the union already contains the value's tuple key.
    pub fn add_piece(mut self, value: PwQPolynomialFold<Dyn>) -> Self {
        assert_eq!(self.kind(), value.kind(), "fold-kind mismatch");
        validate_union_entry(&self.0.parameter_space, value.domain_space());
        assert!(
            !self.0.entries.iter().any(|entry| {
                tuples_match(
                    entry.domain_space(),
                    SpaceTuple::Set,
                    value.domain_space(),
                    SpaceTuple::Set,
                )
            }),
            "duplicate union fold tuple key"
        );
        crate::cow::make_mut(&mut self.0).entries.push(value);
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.kind() == other.kind()
            && self.parameter_space() == other.parameter_space()
            && self.len() == other.len()
            && self
                .entries()
                .zip(other.entries())
                .all(|(left, right)| left.plain_is_equal(right))
    }
}

impl std::ops::Add<PwQPolynomialFold<Dyn>> for UnionPwQPolynomialFold {
    type Output = Self;

    fn add(self, rhs: PwQPolynomialFold<Dyn>) -> Self::Output {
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

fn validate_union_entry(parameter_space: &Space, entry_space: &Space) {
    parameter_space.ctx().assert_same(entry_space.ctx());
    assert!(
        parameters_match(parameter_space, entry_space),
        "union polynomial parameter-space mismatch"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BasicSet, Constraint, IntVec};
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn set_space(ctx: &Context, dimensions: usize) -> SetSpace<Dyn> {
        SetSpace::try_from_space(Space::set(ctx, 0, dimensions)).expect("set space")
    }

    #[test]
    fn recursive_polynomials_and_terms_are_reconstructable() {
        let ctx = Context::new();
        let local = LocalSpace::from_space(Space::set(&ctx, 0, 2));
        let constant = QPolynomial::<Dyn>::constant(local.clone(), Val::from_fraction(&ctx, 3, 2));
        assert_eq!(constant.node_kind(), QPolynomialNodeKind::Constant);
        assert_eq!(
            constant.constant_value(),
            Some(Val::from_fraction(&ctx, 3, 2))
        );
        assert_eq!(constant.variable_position(), None);
        assert_eq!(constant.coefficient_count(), 0);

        let variable = QPolynomial::<Dyn>::variable(local.clone(), 0);
        assert_eq!(variable.node_kind(), QPolynomialNodeKind::Polynomial);
        assert_eq!(variable.variable_position(), Some(0));
        assert_eq!(variable.coefficient_count(), 2);
        assert_eq!(
            variable.coefficient(0).constant_value(),
            Some(Val::zero(&ctx))
        );
        assert_eq!(
            variable.coefficient(1).constant_value(),
            Some(Val::one(&ctx))
        );

        let zero = QPolynomial::<Dyn>::constant(local.clone(), Val::zero(&ctx));
        assert!(zero.is_zero());

        let recursive = QPolynomial::from_coefficients(
            local.clone(),
            1,
            vec![constant.clone(), variable.clone()],
        );
        assert_eq!(recursive.variable_position(), Some(1));
        assert!(recursive.coefficient(0).plain_is_equal(&constant));
        assert!(recursive.coefficient(1).plain_is_equal(&variable));

        let term = Term::<Dyn>::new(local.clone(), Val::from_fraction(&ctx, -5, 7), vec![2, 3]);
        assert_eq!(term.coefficient(), Val::from_fraction(&ctx, -5, 7));
        assert_eq!(term.exponents(), &[2, 3]);
        assert!(term.clone().plain_is_equal(&term));

        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = Term::<Dyn>::new(local.clone(), Val::one(&ctx), vec![1]);
            }))
            .is_err()
        );
        let nan = QPolynomial::<Dyn>::constant(local.clone(), Val::nan(&ctx));
        let infinity = QPolynomial::<Dyn>::constant(local.clone(), Val::pos_infinity(&ctx));
        let negative_infinity = QPolynomial::<Dyn>::constant(local, Val::neg_infinity(&ctx));
        assert!(nan.is_nan());
        assert!(!nan.plain_is_equal(&nan));
        assert!(infinity.is_infinite());
        assert!(negative_infinity.is_negative_infinite());

        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let map_local = LocalSpace::from_space(Space::map(&ctx, 0, 1, 1));
                let _ = QPolynomial::<Dyn>::constant(map_local, Val::zero(&ctx));
            }))
            .is_err()
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = QPolynomial::<crate::Fixed<(), 2>>::constant(
                    LocalSpace::from_space(Space::set(&ctx, 0, 1)),
                    Val::zero(&ctx),
                );
            }))
            .is_err()
        );
    }

    #[test]
    fn polynomial_folds_piecewise_forms_and_unions_retain_semantic_state() {
        let ctx = Context::new();
        let local = LocalSpace::from_space(Space::set(&ctx, 0, 1));
        let value = QPolynomial::<Dyn>::variable(local.clone(), 0);
        let fold = QPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1))
            .add_piece(value.clone())
            .add_piece(QPolynomial::constant(local.clone(), Val::from_i64(&ctx, 4)));
        assert_eq!(fold.kind(), FoldKind::Max);
        assert_eq!(fold.len(), 2);
        assert!(fold.at(0).plain_is_equal(&value));

        let positive = BasicSet::from_constraints(
            local.clone(),
            vec![Constraint::inequality(
                local.clone(),
                IntVec::from_i64(&ctx, [0, 1]),
            )],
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
                let _ = UnionPwQPolynomial::empty(Space::params(&ctx, 1))
                    .add_piece(piecewise.clone().erase());
            }))
            .is_err()
        );

        let union = UnionPwQPolynomial::empty(Space::params(&ctx, 0)).add_piece(piecewise.erase());
        assert_eq!(union.len(), 1);
        assert_eq!(union.entries().count(), 1);
        assert!(union.clone().plain_is_equal(&union));

        let union_fold = UnionPwQPolynomialFold::empty(FoldKind::Max, Space::params(&ctx, 0))
            .add_piece(piecewise_fold.erase());
        assert_eq!(union_fold.kind(), FoldKind::Max);
        assert_eq!(union_fold.entries().count(), 1);
        assert!(union_fold.clone().plain_is_equal(&union_fold));
    }
}
