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

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        !self.is_nan()
            && !other.is_nan()
            && self.local_space().plain_is_equal(other.local_space())
            && self.core.node == other.core.node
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
        self.local_space().plain_is_equal(other.local_space())
            && self.core.coefficient == other.core.coefficient
            && self.core.exponents == other.core.exponents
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
    views: OnceCell<Vec<QPolynomial<'id, D>>>,
}

impl<'id, D> Clone for QPolynomialFold<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<'id, D> QPolynomialFold<'id, D> {
    fn retype<T>(self) -> QPolynomialFold<'id, T> {
        QPolynomialFold {
            core: self.core,
            views: OnceCell::new(),
        }
    }
}

impl<'id, D: TupleSpec> QPolynomialFold<'id, D> {
    fn views(&self) -> &[QPolynomial<'id, D>] {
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
    pub fn empty(kind: FoldKind, space: SetSpace<'id, D>) -> Self {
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the fold.
    pub fn at(&self, position: usize) -> &QPolynomial<'id, D> {
        self.views()
            .get(position)
            .expect("quasi-polynomial fold position out of bounds")
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &QPolynomial<'id, D>> {
        self.views().iter()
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

struct PwQPolynomialPiece<'id, D> {
    domain: Set<'id, D>,
    value: QPolynomial<'id, D>,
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
    views: OnceCell<Vec<PwQPolynomialPiece<'id, D>>>,
}

impl<'id, D> Clone for PwQPolynomial<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<'id, D> PwQPolynomial<'id, D> {
    fn retype<T>(self) -> PwQPolynomial<'id, T> {
        PwQPolynomial {
            core: self.core,
            views: OnceCell::new(),
        }
    }
}

impl<'id, D: TupleSpec> PwQPolynomial<'id, D> {
    fn views(&self) -> &[PwQPolynomialPiece<'id, D>] {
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
    pub fn empty(space: SetSpace<'id, D>) -> Self {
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

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (&Set<'id, D>, &QPolynomial<'id, D>)> {
        self.views()
            .iter()
            .map(|piece| (&piece.domain, &piece.value))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the piece list.
    pub fn piece(&self, position: usize) -> (&Set<'id, D>, &QPolynomial<'id, D>) {
        let piece = self
            .views()
            .get(position)
            .expect("piecewise quasi-polynomial position out of bounds");
        (&piece.domain, &piece.value)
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

struct PwQPolynomialFoldPiece<'id, D> {
    domain: Set<'id, D>,
    value: QPolynomialFold<'id, D>,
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
    views: OnceCell<Vec<PwQPolynomialFoldPiece<'id, D>>>,
}

impl<'id, D> Clone for PwQPolynomialFold<'id, D> {
    fn clone(&self) -> Self {
        Self {
            core: Rc::clone(&self.core),
            views: OnceCell::new(),
        }
    }
}
impl<'id, D> PwQPolynomialFold<'id, D> {
    fn retype<T>(self) -> PwQPolynomialFold<'id, T> {
        PwQPolynomialFold {
            core: self.core,
            views: OnceCell::new(),
        }
    }
}

impl<'id, D: TupleSpec> PwQPolynomialFold<'id, D> {
    fn views(&self) -> &[PwQPolynomialFoldPiece<'id, D>] {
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
    pub fn empty(kind: FoldKind, space: SetSpace<'id, D>) -> Self {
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

    pub fn pieces(
        &self,
    ) -> impl ExactSizeIterator<Item = (&Set<'id, D>, &QPolynomialFold<'id, D>)> {
        self.views()
            .iter()
            .map(|piece| (&piece.domain, &piece.value))
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the piece list.
    pub fn piece(&self, position: usize) -> (&Set<'id, D>, &QPolynomialFold<'id, D>) {
        let piece = self
            .views()
            .get(position)
            .expect("piecewise quasi-polynomial fold position out of bounds");
        (&piece.domain, &piece.value)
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the union.
    pub fn entry(&self, position: usize) -> &PwQPolynomial<'id, Dyn> {
        self.0
            .entries
            .get(position)
            .expect("union quasi-polynomial entry out of bounds")
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = &PwQPolynomial<'id, Dyn>> {
        self.0.entries.iter()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if parameter spaces differ or the union already contains the value's tuple key.
    pub fn add_piece(mut self, value: PwQPolynomial<'id, Dyn>) -> Self {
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
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the union.
    pub fn entry(&self, position: usize) -> &PwQPolynomialFold<'id, Dyn> {
        self.0
            .entries
            .get(position)
            .expect("union quasi-polynomial fold entry out of bounds")
    }

    #[must_use]
    pub fn entries(&self) -> impl ExactSizeIterator<Item = &PwQPolynomialFold<'id, Dyn>> {
        self.0.entries.iter()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if fold kinds or parameter spaces differ, or the union already contains the value's tuple key.
    pub fn add_piece(mut self, value: PwQPolynomialFold<'id, Dyn>) -> Self {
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

fn validate_union_entry<'id>(parameter_space: &Space<'id>, entry_space: &Space<'id>) {
    assert!(
        parameters_match(parameter_space, entry_space),
        "union polynomial parameter-space mismatch"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BasicSet, Constraint};
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn set_space<'id>(ctx: &Context<'id>, dimensions: usize) -> SetSpace<'id, Dyn> {
        SetSpace::try_from_space(ctx.set_space(0, dimensions)).expect("set space")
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
            assert!(fold.at(0).plain_is_equal(&value));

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
}
