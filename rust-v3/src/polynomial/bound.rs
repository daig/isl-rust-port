use super::{bernstein, dim_size, invalid, range, set_space};
use crate::aff::scalar_expression_space;
use crate::math::{morph::Morph, subtract::operation};
use crate::relation::RelationCore;
use crate::{
    BasicMap, BasicSet, BoundAlgorithm, FoldKind, IslResult, PwQPolynomial, PwQPolynomialFold,
    QPolynomial, QPolynomialFold, Set, SetDim, Space, SpaceDim, UnionPwQPolynomial,
    UnionPwQPolynomialFold,
};

pub(super) struct Bounds {
    loose: PwQPolynomialFold,
    tight: PwQPolynomialFold,
}

impl Bounds {
    pub(super) fn new(kind: FoldKind, domain_space: Space) -> Self {
        let empty = PwQPolynomialFold::empty(kind, set_space(domain_space));
        Self {
            loose: empty.clone(),
            tight: empty,
        }
    }

    pub(super) fn kind(&self) -> FoldKind {
        self.tight.kind()
    }

    pub(super) fn add(&mut self, value: PwQPolynomialFold, tight: bool) -> IslResult<()> {
        self.tight.ctx().assert_same(value.ctx());
        let destination = if tight {
            &mut self.tight
        } else {
            &mut self.loose
        };
        *destination = destination.clone().try_fold(value)?;
        Ok(())
    }

    pub(super) fn add_guarded(
        &mut self,
        domain: BasicSet,
        qp: QPolynomial,
        tight: bool,
    ) -> IslResult<()> {
        self.tight.ctx().assert_same(domain.ctx());
        self.tight.ctx().assert_same(qp.ctx());
        self.tight.ctx().check_tick()?;
        self.add(constant_bound(domain, qp, self.kind())?, tight)
    }

    pub(super) fn finish(self) -> IslResult<(PwQPolynomialFold, bool)> {
        if self.tight.try_covers(&self.loose)? {
            Ok((self.tight, true))
        } else {
            Ok((self.loose.try_fold(self.tight)?, false))
        }
    }

    fn merge(&mut self, other: Self) -> IslResult<()> {
        self.tight.ctx().assert_same(other.tight.ctx());
        self.add(other.loose, false)?;
        self.add(other.tight, true)
    }

    fn try_map(
        self,
        mut f: impl FnMut(PwQPolynomialFold) -> IslResult<PwQPolynomialFold>,
    ) -> IslResult<Self> {
        Ok(Self {
            loose: f(self.loose)?,
            tight: f(self.tight)?,
        })
    }
}

pub(super) fn constant_bound(
    domain: BasicSet,
    qp: QPolynomial,
    kind: FoldKind,
) -> IslResult<PwQPolynomialFold> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    let domain = domain.try_params()?;
    let qp = qp.try_project_domain_on_params()?;
    PwQPolynomialFold::try_from_piece(
        Set::from_basic_set(domain),
        QPolynomialFold::from_qpolynomial(kind, qp),
    )
}

fn affine_bound(domain: BasicSet, qp: QPolynomial, kind: FoldKind) -> IslResult<PwQPolynomialFold> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    if qp.is_nan() {
        return constant_bound(domain, qp, kind);
    }
    let affine = qp.try_as_aff()?;
    let denominator = affine
        .denominator()
        .ok_or_else(|| invalid("non-finite affine bound"))?;
    let affine = affine.try_scale_val(&denominator)?;
    let range = Set::from_basic_set(
        BasicMap::try_from_aff(affine)?
            .try_intersect_domain(domain)?
            .try_range()?,
    );
    let optimum = if kind == FoldKind::Min {
        range.try_lexmin_pw_multi_aff()?
    } else {
        range.try_lexmax_pw_multi_aff()?
    };
    let value = optimum.try_pw_aff_at(0)?.try_scale_down_val(denominator)?;
    PwQPolynomialFold::try_from_pw_qpolynomial(kind, PwQPolynomial::try_from_pw_aff(value)?)
}

fn compressed_bound(domain: BasicSet, qp: QPolynomial, bounds: &mut Bounds) -> IslResult<()> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    if qp.try_degree()? <= 0 {
        return bounds.add_guarded(domain, qp, true);
    }
    if domain.ctx().bound_algorithm() == BoundAlgorithm::Range || !domain.try_is_bounded()? {
        return range::bound_on_domain(domain, qp, bounds);
    }
    let (result, tight) = bernstein::bound_on_domain(domain, qp, bounds.kind())?;
    bounds.add(result, tight)
}

fn guarded_bound(domain: BasicSet, qp: QPolynomial, bounds: &mut Bounds) -> IslResult<()> {
    domain.ctx().assert_same(qp.ctx());
    let ctx = domain.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    let domain = domain.try_detect_equalities()?;
    if domain.n_equality() == 0 {
        return compressed_bound(domain, qp, bounds);
    }
    let core = domain.into_core();
    let morph = Morph::full_compression(core.clone(), ctx.gbr(), tick)?;
    let domain = BasicSet::from_core(morph.apply_basic_set(core, tick)?);
    let qp = qp.try_morph_domain(&morph)?;
    let mut sub = Bounds::new(bounds.kind(), qp.domain_space().clone().params());
    compressed_bound(domain, qp, &mut sub)?;
    let morph = morph.dom_params(tick)?.ran_params(tick)?.inverse();
    bounds.merge(sub.try_map(|value| value.try_morph_domain(&morph))?)
}

fn unwrap_bound(
    domain: BasicSet,
    qp: QPolynomial,
    target: &Space,
    wrapping: bool,
    bounds: &mut Bounds,
    f: impl FnOnce(BasicSet, QPolynomial, &mut Bounds) -> IslResult<()>,
) -> IslResult<()> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().assert_same(target.ctx());
    domain.ctx().check_tick()?;
    if !wrapping {
        return f(domain, qp, bounds);
    }
    let n_param = target.n_param();
    let n_input = dim_size(target, SetDim::Set);
    let mut core = domain.into_core();
    RelationCore::replace_space(&mut core, qp.domain_space().clone());
    let domain =
        BasicSet::from_core(core).move_dims((SetDim::Param, n_param), (SetDim::Set, 0), n_input);
    let qp = qp
        .try_move_dims(SetDim::Param, n_param, SetDim::Set, ..n_input)?
        .reset_domain_space(domain.space().clone());
    let mut sub = Bounds::new(bounds.kind(), domain.space().clone().params());
    f(domain, qp, &mut sub)?;
    bounds.merge(sub.try_map(|value| {
        if n_input == 0 {
            return value.try_reset_domain_space(target.clone());
        }
        value
            .try_move_dims(SetDim::Set, 0, SetDim::Param, n_param..)?
            .try_reset_domain_space(target.clone())
    })?)
}

impl PwQPolynomialFold {
    operation!(bound, try_bound, (Self, bool));

    /// Compute the bound and report whether it is tight.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_bound(self) -> IslResult<(Self, bool)> {
        self.ctx().check_tick()?;
        let original = self.domain_space();
        let wrapping = original.is_wrapping();
        let (n_var, target) = if wrapping {
            let map = set_space(original.clone()).unwrap();
            let n_var = map.as_space().dim(SpaceDim::Out).unwrap_or(0);
            (n_var, map.domain().into_space())
        } else {
            (dim_size(original, SetDim::Set), original.clone().params())
        };
        if n_var == 0 {
            return Ok((self.try_reset_space(scalar_expression_space(target))?, true));
        }
        let mut bounds = Bounds::new(self.kind(), target.clone());
        self.try_foreach_lifted_piece(|domain, fold| {
            for basic in domain.try_make_disjoint()?.basic_sets() {
                self.ctx().check_tick()?;
                fold.try_foreach_qpolynomial(|qp| {
                    if qp.try_isa_aff()? && basic.try_is_bounded()? {
                        return unwrap_bound(
                            basic.clone(),
                            qp,
                            &target,
                            wrapping,
                            &mut bounds,
                            |domain, qp, bounds| {
                                bounds.add(affine_bound(domain, qp, bounds.kind())?, true)
                            },
                        );
                    }
                    qp.try_as_polynomial_on_domain(&basic, |domain, qp| {
                        unwrap_bound(domain, qp, &target, wrapping, &mut bounds, guarded_bound)
                    })
                })?;
            }
            Ok(())
        })?;
        bounds.finish()
    }
}

impl PwQPolynomial {
    #[must_use]
    /// Compute the bound and report whether it is tight.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn bound(self, kind: FoldKind) -> (PwQPolynomialFold, bool) {
        self.try_bound(kind)
            .expect("piecewise polynomial bound failed")
    }

    /// Compute the bound and report whether it is tight.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_bound(self, kind: FoldKind) -> IslResult<(PwQPolynomialFold, bool)> {
        self.ctx().check_tick()?;
        PwQPolynomialFold::try_from_pw_qpolynomial(kind, self)?.try_bound()
    }
}

impl UnionPwQPolynomial {
    #[must_use]
    /// Compute the bound and report whether it is tight.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn bound(self, kind: FoldKind) -> (UnionPwQPolynomialFold, bool) {
        self.try_bound(kind).expect("union polynomial bound failed")
    }

    /// Compute the bound and report whether it is tight.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_bound(self, kind: FoldKind) -> IslResult<(UnionPwQPolynomialFold, bool)> {
        self.ctx().check_tick()?;
        let mut result = UnionPwQPolynomialFold::empty(kind, self.parameter_space().clone());
        let mut tight = true;
        for entry in self.entries() {
            self.ctx().check_tick()?;
            let (bound, exact) = entry.try_bound(kind)?;
            result = result.try_fold_pw_qpolynomial_fold(bound)?;
            tight &= exact;
        }
        Ok((result, tight))
    }
}

impl QPolynomial {
    pub(super) fn try_morph_domain(self, morph: &Morph) -> IslResult<Self> {
        self.ctx().assert_same(morph.dom.space().ctx());
        self.ctx().check_tick()?;
        if self.domain_space() != morph.dom.space() {
            return Err(invalid("polynomial and morphism domain spaces differ"));
        }
        self.apply_inverse_matrix(morph.ran.space().clone(), &morph.inv)
    }
}

impl PwQPolynomialFold {
    fn try_morph_domain(self, morph: &Morph) -> IslResult<Self> {
        self.ctx().assert_same(morph.dom.space().ctx());
        let ctx = self.ctx().clone();
        let mut result = Self::empty(self.kind(), set_space(morph.ran.space().clone()));
        for (domain, fold) in self.pieces() {
            ctx.check_tick()?;
            let domain =
                Set::from_core(morph.apply_set(domain.into_core(), &mut || ctx.check_tick())?);
            let mut transformed =
                QPolynomialFold::empty(fold.kind(), set_space(morph.ran.space().clone()));
            for qp in fold.iter() {
                ctx.check_tick()?;
                transformed = transformed.add_piece(qp.try_morph_domain(morph)?);
            }
            result = result.try_add_disjoint(Self::try_from_piece(domain, transformed)?)?;
        }
        Ok(result)
    }
}
