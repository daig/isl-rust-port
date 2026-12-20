use super::{bernstein, dim_size, range, set_space};
use crate::aff::scalar_expression_space;
use crate::math::morph::Morph;
use crate::relation::RelationCore;
use crate::{
    BasicMap, BasicSet, BoundAlgorithm, FoldKind, LimitResult, PwQPolynomial, PwQPolynomialFold,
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

    pub(super) fn add(&mut self, value: PwQPolynomialFold, tight: bool) -> LimitResult<()> {
        self.tight.ctx().assert_same(value.ctx());
        let destination = if tight {
            &mut self.tight
        } else {
            &mut self.loose
        };
        *destination = destination.clone().fold(value)?;
        Ok(())
    }

    pub(super) fn add_guarded(
        &mut self,
        domain: BasicSet,
        qp: QPolynomial,
        tight: bool,
    ) -> LimitResult<()> {
        self.tight.ctx().assert_same(domain.ctx());
        self.tight.ctx().assert_same(qp.ctx());
        self.tight.ctx().check_tick()?;
        self.add(constant_bound(domain, qp, self.kind())?, tight)
    }

    pub(super) fn finish(self) -> LimitResult<(PwQPolynomialFold, bool)> {
        if self.tight.covers(&self.loose)? {
            Ok((self.tight, true))
        } else {
            Ok((self.loose.fold(self.tight)?, false))
        }
    }

    fn merge(&mut self, other: Self) -> LimitResult<()> {
        self.tight.ctx().assert_same(other.tight.ctx());
        self.add(other.loose, false)?;
        self.add(other.tight, true)
    }

    fn map(
        self,
        mut f: impl FnMut(PwQPolynomialFold) -> LimitResult<PwQPolynomialFold>,
    ) -> LimitResult<Self> {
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
) -> LimitResult<PwQPolynomialFold> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    let domain = domain.params()?;
    let qp = qp.project_domain_on_params()?;
    PwQPolynomialFold::checked_from_piece(
        Set::from_basic_set(domain),
        QPolynomialFold::from_qpolynomial(kind, qp),
    )
}

fn affine_bound(
    domain: BasicSet,
    qp: QPolynomial,
    kind: FoldKind,
) -> LimitResult<PwQPolynomialFold> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    if qp.is_nan() {
        return constant_bound(domain, qp, kind);
    }
    let affine = qp.checked_as_aff()?;
    let denominator = affine.denominator().expect("non-finite affine bound");
    let affine = affine.scale_val(&denominator);
    let range = Set::from_basic_set(
        BasicMap::from_aff(affine)?
            .intersect_domain(domain)?
            .range()?,
    );
    let optimum = if kind == FoldKind::Min {
        range
            .lexmin_pw_multi_aff()
            .map_err(crate::LexOptError::bounded)?
    } else {
        range
            .lexmax_pw_multi_aff()
            .map_err(crate::LexOptError::bounded)?
    };
    let value = optimum.pw_aff_at(0)?.scale_down_val(denominator)?;
    Ok(PwQPolynomialFold::from_pw_qpolynomial(
        kind,
        PwQPolynomial::from_pw_aff(value),
    ))
}

fn compressed_bound(domain: BasicSet, qp: QPolynomial, bounds: &mut Bounds) -> LimitResult<()> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    if qp.degree()? <= 0 {
        return bounds.add_guarded(domain, qp, true);
    }
    if domain.ctx().bound_algorithm() == BoundAlgorithm::Range || !domain.is_bounded()? {
        return range::bound_on_domain(domain, qp, bounds);
    }
    let (result, tight) = bernstein::bound_on_domain(domain, qp, bounds.kind())?;
    bounds.add(result, tight)
}

fn guarded_bound(domain: BasicSet, qp: QPolynomial, bounds: &mut Bounds) -> LimitResult<()> {
    domain.ctx().assert_same(qp.ctx());
    let ctx = domain.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    let domain = domain.detect_equalities()?;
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
    bounds.merge(sub.map(|value| value.try_morph_domain(&morph))?)
}

fn unwrap_bound(
    domain: BasicSet,
    qp: QPolynomial,
    target: &Space,
    wrapping: bool,
    bounds: &mut Bounds,
    f: impl FnOnce(BasicSet, QPolynomial, &mut Bounds) -> LimitResult<()>,
) -> LimitResult<()> {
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
        .checked_move_dims(SetDim::Param, n_param, SetDim::Set, ..n_input)?
        .reset_domain_space(domain.space().clone());
    let mut sub = Bounds::new(bounds.kind(), domain.space().clone().params());
    f(domain, qp, &mut sub)?;
    bounds.merge(sub.map(|value| {
        if n_input == 0 {
            return value.reset_domain_space(target.clone());
        }
        value
            .checked_move_dims(SetDim::Set, 0, SetDim::Param, n_param..)?
            .reset_domain_space(target.clone())
    })?)
}

impl PwQPolynomialFold {
    /// Compute the bound and report whether it is tight.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn bound(self) -> LimitResult<(Self, bool)> {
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
            return Ok((self.reset_space(scalar_expression_space(target))?, true));
        }
        let mut bounds = Bounds::new(self.kind(), target.clone());
        self.foreach_lifted_piece(|domain, fold| {
            for basic in domain.make_disjoint()?.basic_sets() {
                self.ctx().check_tick()?;
                fold.foreach_qpolynomial(|qp| {
                    if qp.checked_isa_aff()? && basic.is_bounded()? {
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
                    qp.as_polynomial_on_domain(&basic, |domain, qp| {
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
    /// Compute the bound and report whether it is tight.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn bound(self, kind: FoldKind) -> LimitResult<(PwQPolynomialFold, bool)> {
        self.ctx().check_tick()?;
        PwQPolynomialFold::from_pw_qpolynomial(kind, self).bound()
    }
}

impl UnionPwQPolynomial {
    /// Compute the bound and report whether it is tight.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    #[track_caller]
    pub fn bound(self, kind: FoldKind) -> LimitResult<(UnionPwQPolynomialFold, bool)> {
        self.ctx().check_tick()?;
        let mut result = UnionPwQPolynomialFold::empty(kind, self.parameter_space().clone());
        let mut tight = true;
        for entry in self.entries() {
            self.ctx().check_tick()?;
            let (bound, exact) = entry.bound(kind)?;
            result = result.fold_pw_qpolynomial_fold(bound)?;
            tight &= exact;
        }
        Ok((result, tight))
    }
}

impl QPolynomial {
    pub(super) fn try_morph_domain(self, morph: &Morph) -> LimitResult<Self> {
        self.ctx().assert_same(morph.dom.space().ctx());
        self.ctx().check_tick()?;
        assert!(
            self.domain_space() == morph.dom.space(),
            "polynomial and morphism domain spaces differ"
        );
        self.apply_inverse_matrix(morph.ran.space().clone(), &morph.inv)
    }
}

impl PwQPolynomialFold {
    fn try_morph_domain(self, morph: &Morph) -> LimitResult<Self> {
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
            result = result.add_disjoint(Self::checked_from_piece(domain, transformed)?)?;
        }
        Ok(result)
    }
}
