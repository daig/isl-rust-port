use super::build::{intersect_domain, set_space};
use super::{AstBuild, AstExpr, AstOp};
use crate::int::Int;
use crate::{
    Aff, BasicSet, Constraint, ConstraintKind, IntVec, IslError, IslResult, LocalSpace, MultiPwAff,
    PwAff, PwMultiAff, Set, Space, SpaceDim, SpaceTuple, Val,
};

fn invalid(message: &str) -> IslError {
    IslError::Invalid(message.into())
}

fn from_row(local: &LocalSpace, row: Vec<Int>) -> Aff {
    Aff::from_coefficients(local.clone(), 1, IntVec::from_ints(local.ctx(), row))
}

fn zero(expr: &AstExpr) -> bool {
    expr.integer_val().is_some_and(Val::is_zero)
}

fn add(left: AstExpr, right: AstExpr) -> AstExpr {
    if zero(&left) {
        right
    } else if zero(&right) {
        left
    } else {
        left.add(right)
    }
}

fn sub(left: AstExpr, right: AstExpr) -> AstExpr {
    if zero(&right) {
        left
    } else if zero(&left) {
        right.neg()
    } else {
        left.sub(right)
    }
}

fn scale(expr: AstExpr, coefficient: Int) -> AstExpr {
    match coefficient.to_i64() {
        Some(1) => expr,
        Some(-1) => expr.neg(),
        _ => AstExpr::integer(Val::from_integer(expr.ctx(), coefficient)).mul(expr),
    }
}

fn add_term(expression: AstExpr, term: AstExpr, coefficient: Int) -> AstExpr {
    if coefficient < Int::zero() && !zero(&expression) {
        sub(expression, scale(term, -coefficient))
    } else {
        add(expression, scale(term, coefficient))
    }
}

fn add_integer(expression: AstExpr, constant: Int) -> AstExpr {
    if constant < Int::zero() && !zero(&expression) {
        let magnitude = Val::from_integer(expression.ctx(), -constant);
        expression.sub(AstExpr::integer(magnitude))
    } else {
        let value = Val::from_integer(expression.ctx(), constant);
        add(expression, AstExpr::integer(value))
    }
}

fn finite(aff: &Aff) -> IslResult<(&Int, &[Int])> {
    aff.finite_parts()
        .ok_or_else(|| invalid("cannot lower a non-finite affine expression"))
}

fn div_parts(local: &LocalSpace, position: usize) -> IslResult<(Aff, Int)> {
    if !local.div_is_known(position) {
        return Err(invalid("AST expression contains an unknown local division"));
    }
    let div = local.div(position);
    let (denominator, row) = finite(&div)?;
    Ok((
        from_row(div.local_space(), row.to_vec()),
        denominator.clone(),
    ))
}

fn shift(aff: Aff, constant: Int) -> IslResult<Aff> {
    let value = Val::from_integer(aff.ctx(), constant);
    aff.try_add_constant_val(value)
}

fn oppose(aff: Aff, denominator: &Int) -> IslResult<Aff> {
    shift(aff.try_scale_val(-1)?, denominator - &Int::one())
}

impl AstBuild {
    fn integer(&self, value: Int) -> AstExpr {
        AstExpr::integer(Val::from_integer(self.ctx(), value))
    }

    fn lower_division(&self, op: AstOp, numerator: &Aff, denominator: Int) -> IslResult<AstExpr> {
        Ok(AstExpr::operation(
            op,
            vec![self.lower_aff(numerator)?, self.integer(denominator)],
        ))
    }

    fn aff_nonnegative(&self, aff: &Aff) -> IslResult<bool> {
        let negative = Set::from_basic_set(aff.clone().try_neg_basic_set()?);
        intersect_domain(negative, self.context().clone())?.try_is_empty()
    }

    fn division_term(
        &self,
        local: &LocalSpace,
        position: usize,
        coefficient: &mut Int,
        constant: &mut Int,
    ) -> IslResult<AstExpr> {
        let (mut numerator, denominator) = div_parts(local, position)?;
        let mut operator = AstOp::FloorDivQ;
        if self.ctx().ast_build_prefer_pdiv() {
            if self.aff_nonnegative(&numerator)? {
                operator = AstOp::PositiveDivQ;
            } else {
                let opposite = oppose(numerator.clone(), &denominator)?;
                if self.aff_nonnegative(&opposite)? {
                    *coefficient = -&*coefficient;
                    numerator = opposite;
                    operator = AstOp::PositiveDivQ;
                } else if let Some(amount) =
                    self.division_shift(&numerator, &denominator, coefficient, constant)?
                {
                    *constant -= &(&*coefficient * &amount);
                    numerator = shift(numerator, &denominator * &amount)?;
                    operator = AstOp::PositiveDivQ;
                }
            }
        }
        self.lower_division(operator, &numerator, denominator)
    }

    fn division_shift(
        &self,
        numerator: &Aff,
        denominator: &Int,
        coefficient: &Int,
        constant: &Int,
    ) -> IslResult<Option<Int>> {
        if constant.cmp(&Int::zero()) != coefficient.cmp(&Int::zero()) {
            return Ok(None);
        }
        let available = constant.div_floor(coefficient);
        if available.is_zero()
            || !self.aff_nonnegative(&shift(numerator.clone(), denominator * &available)?)?
        {
            return Ok(None);
        }
        let domain = intersect_domain(
            Set::universe(set_space(numerator.local_space().space())?),
            self.context().clone(),
        )?;
        let minimum = domain.try_min_val(numerator)?;
        let (value, unit) = minimum
            .finite_parts()
            .ok_or_else(|| invalid("cannot determine minimum of division numerator"))?;
        Ok(Some((-value).div_ceil(&(denominator * unit))))
    }

    fn lower_terms(
        &self,
        mut expression: AstExpr,
        local: &LocalSpace,
        coefficients: &[Int],
        constant: &mut Int,
    ) -> IslResult<AstExpr> {
        let space = local.space();
        for (position, coefficient) in coefficients.iter().enumerate() {
            self.ctx().check_tick()?;
            if coefficient.is_zero() {
                continue;
            }
            let mut coefficient = coefficient.clone();
            let term = if position >= space.total_dim() {
                self.division_term(
                    local,
                    position - space.total_dim(),
                    &mut coefficient,
                    constant,
                )?
            } else {
                let id = if position < space.n_param() {
                    space.dim_id(SpaceDim::Param, position)
                } else {
                    self.iterators().get(position - space.n_param())
                };
                AstExpr::identifier(
                    id.cloned()
                        .ok_or_else(|| invalid("unnamed AST dimension"))?,
                )
            };
            expression = add_term(expression, term, coefficient);
        }
        Ok(expression)
    }

    pub(super) fn lower_aff(&self, aff: &Aff) -> IslResult<AstExpr> {
        self.ctx().assert_same(aff.ctx());
        self.ctx().check_tick()?;
        let (denominator, coefficients) = finite(aff)?;
        let local = aff.local_space();
        let mut integer = Vec::with_capacity(coefficients.len());
        let mut rational = Vec::with_capacity(coefficients.len());
        for coefficient in coefficients {
            self.ctx().check_tick()?;
            if coefficient.mod_floor(denominator).is_zero() {
                integer.push(coefficient / denominator);
                rational.push(Int::zero());
            } else {
                integer.push(Int::zero());
                rational.push(coefficient.clone());
            }
        }
        let zero = self.integer(Int::zero());
        let start = if denominator == &Int::one() {
            zero.clone()
        } else {
            let numerator = from_row(local, rational);
            self.lower_division(AstOp::Div, &numerator, denominator.clone())?
        };
        let mut modulos = Modulos {
            positive: start,
            negative: zero,
            affine: from_row(local, integer),
        };
        self.extract_modulos(&mut modulos)?;
        let (_, coefficients) = finite(&modulos.affine)?;
        let mut constant = coefficients[0].clone();
        let expression = self.lower_terms(
            sub(modulos.positive, modulos.negative),
            modulos.affine.local_space(),
            &coefficients[1..],
            &mut constant,
        )?;
        Ok(add_integer(expression, constant))
    }

    fn extract_modulos(&self, result: &mut Modulos) -> IslResult<()> {
        if !self.ctx().ast_build_prefer_pdiv() {
            return Ok(());
        }
        let (_, row) = finite(&result.affine)?;
        let local = result.affine.local_space();
        let first = 1 + local.space().total_dim();
        let mut row = row.to_vec();
        let mut correction: Option<Aff> = None;
        for (index, coefficient) in row[first..].iter_mut().enumerate() {
            self.ctx().check_tick()?;
            if coefficient.abs() <= Int::one() {
                continue;
            }
            let (numerator, denominator) = div_parts(local, index)?;
            if !coefficient.mod_floor(&denominator).is_zero() {
                continue;
            }
            let Some((mut term, mut argument, mut sign)) =
                self.modulo_argument(numerator, &denominator)?
            else {
                continue;
            };
            if denominator == Int::from_i64(2) && finite(&argument)?.1[0] == Int::from_i64(-1) {
                term = oppose(term, &denominator)?;
                sign = -sign;
                argument = shift(argument, Int::one())?;
            }
            let factor = &(&*coefficient / &denominator) * &Int::from_i64(sign);
            let expr = self.lower_division(AstOp::PositiveDivR, &argument, denominator)?;
            let expr = scale(expr, factor.abs());
            let target = if factor > Int::zero() {
                &mut result.negative
            } else {
                &mut result.positive
            };
            *target = add(target.clone(), expr);
            *coefficient = Int::zero();
            let factor = Val::from_integer(self.ctx(), factor);
            let term = term.try_scale_val(factor)?;
            correction = Some(match correction {
                Some(previous) => previous.try_add(term)?,
                None => term,
            });
        }
        if let Some(correction) = correction {
            result.affine = from_row(local, row).try_add(correction)?;
        }
        Ok(())
    }

    fn modulo_argument(
        &self,
        numerator: Aff,
        denominator: &Int,
    ) -> IslResult<Option<(Aff, Aff, i64)>> {
        if let Some((mut candidate, sign)) = self.modulo_constraint(&numerator, denominator)? {
            let term = if sign < 0 {
                oppose(numerator, denominator)?
            } else {
                numerator
            };
            let constant = &finite(&candidate)?.1[0];
            let delta = (&finite(&term)?.1[0] - constant).mod_floor(denominator);
            let shifted = constant + &delta;
            let multiples = shifted.div_ceil(denominator);
            let delta = if multiples < Int::zero() {
                &delta - &(&multiples * denominator)
            } else {
                delta
            };
            candidate = shift(candidate, delta)?;
            return Ok(Some((term, candidate, sign)));
        }
        if self.aff_nonnegative(&numerator)? {
            return Ok(Some((numerator.clone(), numerator, 1)));
        }
        let opposite = oppose(numerator, denominator)?;
        if self.aff_nonnegative(&opposite)? {
            return Ok(Some((opposite.clone(), opposite, -1)));
        }
        Ok(None)
    }

    fn modulo_constraint(
        &self,
        numerator: &Aff,
        denominator: &Int,
    ) -> IslResult<Option<(Aff, i64)>> {
        let local = numerator.local_space();
        let (_, target) = finite(numerator)?;
        let end = 1 + local.space().total_dim();
        if target[end..].iter().any(|v| !v.is_zero()) {
            return Ok(None);
        }
        let domain = intersect_domain(
            Set::universe(set_space(local.space())?),
            self.context().clone(),
        )?;
        let hull = domain
            .try_simple_hull()?
            .try_remove_divs()?
            .try_remove_redundancies()?;
        let mut best: Option<(Vec<Int>, i64)> = None;
        let mut partial: Option<Vec<Int>> = None;
        for constraint in hull.constraints() {
            self.ctx().check_tick()?;
            let candidate = constraint.coefficients().into_values();
            if candidate[0].abs() > Int::from_i64(1 << 15)
                || candidate[end..].iter().any(|v| !v.is_zero())
            {
                continue;
            }
            let Some((row, sign)) = check_modulo_candidate(
                &candidate[..end],
                &target[..end],
                denominator,
                &mut partial,
            ) else {
                continue;
            };
            if best
                .as_ref()
                .is_none_or(|(other, _)| row[0].cmp_abs(&other[0]).is_lt())
            {
                best = Some((row, sign));
            }
        }
        let local = LocalSpace::from(local.space().clone());
        Ok(best.map(|(row, sign)| (from_row(&local, row), sign)))
    }
}

struct Modulos {
    positive: AstExpr,
    negative: AstExpr,
    affine: Aff,
}

fn check_modulo_candidate(
    candidate: &[Int],
    target: &[Int],
    denominator: &Int,
    partial: &mut Option<Vec<Int>>,
) -> Option<(Vec<Int>, i64)> {
    let coefficients = candidate[1..].iter().zip(&target[1..]);
    if coefficients
        .clone()
        .all(|(a, b)| a.is_zero() == b.is_zero())
    {
        for sign in [1, -1] {
            if coefficients.clone().all(|(a, b)| {
                (a - &(b * &Int::from_i64(sign)))
                    .mod_floor(denominator)
                    .is_zero()
            }) {
                return Some((candidate.to_vec(), sign));
            }
        }
        return None;
    }

    let mut weight = None;
    for (i, (a, b)) in coefficients.enumerate() {
        if a.is_zero() {
            continue;
        }
        if partial.as_ref().is_some_and(|row| !row[i + 1].is_zero())
            || b.is_zero()
            || !b.mod_floor(a).is_zero()
        {
            return None;
        }
        let ratio = b / a;
        if ratio <= Int::zero() || weight.as_ref().is_some_and(|previous| *previous != ratio) {
            return None;
        }
        weight = Some(ratio);
    }
    let weight = weight?;
    let complete = partial.is_some();
    let row = partial.get_or_insert_with(|| vec![Int::zero(); target.len()]);
    for (coefficient, added) in row.iter_mut().zip(candidate) {
        *coefficient += &(added * &weight);
    }
    if complete && row[1..] == target[1..] {
        return partial.take().map(|row| (row, 1));
    }
    None
}

impl AstBuild {
    fn lower_constraint(&self, constraint: &Constraint) -> IslResult<AstExpr> {
        self.ctx().check_tick()?;
        let equal = constraint.kind() == ConstraintKind::Equality;
        let local = constraint.local_space();
        let row = constraint.coefficients().into_values();
        if equal && let Some(stride) = self.stride_condition(local, &row)? {
            return Ok(stride);
        }
        let mut modulos = Modulos {
            positive: self.integer(Int::zero()),
            negative: self.integer(Int::zero()),
            affine: from_row(local, row),
        };
        self.extract_modulos(&mut modulos)?;
        let local = modulos.affine.local_space();
        let (_, coefficients) = finite(&modulos.affine)?;
        let mut pos = Vec::new();
        let mut neg = Vec::new();
        for c in &coefficients[1..] {
            self.ctx().check_tick()?;
            pos.push(c.clone().max(Int::zero()));
            neg.push((-c).max(Int::zero()));
        }
        let mut constant = coefficients[0].clone();
        let mut left = self.lower_terms(modulos.positive, local, &pos, &mut constant)?;
        constant = -constant;
        let mut right = self.lower_terms(modulos.negative, local, &neg, &mut constant)?;
        constant = -constant;
        if zero(&left) || (!zero(&right) && constant > Int::zero()) {
            left = add_integer(left, constant);
        } else {
            right = add_integer(right, -constant);
        }
        if left.integer_val().is_some() && right.integer_val().is_none() {
            Ok(if equal {
                right.eq(left)
            } else {
                right.le(left)
            })
        } else {
            Ok(if equal {
                left.eq(right)
            } else {
                left.ge(right)
            })
        }
    }

    fn stride_condition(&self, local: &LocalSpace, row: &[Int]) -> IslResult<Option<AstExpr>> {
        let first = 1 + local.space().total_dim();
        for i in 0..local.n_div() {
            self.ctx().check_tick()?;
            let coefficient = &row[first + i];
            if coefficient.is_zero() {
                continue;
            }
            let (numerator, denominator) = div_parts(local, i)?;
            if coefficient.abs() != denominator {
                continue;
            }
            let (_, div_row) = finite(&numerator)?;
            let mut rest = row.to_vec();
            rest[first + i] = Int::zero();
            if !rest.iter().zip(div_row).all(|(a, b)| {
                if coefficient > &Int::zero() {
                    a == &-b
                } else {
                    a == b
                }
            }) {
                continue;
            }
            if rest[1..first].iter().all(|c| c <= &Int::zero()) {
                rest.iter_mut().for_each(Int::neg_assign);
            }
            let expr = self.lower_division(AstOp::ZeroDivR, &from_row(local, rest), denominator)?;
            return Ok(Some(expr.eq(self.integer(Int::zero()))));
        }
        Ok(None)
    }

    fn lower_basic_set(&self, basic: &BasicSet) -> IslResult<AstExpr> {
        let domain = intersect_domain(Set::from_basic_set(basic.clone()), self.context().clone())?;
        if domain.try_is_empty()? {
            return Ok(self.integer(Int::zero()));
        }
        let constraints = sort_constraints(basic.try_constraints_without_div_definitions()?);
        let mut build = self.clone();
        let mut expression: Option<AstExpr> = None;
        for constraint in constraints {
            self.ctx().check_tick()?;
            let next = build.lower_constraint(&constraint)?;
            let restriction = BasicSet::try_from_constraint(constraint)?;
            build = build.restrict_generated(Set::from_basic_set(restriction))?;
            expression = Some(match expression {
                None => next,
                Some(previous) => previous.and(next),
            });
        }
        Ok(expression.unwrap_or_else(|| self.integer(Int::one())))
    }

    pub(super) fn lower_set(&self, set: &Set) -> IslResult<AstExpr> {
        self.ctx().assert_same(set.ctx());
        self.ctx().check_tick()?;
        let mut domain = intersect_domain(Set::universe(set.set_space()), self.context().clone())?;
        let mut expression = self.integer(Int::zero());
        let mut basics = set.basic_sets().peekable();
        let mut initial = true;
        while let Some(basic) = basics.next() {
            self.ctx().check_tick()?;
            let original = Set::from_basic_set(basic.clone());
            let basic = if initial {
                initial = false;
                basic
            } else {
                basic.try_gist(domain.clone().try_simple_hull()?)?
            };
            let test = self.lower_basic_set(&basic)?;
            expression = match (zero(&expression), zero(&test)) {
                (true, _) => test,
                (_, true) => expression,
                _ => expression.or(test),
            };
            if basics.peek().is_some() {
                let remaining = domain.clone().try_subtract(original)?.try_simple_hull()?;
                domain = domain.try_intersect(Set::from_basic_set(remaining))?;
            }
        }
        Ok(expression)
    }

    /// Builds the condition that holds on the given set in the external schedule space.
    ///
    /// # Errors
    ///
    /// Returns an error if the set has an incompatible space or the operation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the set belongs to a different context.
    pub fn try_expr_from_set(&self, set: impl std::borrow::Borrow<Set>) -> IslResult<AstExpr> {
        let mut set = set.borrow().clone();
        self.ctx().assert_same(set.ctx());
        self.ctx().check_tick()?;
        if let Some(projection) = self.schedule_projection()? {
            set = set.try_preimage_multi_aff(projection)?;
        }
        set = set.try_compute_divs()?;
        if !set.space().is_params()
            && let Some(values) = &self.0.values
        {
            set = set.try_preimage_multi_aff(values.clone())?;
        }
        let set = if self.context().space().is_params() {
            set.try_gist_params(self.context().clone())?
        } else if set.space().is_params() {
            set.try_gist(self.context().clone().try_params()?)?
        } else {
            set.try_gist(self.context().clone())?
        };
        self.lower_set(&set)
    }

    /// Builds the condition that holds on the given set in the external schedule space.
    ///
    /// # Panics
    ///
    /// Panics if the set is incompatible or the operation is interrupted.
    #[must_use]
    #[track_caller]
    pub fn expr_from_set(&self, set: impl std::borrow::Borrow<Set>) -> AstExpr {
        self.try_expr_from_set(set).expect("AST condition from set")
    }
}

fn sort_constraints(constraints: Vec<Constraint>) -> Vec<Constraint> {
    let mut keyed: Vec<_> = constraints
        .into_iter()
        .map(|constraint| {
            let row = constraint.coefficients().into_values();
            let last = row.iter().skip(1).rposition(|v| !v.is_zero());
            let magnitude = last.map_or_else(Int::zero, |n| row[n + 1].abs());
            (constraint, (last, magnitude, row))
        })
        .collect();
    keyed.sort_by(|(left, a), (right, b)| {
        let left = left.local_space();
        let right = right.local_space();
        left.space()
            .cmp(right.space())
            .then_with(|| left.cmp_divisions(right))
            .then_with(|| a.cmp(b))
    });
    keyed
        .into_iter()
        .map(|(constraint, _)| constraint)
        .collect()
}

struct Piece {
    operator: Option<AstOp>,
    parts: Vec<(Set, Aff)>,
}

impl Piece {
    fn extend(&mut self, build: &AstBuild, domain: &Set, affine: &Aff) -> IslResult<bool> {
        if self.operator.is_none() {
            let (previous_domain, previous_affine) = &mut self.parts[0];
            let equal = affine.clone().try_eq_set(previous_affine.clone())?;
            let same_on_new = domain.try_is_subset(&equal)?;
            let same_on_old = !same_on_new && previous_domain.try_is_subset(&equal)?;
            if same_on_new || same_on_old {
                *previous_domain = previous_domain.clone().try_union(domain.clone())?;
                if same_on_old {
                    *previous_affine = affine.clone();
                }
                return Ok(true);
            }
        }
        if !build.ctx().ast_build_detect_min_max()
            || finite(affine)?.0 != &Int::one()
            || finite(&self.parts[0].1)?.0 != &Int::one()
        {
            return Ok(false);
        }
        for op in [AstOp::Min, AstOp::Max] {
            build.ctx().check_tick()?;
            if self.operator.is_none_or(|current| current == op)
                && self.extends_extremum(build, domain, affine, op)?
            {
                self.operator = Some(op);
                self.parts.push((domain.clone(), affine.clone()));
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn extends_extremum(
        &self,
        build: &AstBuild,
        domain: &Set,
        affine: &Aff,
        op: AstOp,
    ) -> IslResult<bool> {
        let domain = intersect_domain(domain.clone(), build.context().clone())?;
        let test = if op == AstOp::Min {
            Aff::try_ge_set
        } else {
            Aff::try_le_set
        };
        for (previous_domain, previous) in &self.parts {
            build.ctx().check_tick()?;
            let required = intersect_domain(previous_domain.clone(), build.context().clone())?;
            if !required.try_is_subset(&test(affine.clone(), previous.clone())?)?
                || !domain.try_is_subset(&test(previous.clone(), affine.clone())?)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn lower(self, build: &AstBuild) -> IslResult<(Set, AstExpr)> {
        let mut domains = Set::empty(set_space(self.parts[0].0.space())?);
        for (domain, _) in &self.parts {
            build.ctx().check_tick()?;
            domains = domains.try_union(domain.clone())?;
        }
        if self.operator.is_some() {
            domains = domains.try_coalesce()?;
        }
        let restricted = build.clone().restrict_generated(domains.clone())?;
        let mut arguments = Vec::with_capacity(self.parts.len());
        for (_, affine) in &self.parts {
            arguments.push(restricted.lower_aff(affine)?);
        }
        let expression = match self.operator {
            Some(op) => AstExpr::operation(op, arguments),
            None => arguments.remove(0),
        };
        Ok((domains, expression))
    }
}

macro_rules! lower_multi {
    ($try:ident, $name:ident, $ty:ty, $description:literal, $op:ident, $convert:expr) => {
        #[doc = $description]
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces, undefined expressions, or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the expression belongs to a different context.
        pub fn $try(&self, mapping: impl std::borrow::Borrow<$ty>) -> IslResult<AstExpr> {
            let mapping = mapping.borrow().clone();
            self.ctx().assert_same(mapping.ctx());
            self.ctx().check_tick()?;
            self.lower_external_multi($convert(mapping)?, AstOp::$op)
        }

        #[doc = $description]
        ///
        /// # Panics
        ///
        /// Panics for incompatible inputs or interruption.
        #[must_use]
        #[track_caller]
        pub fn $name(&self, mapping: impl std::borrow::Borrow<$ty>) -> AstExpr {
            self.$try(mapping)
                .expect("AST expression from multi-affine mapping")
        }
    };
}

impl AstBuild {
    /// Builds an expression for a piecewise affine function in the external schedule space.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces, a void expression, or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the expression belongs to a different context.
    pub fn try_expr_from_pw_aff(
        &self,
        expression: impl std::borrow::Borrow<PwAff>,
    ) -> IslResult<AstExpr> {
        let mut expression = expression.borrow().clone();
        self.ctx().assert_same(expression.ctx());
        self.ctx().check_tick()?;
        if let Some(projection) = self.schedule_projection()? {
            expression = expression.try_pullback_multi_aff(projection)?;
        }
        self.lower_pw_aff(expression)
    }

    /// Builds an expression for a piecewise affine function in the external schedule space.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or interruption.
    #[must_use]
    #[track_caller]
    pub fn expr_from_pw_aff(&self, expression: impl std::borrow::Borrow<PwAff>) -> AstExpr {
        self.try_expr_from_pw_aff(expression)
            .expect("AST expression from piecewise affine function")
    }

    /// Build a scalar expression from a single-output mapping.
    /// # Errors
    /// Returns an error for a different output arity, incompatible spaces or interruption.
    /// # Panics
    /// Panics if the mapping belongs to a different context.
    pub fn try_expr_from_pw_multi_aff(
        &self,
        mapping: impl std::borrow::Borrow<PwMultiAff>,
    ) -> IslResult<AstExpr> {
        let mapping = mapping.borrow();
        self.ctx().assert_same(mapping.ctx());
        self.ctx().check_tick()?;
        let space = mapping.space();
        if space.tuple_dim(crate::aff::multi_result_tuple(space)) != Some(1) {
            return Err(invalid("expected a single-output mapping"));
        }
        self.try_expr_from_pw_aff(mapping.try_pw_aff_at(0)?)
    }

    /// Build a scalar expression from a single-output mapping.
    /// # Panics
    /// Panics if the mapping cannot be lowered or traversal is interrupted.
    #[must_use]
    #[track_caller]
    pub fn expr_from_pw_multi_aff(&self, mapping: impl std::borrow::Borrow<PwMultiAff>) -> AstExpr {
        self.try_expr_from_pw_multi_aff(mapping)
            .expect("AST expression from single-output mapping")
    }

    pub(super) fn lower_pw_aff(&self, mut expression: PwAff) -> IslResult<AstExpr> {
        self.ctx().assert_same(expression.ctx());
        self.ctx().check_tick()?;
        if let Some(values) = &self.0.values {
            expression = expression.try_pullback_multi_aff(values.clone())?;
        }
        let domain = crate::aff::expression_domain_space(expression.space());
        expression = if self.context().space().is_params() && !domain.is_params() {
            expression.try_gist_params(self.context().clone())?
        } else if domain.is_params() && !self.context().space().is_params() {
            expression.try_gist(self.context().clone().try_params()?)?
        } else {
            expression.try_gist(self.context().clone())?
        };
        let expression = expression.try_coalesce()?;
        let domain = expression.domain();
        let mut pieces: Vec<Piece> = Vec::new();
        for (piece_domain, affine) in expression.pieces() {
            self.ctx().check_tick()?;
            if let Some(previous) = pieces.last_mut()
                && previous.extend(self, &piece_domain, &affine)?
            {
                continue;
            }
            pieces.push(Piece {
                operator: None,
                parts: vec![(piece_domain, affine)],
            });
        }
        let mut pieces = pieces
            .into_iter()
            .map(|piece| piece.lower(self))
            .collect::<IslResult<Vec<_>>>()?;
        pieces.sort_by_key(|(domain, _)| domain.basic_sets().len());
        let (last, prior) = pieces
            .split_last()
            .ok_or_else(|| invalid("cannot handle void expression"))?;
        let mut result = last.1.clone();
        for (condition, expression) in prior.iter().rev() {
            self.ctx().check_tick()?;
            let guard = self.lower_set(&condition.clone().try_gist(domain.clone())?)?;
            result = AstExpr::operation(AstOp::Select, vec![guard, expression.clone(), result]);
        }
        Ok(result)
    }

    lower_multi!(
        try_access_from_pw_multi_aff,
        access_from_pw_multi_aff,
        PwMultiAff,
        "Builds an array access from a piecewise multi-affine mapping.",
        Access,
        MultiPwAff::try_from_pw_multi_aff
    );
    lower_multi!(
        try_access_from_multi_pw_aff,
        access_from_multi_pw_aff,
        MultiPwAff,
        "Builds an array access from a multi-piecewise affine mapping.",
        Access,
        Ok::<_, IslError>
    );
    lower_multi!(
        try_call_from_pw_multi_aff,
        call_from_pw_multi_aff,
        PwMultiAff,
        "Builds a call from a piecewise multi-affine mapping.",
        Call,
        MultiPwAff::try_from_pw_multi_aff
    );
    lower_multi!(
        try_call_from_multi_pw_aff,
        call_from_multi_pw_aff,
        MultiPwAff,
        "Builds a call from a multi-piecewise affine mapping.",
        Call,
        Ok::<_, IslError>
    );

    fn lower_external_multi(&self, mut mapping: MultiPwAff, op: AstOp) -> IslResult<AstExpr> {
        let space = self.external_space()?;
        let domain = crate::aff::expression_domain_space(mapping.space());
        if !space.tuple_is_equal(SpaceTuple::Set, &domain, SpaceTuple::Set) {
            return Err(invalid("AST mapping and build schedule tuples differ"));
        }
        if let Some(projection) = self.schedule_projection()? {
            mapping = mapping.try_pullback_multi_aff(projection)?;
        }
        self.lower_multi(&mapping, op)
    }

    pub(super) fn lower_multi(&self, mapping: &MultiPwAff, op: AstOp) -> IslResult<AstExpr> {
        self.ctx().assert_same(mapping.ctx());
        self.ctx().check_tick()?;
        let range = mapping.space().clone().range_raw();
        let coordinates: Vec<_> = mapping.iter().collect();
        self.lower_access_range(&range, &coordinates, op)
    }

    fn lower_access_range(
        &self,
        range: &Space,
        coordinates: &[PwAff],
        op: AstOp,
    ) -> IslResult<AstExpr> {
        self.ctx().check_tick()?;
        let range_space = set_space(range)?;
        if op == AstOp::Access && range_space.is_wrapping() {
            let wrap = range_space.unwrap();
            let domain = wrap.clone().domain().into_space();
            let field = wrap.range().into_space();
            let split = domain.tuple_dim(SpaceTuple::Set).unwrap_or(0);
            let base = self.lower_access_range(&domain, &coordinates[..split], AstOp::Access)?;
            let id = field
                .tuple_id(SpaceTuple::Set)
                .cloned()
                .ok_or_else(|| invalid("missing field name"))?;
            let member = AstExpr::operation(AstOp::Member, vec![base, AstExpr::identifier(id)]);
            return self.lower_arguments(member, &coordinates[split..], AstOp::Access);
        }
        let id = range
            .tuple_id(SpaceTuple::Set)
            .cloned()
            .unwrap_or_else(|| self.ctx().id(""));
        self.lower_arguments(AstExpr::identifier(id), coordinates, op)
    }

    fn lower_arguments(
        &self,
        base: AstExpr,
        coordinates: &[PwAff],
        op: AstOp,
    ) -> IslResult<AstExpr> {
        let mut arguments = Vec::with_capacity(1 + coordinates.len());
        arguments.push(base);
        for coordinate in coordinates {
            self.ctx().check_tick()?;
            arguments.push(self.lower_pw_aff(coordinate.clone())?);
        }
        Ok(AstExpr::operation(op, arguments))
    }
}
