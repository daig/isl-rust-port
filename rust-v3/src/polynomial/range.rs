use super::bound::Bounds;
use super::poly::val_sign;
use super::{dim_offset, dim_size, invalid, normalize_range, set_space, space_dim};
use crate::int::Int;
use crate::math::{seq, tab::Tab};
use crate::storage::IntVec;
use crate::{
    Aff, BasicSet, Constraint, FoldKind, IslResult, LocalSpace, QPolynomial, Set, SetDim, Space,
    SpaceDim, Val,
};
use core::{cmp::Ordering, ops::RangeBounds};

type BoundRows<'a> = Vec<(usize, &'a [Int])>;

impl Constraint {
    #[must_use]
    /// Extract the affine bound defined by the constraint.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn bound(&self, dim: SetDim, pos: usize) -> Aff {
        self.try_bound(dim, pos).expect("constraint bound failed")
    }

    /// Extract the affine bound defined by the constraint.
    ///
    /// # Errors
    ///
    /// Returns an error if the context interrupts the computation.
    pub fn try_bound(&self, dim: SetDim, pos: usize) -> IslResult<Aff> {
        self.ctx().check_tick()?;
        let space = self.local_space().space();
        if !space.is_set() || pos >= dim_size(space, dim) {
            return Err(invalid("invalid constraint bound dimension"));
        }
        let mut coefficients = self.coefficients().into_values();
        let column = 1 + dim_offset(space, dim) + pos;
        let coefficient = std::mem::replace(&mut coefficients[column], Int::zero());
        if coefficient.is_zero() {
            return Err(invalid(
                "constraint does not define a bound on given dimension",
            ));
        }
        if !self.local_space().divs_known() {
            return Err(invalid("constraint bound contains unknown divisions"));
        }
        if coefficient > 0 {
            seq::neg(&mut coefficients);
        }
        Ok(Aff::from_coefficients(
            self.local_space().clone(),
            Val::from_integer(self.ctx(), coefficient.abs()),
            IntVec::from_ints(self.ctx(), coefficients),
        ))
    }
}

impl LocalSpace {
    fn lifted_division_constraints(&self) -> IslResult<BasicSet> {
        let ctx = self.ctx();
        let space = self.space().clone().add_dims(SpaceDim::Set, self.n_div());
        let local = Self::from(space);
        let mut result = BasicSet::from_local_space(local.clone());
        let prefix = 1 + self.space().total_dim();
        for i in 0..self.n_div() {
            ctx.check_tick()?;
            let division = self.divisions().row(i);
            let denominator = &division[0];
            if denominator.is_zero() {
                continue;
            }
            let mut lower = division[1..].to_vec();
            lower[prefix + i] = -denominator;
            let mut upper = lower.clone();
            seq::neg(&mut upper);
            upper[0] += &(denominator - &Int::one());
            for row in [lower, upper] {
                result = result.add_constraint(Constraint::inequality(
                    local.clone(),
                    IntVec::from_ints(ctx, row),
                ));
            }
        }
        Ok(result)
    }

    pub(super) fn lift_basic_set(&self, basic: BasicSet) -> IslResult<BasicSet> {
        self.ctx().assert_same(basic.ctx());
        self.ctx().check_tick()?;
        if !self.is_set() || self.space() != basic.space() {
            return Err(invalid("local space and basic set spaces differ"));
        }
        if self.n_div() == 0 {
            return Ok(basic);
        }
        basic
            .add_set_dims(self.n_div())
            .try_intersect(self.lifted_division_constraints()?)
    }

    pub(super) fn lift_set(&self, set: Set) -> IslResult<Set> {
        self.ctx().assert_same(set.ctx());
        self.ctx().check_tick()?;
        if !self.is_set() || self.space() != set.space() {
            return Err(invalid("local space and set spaces differ"));
        }
        if self.n_div() == 0 {
            return Ok(set);
        }
        set.add_set_dims(self.n_div())
            .try_intersect(Set::from_basic_set(self.lifted_division_constraints()?))
    }
}

fn variable_half(space: &Space, variable: usize, positive: bool) -> Set {
    let local = LocalSpace::from(space.clone());
    let mut row = vec![Int::zero(); 1 + space.total_dim()];
    if positive {
        row[1 + variable] = Int::one();
    } else {
        row[0] = Int::from_i64(-1);
        row[1 + variable] = Int::from_i64(-1);
    }
    let constraint = Constraint::inequality(local.clone(), IntVec::from_ints(space.ctx(), row));
    Set::from_basic_set(BasicSet::from_local_space(local).add_constraint(constraint))
}

impl Set {
    #[must_use]
    /// Split the domain into nonnegative and negative parts for the selected dimensions.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or the context interrupts it.
    pub fn split_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self {
        self.try_split_dims(dim, range)
            .expect("set dimension split failed")
    }

    /// Split the domain into nonnegative and negative parts for the selected dimensions.
    ///
    /// # Errors
    ///
    /// Returns an error if the dimension selection is invalid or the context interrupts the computation.
    pub fn try_split_dims(
        mut self,
        dim: SetDim,
        range: impl RangeBounds<usize>,
    ) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let (first, count) = normalize_range(dim_size(self.space(), dim), range)?;
        let first = first + dim_offset(self.space(), dim);
        for variable in first..first + count {
            ctx.check_tick()?;
            let halves = variable_half(self.space(), variable, true).try_union(variable_half(
                self.space(),
                variable,
                false,
            ))?;
            self = self.try_intersect(halves)?;
        }
        Ok(self)
    }

    pub(crate) fn foreach_orthant(
        self,
        mut f: impl FnMut(Self, &[i32]) -> IslResult<()>,
    ) -> IslResult<()> {
        let mut signs = vec![0; self.space().total_dim()];
        self.orthants(0, &mut signs, &mut f)
    }

    fn orthants(
        self,
        first: usize,
        signs: &mut [i32],
        f: &mut impl FnMut(Self, &[i32]) -> IslResult<()>,
    ) -> IslResult<()> {
        self.ctx().check_tick()?;
        if self.plain_is_empty() {
            return Ok(());
        }
        if first == signs.len() {
            return f(self, signs);
        }
        for sign in [1, -1] {
            self.ctx().check_tick()?;
            signs[first] = sign;
            let half = variable_half(self.space(), first, sign > 0);
            self.clone()
                .try_intersect(half)?
                .orthants(first + 1, signs, f)?;
        }
        Ok(())
    }
}

impl BasicSet {
    pub(crate) fn dims_get_sign(&self, dim: SetDim, first: usize, n: usize) -> IslResult<Vec<i32>> {
        let ctx = self.ctx();
        let tick = &mut || ctx.check_tick();
        tick()?;
        if first > dim_size(self.space(), dim) || n > dim_size(self.space(), dim) - first {
            return Err(invalid("invalid sign query dimension range"));
        }
        let data = self.polynomial_relation_data();
        let mut tab = Tab::from_basic_map(data, false, tick)?;
        let snapshot = tab.snap();
        let mut row = vec![Int::zero(); data.layout().constraint_width()];
        row[0] = Int::from_i64(-1);
        let first = 1 + dim_offset(self.space(), dim) + first;
        let mut signs = Vec::with_capacity(n);
        for i in first..first + n {
            tick()?;
            row[i] = Int::from_i64(-1);
            tab.add_ineq(&row, tick)?;
            let nonnegative = tab.empty;
            tab.rollback(snapshot, tick)?;
            if nonnegative {
                signs.push(1);
            } else {
                row[i] = Int::one();
                tab.add_ineq(&row, tick)?;
                signs.push(if tab.empty { -1 } else { 0 });
                tab.rollback(snapshot, tick)?;
            }
            row[i] = Int::zero();
        }
        Ok(signs)
    }

    pub(crate) fn foreach_bound_pair(
        &self,
        dim: SetDim,
        pos: usize,
        mut f: impl FnMut(Option<Constraint>, Option<Constraint>, Self) -> IslResult<()>,
    ) -> IslResult<()> {
        let ctx = self.ctx();
        ctx.check_tick()?;
        if pos >= dim_size(self.space(), dim) {
            return Err(invalid("invalid bound pair dimension"));
        }
        let column = 1 + dim_offset(self.space(), dim) + pos;
        let data = self.polynomial_relation_data();
        for i in 0..data.eq.rows() {
            ctx.check_tick()?;
            let row = data.eq.row(i);
            if !row[column].is_zero() {
                let constraint = Constraint::equality(
                    self.local_space().clone(),
                    IntVec::from_ints(ctx, row.to_vec()),
                );
                return f(
                    Some(constraint.clone()),
                    Some(constraint),
                    self.clone().try_remove_dims(dim, pos, 1)?,
                );
            }
        }
        let (context, lower, upper) = self.bound_pair_context(dim, pos, column)?;
        if lower.is_empty() && upper.is_empty() {
            return f(None, None, context);
        }

        let compare = |context: Self, a: &[Int], b: &[Int], strict: bool| -> IslResult<Self> {
            ctx.check_tick()?;
            let mut comparison = Vec::with_capacity(a.len() - 1);
            for (i, (a_i, b_i)) in a.iter().zip(b).enumerate() {
                ctx.check_tick()?;
                if i != column {
                    comparison.push(Int::sum_products(&-(&b[column]), a_i, &a[column], b_i));
                }
            }
            if strict {
                comparison[0] -= &Int::one();
            }
            let constraint = Constraint::inequality(
                context.local_space().clone(),
                IntVec::from_ints(ctx, comparison),
            );
            Ok(context.add_constraint(constraint))
        };
        let original = |row: &[Int]| {
            Constraint::inequality(
                self.local_space().clone(),
                IntVec::from_ints(ctx, row.to_vec()),
            )
        };
        let lowers = lower.iter().copied().map(Some);
        let uppers = upper.iter().copied().map(Some);
        for active_lower in lowers.chain(lower.is_empty().then_some(None)) {
            ctx.check_tick()?;
            let mut region = context.clone();
            if let Some((i, row)) = active_lower {
                for &(j, other) in &lower {
                    ctx.check_tick()?;
                    if i != j {
                        region = compare(region, row, other, j > i)?;
                    }
                }
                if region.try_is_empty()? {
                    continue;
                }
            }
            for active_upper in uppers.clone().chain(upper.is_empty().then_some(None)) {
                ctx.check_tick()?;
                let mut region = region.clone();
                if let Some((i, row)) = active_upper {
                    for &(j, other) in &upper {
                        ctx.check_tick()?;
                        if i != j {
                            region = compare(region, other, row, j > i)?;
                        }
                    }
                    if let Some((_, lower)) = active_lower {
                        region = compare(region, lower, row, false)?;
                    }
                }
                let region = region.try_simplify()?.try_finalize()?;
                if !region.try_is_empty()? {
                    f(
                        active_lower.map(|(_, row)| original(row)),
                        active_upper.map(|(_, row)| original(row)),
                        region,
                    )?;
                }
            }
        }
        Ok(())
    }

    fn bound_pair_context(
        &self,
        dim: SetDim,
        pos: usize,
        column: usize,
    ) -> IslResult<(Self, BoundRows<'_>, BoundRows<'_>)> {
        let ctx = self.ctx();
        ctx.check_tick()?;
        let data = self.polynomial_relation_data();
        let local = self
            .local_space()
            .clone()
            .drop_space_dims(space_dim(dim), pos, 1);
        let projected = |row: &[Int]| {
            let mut row = row.to_vec();
            row.remove(column);
            IntVec::from_ints(ctx, row)
        };
        let mut context = Self::from_local_space(local.clone()).set_rational(self.is_rational());
        for i in 0..data.eq.rows() {
            ctx.check_tick()?;
            context = context.add_constraint(Constraint::equality(
                local.clone(),
                projected(data.eq.row(i)),
            ));
        }
        let mut lower = Vec::new();
        let mut upper = Vec::new();
        for i in 0..data.ineq.rows() {
            ctx.check_tick()?;
            let row = data.ineq.row(i);
            match row[column].cmp(&Int::zero()) {
                Ordering::Greater => lower.push((i, row)),
                Ordering::Less => upper.push((i, row)),
                Ordering::Equal => {
                    context = context
                        .add_constraint(Constraint::inequality(local.clone(), projected(row)));
                }
            }
        }
        Ok((context, lower, upper))
    }
}

pub(super) fn bound_on_domain(
    domain: BasicSet,
    qp: QPolynomial,
    bounds: &mut Bounds,
) -> IslResult<()> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    let n_param = qp.dim(SetDim::Param);
    let n_var = qp.dim(SetDim::Set);
    if n_var == 0 {
        return bounds.add_guarded(domain, qp, true);
    }
    let split = Set::from_basic_set(domain)
        .try_split_dims(SetDim::Param, ..)?
        .try_split_dims(SetDim::Set, ..)?;
    let sign = if bounds.kind() == FoldKind::Min {
        -1
    } else {
        1
    };
    for part in split.basic_sets() {
        qp.ctx().check_tick()?;
        let mut signs = part.dims_get_sign(SetDim::Param, 0, n_param)?;
        signs.extend(part.dims_get_sign(SetDim::Set, 0, n_var)?);
        RangePropagation {
            signs: &signs,
            sign,
            test_monotonicity: true,
        }
        .propagate(part, &qp, true, bounds)?;
    }
    Ok(())
}

struct RangePropagation<'a> {
    signs: &'a [i32],
    sign: i32,
    test_monotonicity: bool,
}

impl RangePropagation<'_> {
    fn has_sign(&self, domain: &BasicSet, qp: &QPolynomial, target_sign: i32) -> IslResult<bool> {
        domain.ctx().assert_same(qp.ctx());
        domain.ctx().check_tick()?;
        let n_param = qp.dim(SetDim::Param);
        let domain = domain
            .clone()
            .move_dims((SetDim::Set, 0), (SetDim::Param, 0), n_param);
        let qp = qp
            .clone()
            .try_move_dims(SetDim::Set, 0, SetDim::Param, ..)?;
        let kind = if target_sign > 0 {
            FoldKind::Min
        } else {
            FoldKind::Max
        };
        let mut bounds = Bounds::new(kind, domain.space().clone().params());
        Self {
            signs: self.signs,
            sign: -target_sign,
            test_monotonicity: false,
        }
        .propagate(domain, &qp, false, &mut bounds)?;
        let (optimum, _) = bounds.finish()?;
        let value = if target_sign > 0 {
            optimum.try_min()?
        } else {
            optimum.try_max()?
        };
        Ok(value.is_finite() && target_sign * val_sign(&value) >= 0)
    }

    fn monotonicity(&self, domain: &BasicSet, qp: &QPolynomial, position: usize) -> IslResult<i32> {
        domain.ctx().assert_same(qp.ctx());
        domain.ctx().check_tick()?;
        let space = set_space(qp.domain_space().clone());
        let variable = QPolynomial::try_var_on_domain(space.clone(), SetDim::Set, position)?;
        let next = variable.try_add(QPolynomial::one_on_domain(space))?;
        let difference = qp
            .clone()
            .try_substitute(SetDim::Set, position, &[next])?
            .try_sub(qp.clone())?;
        if self.has_sign(domain, &difference, 1)? {
            Ok(1)
        } else if self.has_sign(domain, &difference, -1)? {
            Ok(-1)
        } else {
            Ok(0)
        }
    }

    fn propagate(
        &self,
        domain: BasicSet,
        qp: &QPolynomial,
        tight: bool,
        bounds: &mut Bounds,
    ) -> IslResult<()> {
        domain.ctx().assert_same(qp.ctx());
        domain.ctx().check_tick()?;
        let n_var = qp.dim(SetDim::Set);
        if n_var == 0 || qp.is_cst() {
            return bounds.add_guarded(domain, qp.clone(), tight);
        }
        let position = n_var - 1;
        let monotonicity = if self.test_monotonicity {
            self.monotonicity(&domain, qp, position)?
        } else {
            0
        };
        domain.foreach_bound_pair(SetDim::Set, position, |lower, upper, region| {
            qp.ctx().check_tick()?;
            let mut tight = tight;
            let qp = if monotonicity != 0 {
                let direction = monotonicity * self.sign;
                let constraint = if direction > 0 { upper } else { lower };
                if let Some(constraint) = &constraint {
                    let coefficients = constraint.coefficients();
                    let column = 1 + qp.dim(SetDim::Param) + position;
                    tight &= coefficients.values()[column].abs() == 1;
                }
                let bound =
                    constraint_polynomial(constraint, qp.domain_space(), position, direction)?;
                self.plug_in(qp.clone(), position, bound, &mut tight)?
            } else {
                tight = false;
                let sign = self.sign * self.signs[qp.dim(SetDim::Param) + position];
                let upper = constraint_polynomial(upper, qp.domain_space(), position, 1)?;
                let lower = constraint_polynomial(lower, qp.domain_space(), position, -1)?;
                let positive = qp.terms_of_sign(self.signs, sign)?;
                let negative = qp.terms_of_sign(self.signs, -sign)?;
                self.plug_in(positive, position, upper, &mut tight)?
                    .try_add(self.plug_in(negative, position, lower, &mut tight)?)?
            };
            let qp = qp
                .try_drop_dims(SetDim::Set, position..=position)?
                .reset_domain_space(region.space().clone());
            self.propagate(region, &qp, tight, bounds)
        })
    }

    fn plug_in(
        &self,
        qp: QPolynomial,
        position: usize,
        sub: QPolynomial,
        tight: &mut bool,
    ) -> IslResult<QPolynomial> {
        qp.ctx().assert_same(sub.ctx());
        qp.ctx().check_tick()?;
        if !qp.try_involves_dims(SetDim::Set, position..=position)? {
            return Ok(qp);
        }
        if sub.is_infty() || sub.is_neginfty() {
            *tight = false;
            return Ok(signed_infty(qp.domain_space(), self.sign));
        }
        qp.try_substitute(SetDim::Set, position, &[sub])
    }
}

fn signed_infty(space: &Space, sign: i32) -> QPolynomial {
    let space = set_space(space.clone());
    if sign > 0 {
        QPolynomial::infty_on_domain(space)
    } else {
        QPolynomial::neginfty_on_domain(space)
    }
}

fn constraint_polynomial(
    constraint: Option<Constraint>,
    space: &Space,
    position: usize,
    sign: i32,
) -> IslResult<QPolynomial> {
    if let Some(constraint) = constraint {
        space.ctx().assert_same(constraint.ctx());
        Ok(
            QPolynomial::try_from_constraint(constraint, SetDim::Set, position)?
                .reset_domain_space(space.clone()),
        )
    } else {
        Ok(signed_infty(space, sign))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Context, Point, SetSpace};

    #[test]
    fn lifting_enforces_known_floors_and_leaves_unknowns_free() {
        let ctx = Context::new();
        let domain = SetSpace::anonymous(&ctx, 1, 1);
        let local = LocalSpace::from(domain.as_space().clone())
            .add_division(2, ctx.int_vec([0, 0, 1]))
            .add_division(3, ctx.int_vec([3, 0, -1, 1]))
            .add_unknown();
        let lifted = local.lift_basic_set(BasicSet::universe(domain)).unwrap();
        let space = set_space(lifted.space().clone());
        assert_eq!(space.as_space().n_param(), 1);
        assert_eq!(dim_size(space.as_space(), SetDim::Set), 4);
        assert_eq!(lifted.local_space().n_div(), 0);
        for (coordinates, expected) in [
            ([5, 4, 2, 0, 99], true),
            ([5, 4, 2, 0, -93], true),
            ([5, 4, 1, 0, 99], false),
            ([5, 4, 2, 1, 99], false),
        ] {
            let point = Point::new(space.clone(), 1, ctx.int_vec(coordinates));
            assert_eq!(lifted.try_contains_point(&point).unwrap(), expected);
        }
    }

    #[test]
    fn tied_bounds_partition_the_projected_domain() {
        let ctx = Context::new();
        let domain = SetSpace::anonymous(&ctx, 0, 2);
        let local = LocalSpace::from(domain.into_space());
        let inequalities = [[0, 0, 1], [0, -1, 1], [2, 0, -1]];
        let constraints = inequalities
            .into_iter()
            .map(|row| Constraint::inequality(local.clone(), ctx.int_vec(row)))
            .collect();
        let domain = BasicSet::from_constraints(local, constraints);
        let mut regions = Vec::new();
        domain
            .foreach_bound_pair(SetDim::Set, 1, |lower, upper, region| {
                assert!(upper.is_some());
                regions.push((lower.unwrap(), Set::from_basic_set(region)));
                Ok(())
            })
            .unwrap();
        assert_eq!(regions.len(), 2);
        assert!(regions[0].1.try_is_disjoint_from(&regions[1].1).unwrap());
        for parameter in -3..=2 {
            let mut matches = 0;
            for (lower, region) in &regions {
                let point = Point::new(
                    set_space(region.space().clone()),
                    1,
                    ctx.int_vec([parameter]),
                );
                if region.try_contains_point(&point).unwrap() {
                    matches += 1;
                    let row = lower.coefficients();
                    assert_eq!(
                        row.element(1).to_i64(),
                        Some(if parameter >= 0 { -1 } else { 0 })
                    );
                }
            }
            assert_eq!(matches, 1);
        }
    }
}
