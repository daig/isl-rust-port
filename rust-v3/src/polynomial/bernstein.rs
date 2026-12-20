use super::bound::{Bounds, constant_bound};
use super::{dim_size, invalid, set_space};
use crate::int::Int;
use crate::math::morph::factorize_basic_set;
use crate::{
    BasicSet, Cell, FoldKind, IslResult, LocalSpace, PwQPolynomial, PwQPolynomialFold, QPolynomial,
    QPolynomialFold, Set, SetDim, Val,
};

pub(super) fn bound_on_domain(
    domain: BasicSet,
    qp: QPolynomial,
    kind: FoldKind,
) -> IslResult<(PwQPolynomialFold, bool)> {
    domain.ctx().assert_same(qp.ctx());
    let ctx = domain.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    let n_var = qp.dim(SetDim::Set);
    let flags = ctx.bernstein_recurse() as u8;
    if flags & 1 != 0 {
        let core = domain.clone().into_core();
        if let Some(factorizer) = factorize_basic_set(&core, tick)?
            && factorizer.groups.len() > 1
        {
            let domain = BasicSet::from_core(factorizer.morph.apply_basic_set(core, tick)?);
            let qp = qp.try_morph_domain(&factorizer.morph)?;
            return recursive(domain, qp, kind, &factorizer.groups);
        }
    } else if n_var > 1 && flags & 2 != 0 {
        return recursive(domain, qp, kind, &vec![1; n_var]);
    }
    base(domain, qp, kind)
}

fn recursive(
    domain: BasicSet,
    qp: QPolynomial,
    kind: FoldKind,
    groups: &[usize],
) -> IslResult<(PwQPolynomialFold, bool)> {
    domain.ctx().assert_same(qp.ctx());
    let ctx = domain.ctx().clone();
    ctx.check_tick()?;
    let n_param = qp.dim(SetDim::Param);
    let n_var = qp.dim(SetDim::Set);
    let last = groups.last().copied().expect("Bernstein variable group");
    let problem = PwQPolynomial::try_from_piece(Set::from_basic_set(domain), qp)?.try_move_dims(
        SetDim::Param,
        n_param,
        SetDim::Set,
        ..n_var - last,
    )?;
    let (mut fold, mut tight) = problem.try_bound(kind)?;
    for &count in groups[..groups.len() - 1].iter().rev() {
        ctx.check_tick()?;
        let n_param = fold.dim(SetDim::Param);
        let problem = fold.try_move_dims(SetDim::Set, 0, SetDim::Param, n_param - count..)?;
        let (bound, exact) = problem.try_bound()?;
        tight &= exact;
        fold = bound;
    }
    Ok((fold, tight))
}

fn base(domain: BasicSet, qp: QPolynomial, kind: FoldKind) -> IslResult<(PwQPolynomialFold, bool)> {
    domain.ctx().assert_same(qp.ctx());
    domain.ctx().check_tick()?;
    if qp.try_degree()? <= 0 {
        return Ok((constant_bound(domain, qp, kind)?, true));
    }
    let param_space = qp.domain_space().clone().params();
    let mut bounds = Bounds::new(kind, param_space);
    let poly = qp.try_homogenize()?;
    let mut cells = Vec::new();
    domain.compute_vertices()?.foreach_disjoint_cell(|cell| {
        cells.push(cell);
        Ok(())
    })?;
    for cell in cells {
        coefficients_cell(&cell, &poly, &mut bounds)?;
    }
    bounds.finish()
}

fn vertex_rows(vertex: &BasicSet) -> IslResult<Vec<&[Int]>> {
    let ctx = vertex.ctx();
    let n_param = vertex.space().n_param();
    let n_var = dim_size(vertex.space(), SetDim::Set);
    let eq = &vertex.relation_data().eq;
    let mut rows = vec![None; n_var];
    for i in 0..eq.rows() {
        ctx.check_tick()?;
        let row = eq.row(i);
        let vars = &row[1 + n_param..1 + n_param + n_var];
        let mut nonzero = vars
            .iter()
            .enumerate()
            .filter(|(_, value)| !value.is_zero());
        if let Some((position, _)) = nonzero.next()
            && nonzero.next().is_none()
        {
            rows[position] = Some(row);
        }
    }
    rows.into_iter()
        .map(|row| row.ok_or_else(|| invalid("vertex coordinate has no isolated pivot")))
        .collect()
}

fn coefficients_cell(cell: &Cell, poly: &QPolynomial, bounds: &mut Bounds) -> IslResult<()> {
    cell.ctx().assert_same(poly.ctx());
    let ctx = cell.ctx();
    ctx.check_tick()?;
    let n_original = poly.dim(SetDim::Set);
    let n_vertices = cell.vertex_ids().len();
    if n_vertices > n_original && ctx.bernstein_triangulate() {
        let mut simplices = Vec::new();
        cell.foreach_simplex(|simplex| {
            simplices.push(simplex);
            Ok(())
        })?;
        for simplex in simplices {
            coefficients_cell(&simplex, poly, bounds)?;
        }
        return Ok(());
    }
    if n_vertices == 0 {
        return Ok(());
    }
    let poly = poly.clone().try_add_dims(SetDim::Set, n_vertices)?;
    let domain = set_space(poly.domain_space().clone());
    let local = LocalSpace::from(domain.as_space().clone());
    let n_param = poly.dim(SetDim::Param);
    let mut substitutions = vec![QPolynomial::zero_on_domain(domain.clone()); n_original];
    let mut integral = Vec::with_capacity(n_vertices);
    for i in 0..n_vertices {
        ctx.check_tick()?;
        let vertex = cell.vertex(i);
        let rows = vertex_rows(vertex.set())?;
        let alpha = QPolynomial::try_var_on_domain(domain.clone(), SetDim::Set, n_original + i)?;
        substitutions[0] = substitutions[0].clone().try_add(alpha.clone())?;
        let mut is_integral = true;
        for (j, row) in rows.into_iter().enumerate() {
            ctx.check_tick()?;
            let pivot = &row[1 + n_param + j];
            is_integral &= pivot.abs() == 1;
            let denominator = -pivot;
            let coordinate =
                QPolynomial::from_affine(local.clone(), &row[..=n_param], &denominator)?;
            let term = coordinate.try_mul(alpha.clone())?;
            substitutions[1 + j] = substitutions[1 + j].clone().try_add(term)?;
        }
        integral.push(is_integral);
    }
    let expanded = poly
        .try_substitute(SetDim::Set, 0, &substitutions)?
        .try_drop_dims(SetDim::Set, ..n_original)?;
    let degree = expanded.try_degree()?.max(0);
    let degree = usize::try_from(degree).expect("nonnegative degree");
    let mut factorials = Vec::with_capacity(degree + 1);
    factorials.push(Int::one());
    for i in 1..=degree {
        ctx.check_tick()?;
        factorials.push(&factorials[i - 1] * &Int::from_i128(i as i128));
    }
    let guard = Set::from_basic_set(cell.domain().clone());
    let space = guard.set_space();
    let empty = QPolynomialFold::empty(bounds.kind(), space);
    let mut coefficients = Coefficients {
        integral: &integral,
        guard: &guard,
        factorials: &factorials,
        tight: empty.clone(),
        loose: empty,
    };
    coefficients.extract(&expanded, n_vertices - 1, degree, &Int::one(), None)?;
    bounds.add(
        PwQPolynomialFold::try_from_piece(guard.clone(), coefficients.loose)?,
        false,
    )?;
    bounds.add(
        PwQPolynomialFold::try_from_piece(guard.clone(), coefficients.tight)?,
        true,
    )
}

struct Coefficients<'a> {
    integral: &'a [bool],
    guard: &'a Set,
    factorials: &'a [Int],
    tight: QPolynomialFold,
    loose: QPolynomialFold,
}

impl Coefficients<'_> {
    fn extract(
        &mut self,
        poly: &QPolynomial,
        position: usize,
        remaining: usize,
        factor: &Int,
        vertex: Option<usize>,
    ) -> IslResult<()> {
        let ctx = poly.ctx();
        ctx.check_tick()?;
        let degree = self.factorials.len() - 1;
        let powers = if position == 0 {
            remaining..=remaining
        } else {
            0..=remaining
        };
        for exponent in powers {
            ctx.check_tick()?;
            let power = if position != 0 && position + 1 == self.integral.len() {
                remaining - exponent
            } else {
                exponent
            };
            let next = poly.try_coeff(
                SetDim::Set,
                position,
                u32::try_from(power).map_err(|_| invalid("Bernstein exponent overflow"))?,
            )?;
            let factor = factor * &self.factorials[power];
            let vertex = if power == degree {
                Some(position)
            } else {
                vertex
            };
            if position != 0 {
                self.extract(&next, position - 1, remaining - power, &factor, vertex)?;
                continue;
            }
            let multinomial = self.factorials[degree].div_exact(&factor);
            let coefficient = next
                .try_project_domain_on_params()?
                .reset_domain_space(self.guard.space().clone())
                .scale_down_val(Val::from_integer(ctx, multinomial));
            let fold = QPolynomialFold::from_qpolynomial(self.tight.kind(), coefficient);
            let destination = if degree == 0 || vertex.is_some_and(|i| self.integral[i]) {
                &mut self.tight
            } else {
                &mut self.loose
            };
            *destination = destination.clone().try_fold_on_domain(self.guard, fold)?;
        }
        Ok(())
    }
}
