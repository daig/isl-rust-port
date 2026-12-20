// Copyright 2008-2009 Katholieke Universiteit Leuven
// Copyright 2010 INRIA Saclay
// Copyright 2012 Ecole Normale Superieure
// MIT-licensed algorithm from isl_affine_hull.c.

use super::{
    Tick, equalities, sample, seq, simplify,
    tab::{self, Tab},
};
use crate::int::Int;
use crate::relation::{BasicMapFlags as F, BasicRelationData};
use crate::storage::{DenseRows, RowLayout};
use crate::{GbrMode, IslError, IslResult};

fn construct_column(a: &mut DenseRows, b: &mut DenseRows, row: usize, col: usize) {
    let pivot = a.row(row).to_vec();
    for i in 0..row {
        let value = &b.row(i)[col];
        if value.is_zero() {
            continue;
        }
        let gcd = value.gcd(&pivot[col]);
        let scale = pivot[col].div_exact(&gcd);
        let factor = value.div_exact(&gcd);
        seq::combine(a.row_mut(i), &scale, &pivot, &factor);
        seq::scale(b.row_mut(i), &scale);
    }
    a.drop_rows(row, 1);
}

fn transform_column(a: &mut DenseRows, b: &mut DenseRows, row: usize, col: usize) -> bool {
    let Some(last) = (0..row).rev().find(|&i| a.row(i)[col] != b.row(i)[col]) else {
        return false;
    };
    let a_pivot = a.row(last).to_vec();
    let b_pivot = b.row(last).to_vec();
    let difference = &a_pivot[col] - &b_pivot[col];
    for i in 0..last {
        let delta = &b.row(i)[col] - &a.row(i)[col];
        let gcd = delta.gcd(&difference);
        let factor = delta.div_exact(&gcd);
        let scale = difference.div_exact(&gcd);
        seq::combine(a.row_mut(i), &scale, &a_pivot, &factor);
        seq::combine(b.row_mut(i), &scale, &b_pivot, &factor);
    }
    a.drop_rows(last, 1);
    b.drop_rows(last, 1);
    true
}

pub(crate) fn affine_hull_pair(
    a: &mut BasicRelationData,
    mut b: BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    debug_assert_eq!(a.eq.columns(), b.eq.columns());
    let mut row = 0;
    for col in (0..a.eq.columns()).rev() {
        tick()?;
        let nonzero_a = row < a.eq.rows() && !a.eq.row(row)[col].is_zero();
        let nonzero_b = row < b.eq.rows() && !b.eq.row(row)[col].is_zero();
        match (nonzero_a, nonzero_b) {
            (true, true) => {
                let x = &a.eq.row(row)[col];
                let y = &b.eq.row(row)[col];
                if x != y {
                    let multiple = x.lcm(y);
                    let x_scale = multiple.div_exact(x);
                    let y_scale = multiple.div_exact(y);
                    seq::scale(&mut a.eq.row_mut(row)[..=col], &x_scale);
                    seq::scale(&mut b.eq.row_mut(row)[..=col], &y_scale);
                }
                row += 1;
            }
            (true, false) => construct_column(&mut a.eq, &mut b.eq, row, col),
            (false, true) => construct_column(&mut b.eq, &mut a.eq, row, col),
            (false, false) => {
                if transform_column(&mut a.eq, &mut b.eq, row, col) {
                    row -= 1;
                }
            }
        }
    }
    if row != a.eq.rows() {
        return Err(IslError::Internal(
            "affine hull requires echelon equalities".into(),
        ));
    }
    simplify::normalize_constraints(a, tick)
}

fn contains(data: &BasicRelationData, sample: &[Int]) -> bool {
    !simplify::plain_is_empty(data)
        && (0..data.eq.rows()).all(|i| seq::inner_product(data.eq.row(i), sample).is_zero())
        && (0..data.ineq.rows()).all(|i| seq::inner_product(data.ineq.row(i), sample) >= 0)
}

fn outside_point(
    tab: &mut Tab,
    eq: &[Int],
    up: bool,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    let data = tab.bmap.as_ref().expect("tracked relation");
    let mut point = data
        .sample
        .borrow()
        .as_ref()
        .expect("integer hull sample")
        .clone();
    let direction = Int::from(if up { 1 } else { -1 });
    seq::addmul(&mut point[1..], &direction, &eq[1..]);
    if contains(data, &point) {
        return Ok(point);
    }
    let snapshot = tab.snap();
    let mut row = eq.to_vec();
    seq::scale(&mut row, &direction);
    row[0] -= &Int::one();
    tab.extend_cons(1);
    tab.add_ineq(&row, tick)?;
    let witness = sample::tab_sample(tab, gbr, tick)?;
    tab.rollback(snapshot, tick)?;
    Ok(witness)
}

fn add_adjacent_points(
    hull: &mut BasicRelationData,
    mut witness: Vec<Int>,
    data: &BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    for i in 1..witness.len() {
        for direction in [Int::from(-1), Int::one()] {
            tick()?;
            witness[i] += &direction;
            let added = !contains(hull, &witness) && contains(data, &witness);
            if added {
                affine_hull_pair(hull, sample::basic_set_from_vec(witness.clone()), tick)?;
            }
            witness[i] -= &direction;
            if added {
                break;
            }
        }
    }
    Ok(())
}

fn extend_affine_hull(
    tab: &mut Tab,
    hull: &mut BasicRelationData,
    data: Option<&BasicRelationData>,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let dim = tab.var.len();
    tab.extend_cons(2 * dim + 1);
    for _ in 0..dim {
        tick()?;
        let mut witness = Vec::new();
        for i in 0..hull.eq.rows() {
            let eq = hull.eq.row(i);
            witness = outside_point(tab, eq, true, gbr, tick)?;
            if witness.is_empty() {
                witness = outside_point(tab, eq, false, gbr, tick)?;
            }
            if !witness.is_empty() {
                break;
            }
            tab.tab_add_eq(eq, tick)?;
        }
        if witness.is_empty() {
            break;
        }
        if tab.samples.is_some() {
            tab.add_sample(&witness);
        }
        if let Some(data) = data {
            add_adjacent_points(hull, witness.clone(), data, tick)?;
        }
        affine_hull_pair(hull, sample::basic_set_from_vec(witness), tick)?;
    }
    Ok(())
}

fn bounded_hull(
    mut data: BasicRelationData,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<BasicRelationData> {
    if simplify::plain_is_empty(&data) {
        return Ok(data);
    }
    let cached = if simplify::plain_is_non_empty(&data) {
        if data.layout().outputs == 0 {
            return Ok(data);
        }
        data.sample.get_mut().clone()
    } else {
        *data.sample.get_mut() = None;
        None
    };
    let mut tab = Tab::from_basic_map(&data, true, tick)?;
    if tab.empty {
        simplify::set_to_empty(&mut data);
        return Ok(data);
    }
    let witness = if let Some(witness) = cached {
        witness
    } else {
        let snapshot = tab.snap();
        let witness = sample::tab_sample(&mut tab, gbr, tick)?;
        tab.rollback(snapshot, tick)?;
        witness
    };
    if witness.is_empty() {
        simplify::set_to_empty(&mut data);
        return Ok(data);
    }
    *tab.bmap
        .as_ref()
        .expect("tracked relation")
        .sample
        .borrow_mut() = Some(witness.clone());
    let mut hull = sample::basic_set_from_vec(witness.clone());
    add_adjacent_points(&mut hull, witness, &data, tick)?;
    extend_affine_hull(&mut tab, &mut hull, Some(&data), gbr, tick)?;
    Ok(hull)
}

fn transform_sample(
    data: &mut BasicRelationData,
    matrix: &super::raw_mat::RawMat,
) -> Option<Vec<Int>> {
    data.sample.get_mut().take().map(|witness| {
        if witness.is_empty() {
            witness
        } else {
            sample::mat_vec_product(matrix, &witness)
        }
    })
}

fn affine_hull_with_cone(
    mut data: BasicRelationData,
    cone: &BasicRelationData,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<BasicRelationData> {
    let dim = cone.layout().outputs;
    let bounded = cone.eq.rows();
    let eq = simplify::matrix_from_rows(&cone.eq, 0..bounded, 1 + dim);
    let (_, u, q) = eq
        .submatrix(0..bounded, 1..1 + dim)
        .to_owned()
        .try_hermite_left(false, true, true, &mut *tick)?;
    let u = u.linear_to_affine(&mut *tick)?;
    let q = q
        .linear_to_affine(&mut *tick)?
        .submatrix(0..1 + bounded, 0..1 + dim)
        .to_owned();
    let witness = transform_sample(&mut data, &q);
    equalities::basic_set_preimage_mat(&mut data, &u, tick)?;
    simplify::drop_constraints_involving(&mut data, 1 + bounded..1 + dim);
    sample::drop_set_dims(&mut data, bounded, dim - bounded);
    *data.sample.get_mut() = witness;
    let mut hull = bounded_hull(data, gbr, tick)?;
    let witness = transform_sample(
        &mut hull,
        &u.submatrix(0..1 + dim, 0..1 + bounded).to_owned(),
    );
    equalities::basic_set_preimage_mat(&mut hull, &q, tick)?;
    *hull.sample.get_mut() = witness;
    Ok(hull)
}

fn underlying_hull(
    data: BasicRelationData,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<BasicRelationData> {
    if simplify::plain_is_empty(&data) {
        return Ok(data);
    }
    let mut cone = data.clone();
    tab::recession_cone(&mut cone, tick)?;
    let dim = cone.layout().outputs;
    match cone.eq.rows() {
        0 => Ok(BasicRelationData::new(
            RowLayout::for_set(0, dim, 0),
            DenseRows::empty(2 + dim),
        )),
        n if n < dim => affine_hull_with_cone(data, &cone, gbr, tick),
        _ => bounded_hull(data, gbr, tick),
    }
}

fn equalities_in_underlying_set(
    data: &BasicRelationData,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<BasicRelationData> {
    let mut underlying = data.clone();
    underlying.update_layout(RowLayout::for_set(0, data.layout().variable_width(), 0));
    underlying.div = DenseRows::empty(1 + data.eq.columns());
    if underlying.eq.rows() == 0 {
        return underlying_hull(underlying, gbr, tick);
    }
    let (forward, backward) = equalities::basic_set_remove_equalities(&mut underlying, tick)?;
    let mut hull = underlying_hull(underlying, gbr, tick)?;
    let witness = transform_sample(&mut hull, &forward);
    equalities::basic_set_preimage_mat(&mut hull, &backward, tick)?;
    *hull.sample.get_mut() = witness;
    Ok(hull)
}

pub(crate) fn detect_equalities(
    data: &mut BasicRelationData,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if data.ineq.rows() == 0
        || data.flags.get().contains(F::EMPTY)
        || data.flags.get().contains(F::ALL_EQUALITIES)
    {
        return Ok(());
    }
    if data.flags.get().contains(F::RATIONAL) {
        tab::implicit_equalities(data, tick)?;
        return simplify::finalize(data, tick);
    }
    let mut hull = equalities_in_underlying_set(data, gbr, tick)?;
    if simplify::plain_is_empty(&hull) {
        simplify::set_to_empty(data);
        return Ok(());
    }
    for i in 0..hull.eq.rows() {
        data.eq.push(hull.eq.row(i).to_vec());
    }
    if hull.eq.rows() != 0 {
        data.clear_flags(F::NO_REDUNDANT | F::NORMALIZED_DIVS);
    }
    *data.sample.get_mut() = hull.sample.get_mut().take();
    data.set_flags(F::NO_IMPLICIT | F::ALL_EQUALITIES);
    simplify::simplify(data, tick)?;
    simplify::finalize(data, tick)
}

pub(crate) fn basic_affine_hull(
    data: &mut BasicRelationData,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    detect_equalities(data, gbr, tick)?;
    simplify::plain_affine_hull(data, tick)
}

pub(crate) fn make_strides_explicit(
    data: &mut BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if (0..data.div.rows()).all(|i| simplify::div_is_known(data, i)) {
        return Ok(());
    }
    simplify::sort_divs(data, &mut *tick)?;
    simplify::gauss(data, &mut *tick)?;
    let known = (0..data.div.rows())
        .take_while(|&i| !data.div.row(i)[0].is_zero())
        .count();
    let first = data.eq.columns() - data.div.rows() + known;
    let count = (0..data.eq.rows())
        .take_while(|&i| seq::any_non_zero(&data.eq.row(i)[first..]))
        .count();
    if count == 0 {
        return Ok(());
    }
    let rows = simplify::matrix_from_rows(&data.eq, 0..count, data.eq.columns());
    let a = rows.submatrix(0..count, first..rows.columns()).to_owned();
    let (h, _, _) = a.try_hermite_left(false, false, false, &mut *tick)?;
    let a = h
        .submatrix(0..count, 0..count)
        .to_owned()
        .linear_to_affine(&mut *tick)?
        .hermite_right_inverse(&mut *tick)?;
    let mut b = super::raw_mat::RawMat::zero(1 + count, first);
    b.row_mut(0)[0] = Int::one();
    for i in 0..count {
        b.row_mut(1 + i).clone_from_slice(&rows.row(i)[..first]);
    }
    let matrix = a.product(&b, &mut *tick)?;
    let denominator = &matrix.row(0)[0];
    if denominator != &1 {
        for i in 1..matrix.rows() {
            if seq::gcd(matrix.row(i)).is_divisible_by(denominator) {
                continue;
            }
            data.alloc_div();
            let mut row = vec![Int::zero(); data.eq.columns()];
            row[..first].clone_from_slice(matrix.row(i));
            *row.last_mut().expect("stride column") = denominator.clone();
            data.eq.push(row);
        }
    }
    simplify::gauss(data, tick)
}

#[allow(dead_code)] // The unbounded tableau entry also serves PIP.
pub(crate) fn tab_detect_equalities(
    tab: &mut Tab,
    cone: &Tab,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let snapshot = tab.snap();
    tab.basis = None;
    sample::set_initial_basis_with_cone(tab, cone, tick)?;
    let samples = tab
        .samples
        .as_ref()
        .ok_or_else(|| IslError::Internal("missing tableau samples".into()))?;
    if tab.n_sample <= tab.n_outside {
        return Err(IslError::Internal("missing interior tableau sample".into()));
    }
    let witness = samples.row(tab.n_outside).to_vec();
    *tab.bmap
        .as_ref()
        .expect("tracked relation")
        .sample
        .borrow_mut() = Some(witness.clone());
    let mut hull = sample::basic_set_from_vec(witness.clone());
    if tab.n_unbounded != 0 {
        hull.eq = DenseRows::empty(witness.len());
        let basis = tab.basis.as_ref().expect("tableau basis");
        for i in 1..=tab.var.len() - tab.n_unbounded {
            let mut row = basis.row(i).to_vec();
            row[0] = -seq::inner_product(&row[1..], &witness[1..]);
            hull.eq.push(row);
        }
        simplify::gauss(&mut hull, &mut *tick)?;
    }
    for i in tab.n_outside + 1..tab.n_sample {
        affine_hull_pair(
            &mut hull,
            sample::basic_set_from_vec(samples.row(i).to_vec()),
            tick,
        )?;
    }
    extend_affine_hull(tab, &mut hull, None, gbr, tick)?;
    if tab.n_unbounded != 0 {
        tab.rollback(snapshot, tick)?;
        if hull.eq.rows() > tab.n_zero {
            for i in 0..hull.eq.rows() {
                let row = hull.eq.row_mut(i);
                seq::normalize(row);
                tab.tab_add_eq(row, tick)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BasicSet, Constraint, Context, LocalSpace};

    #[test]
    fn tableau_hull_detects_bounded_equalities_in_an_unbounded_set() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 2));
            let constraints = [[-1, 2, -2], [3, -2, 2], [0, 0, 1]]
                .map(|row| Constraint::inequality(local.clone(), ctx.int_vec(row)));
            let relation = BasicSet::from_constraints(local, constraints.to_vec()).into_core();
            let data = relation.data();
            let tick = &mut || ctx.check_tick();
            let mut tab = Tab::from_basic_map(data, true, tick).unwrap();
            let mut cone = Tab::from_recession_cone(data, false, tick).unwrap();
            cone.track_bmap(data.clone());
            cone.detect_implicit_equalities(tick).unwrap();
            tab.init_samples();
            tab.add_sample(&[Int::one(), Int::one(), Int::zero()]);

            tab_detect_equalities(&mut tab, &cone, GbrMode::Always, tick).unwrap();
            assert_eq!(tab.n_unbounded, 1);
            assert_eq!(tab.bmap.as_ref().unwrap().ineq.rows(), data.ineq.rows() + 2);
            for sign in [Int::one(), Int::from(-1)] {
                let objective = [Int::zero(), sign.clone(), -&sign];
                let minimum = tab.min(&objective, &Int::one(), false, true, tick).unwrap();
                let tab::TabLpResult::Optimal {
                    numerator,
                    denominator,
                } = minimum
                else {
                    panic!("expected fixed objective")
                };
                assert_eq!(numerator, &denominator * &sign);
            }
        });
    }
}
