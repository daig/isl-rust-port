// Copyright 2008-2009 Katholieke Universiteit Leuven
// MIT-licensed algorithm from isl_sample.c.

use super::{
    Tick, equalities, gbr, morph,
    raw_mat::RawMat,
    seq, simplify,
    tab::{self, Tab, TabLpResult, TabSnap},
};
use crate::int::Int;
use crate::relation::{BasicMapFlags as F, BasicRelationData};
use crate::storage::{DenseRows, RowLayout};
use crate::{GbrMode, IslError, IslResult};

pub(super) fn tab_equalities(tab: &Tab) -> IslResult<RawMat> {
    let data = tab
        .bmap
        .as_ref()
        .ok_or_else(|| IslError::Internal("tableau has no tracked relation".into()))?;
    let dim = tab.var.len();
    let n_eq = dim + tab.n_dead - tab.col_var.len();
    if tab.empty || n_eq == 0 {
        return Ok(RawMat::zero(0, dim));
    }
    if n_eq == dim {
        return Ok(RawMat::identity(dim));
    }
    let mut eq = RawMat::zero(n_eq, dim);
    let mut row = 0;
    for (i, constraint) in tab.con.iter().enumerate() {
        if constraint.is_row || usize::try_from(constraint.index).is_ok_and(|col| col >= tab.n_dead)
        {
            continue;
        }
        let line = if i < data.eq.rows() {
            data.eq.row(i)
        } else {
            data.ineq.row(i - data.eq.rows())
        };
        eq.row_mut(row).clone_from_slice(&line[1..]);
        row += 1;
    }
    if row != n_eq {
        return Err(IslError::Internal(
            "unexpected number of tableau equalities".into(),
        ));
    }
    Ok(eq)
}

fn initial_basis(tab: &mut Tab, tick: &mut Tick<'_>) -> IslResult<RawMat> {
    let dim = tab.var.len();
    tab.n_unbounded = 0;
    tab.n_zero = dim + tab.n_dead - tab.col_var.len();
    if tab.empty || tab.n_zero == 0 || tab.n_zero == dim {
        return Ok(RawMat::identity(1 + dim));
    }
    let (_, _, q) = tab_equalities(tab)?.try_hermite_left(false, false, true, &mut *tick)?;
    q.linear_to_affine(tick)
}

pub(crate) fn set_initial_basis_with_cone(
    tab: &mut Tab,
    cone: &Tab,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if cone.col_var.len() == cone.n_dead {
        tab.basis = Some(initial_basis(tab, tick)?);
        return Ok(());
    }
    let eq = tab_equalities(tab)?;
    let cone_eq = tab_equalities(cone)?;
    let dim = tab.var.len();
    tab.n_zero = eq.rows();
    tab.n_unbounded = dim - cone_eq.rows();
    let mut combined = RawMat::zero(eq.rows() + cone_eq.rows(), dim);
    for (matrix, first) in [(&eq, 0), (&cone_eq, eq.rows())] {
        for i in 0..matrix.rows() {
            combined.row_mut(first + i).clone_from_slice(matrix.row(i));
        }
    }
    let (_, u, q) = combined.try_hermite_left(false, true, true, &mut *tick)?;
    tab.basis = Some(q.linear_to_affine(&mut *tick)?);
    let data = cone
        .bmap
        .as_ref()
        .ok_or_else(|| IslError::Internal("cone has no tracked relation".into()))?;
    let first = dim - tab.n_unbounded;
    for i in 0..data.ineq.rows() {
        tick()?;
        if cone.is_equality(cone.n_eq + i) {
            continue;
        }
        let mut row = data.ineq.row(i).to_vec();
        let mut transformed = vec![Int::zero(); tab.n_unbounded];
        for (j, coefficient) in row[1..].iter().enumerate() {
            seq::addmul(&mut transformed, coefficient, &u.row(j)[first..]);
        }
        let shift = sum_negative(&transformed);
        if !shift.is_zero() {
            row[0] += &shift;
            tab.extend_cons(1);
            tab.add_ineq(&row, tick)?;
        }
    }
    Ok(())
}

fn sum_negative(row: &[Int]) -> Int {
    row.iter()
        .filter(|&x| x < &0)
        .fold(Int::zero(), |sum, x| &sum + x)
}

fn basis_row(tab: &Tab, level: usize) -> &[Int] {
    tab.basis
        .as_ref()
        .expect("initial sampling basis")
        .row(1 + level)
}

fn compute_bound(tab: &mut Tab, level: usize, max: bool, tick: &mut Tick<'_>) -> IslResult<Int> {
    let mut row = basis_row(tab, level).to_vec();
    if max {
        seq::neg(&mut row[1..]);
    }
    let TabLpResult::Optimal { numerator, .. } = tab.min(&row, &Int::one(), false, false, tick)?
    else {
        return Err(IslError::Internal(
            "expected bounded rational solution".into(),
        ));
    };
    Ok(if max { -numerator } else { numerator })
}

fn fix_level(tab: &mut Tab, level: usize, value: &Int, tick: &mut Tick<'_>) -> IslResult<()> {
    let mut row = basis_row(tab, level).to_vec();
    row[0] = -value;
    tab.add_valid_eq(&row, tick)
}

fn greedy_search(
    tab: &mut Tab,
    min: &mut [Int],
    max: &mut [Int],
    mut level: usize,
    tick: &mut Tick<'_>,
) -> IslResult<bool> {
    let snap = tab.snap();
    loop {
        tick()?;
        let mid = (&min[level] + &max[level]).div_floor(&Int::from(2));
        fix_level(tab, level, &mid, tick)?;
        level += 1;
        if level >= tab.var.len() - tab.n_unbounded || tab.sample_is_integer() {
            return Ok(true);
        }
        min[level] = compute_bound(tab, level, false, tick)?;
        max[level] = compute_bound(tab, level, true, tick)?;
        if min[level] > max[level] {
            tab.rollback(snap, tick)?;
            return Ok(false);
        }
    }
}

pub(super) fn vec_ceil(sample: &mut [Int]) {
    let (denominator, values) = sample.split_first_mut().expect("nonempty sample");
    seq::cdiv_q(values, denominator);
    *denominator = Int::one();
}

pub(super) fn mat_vec_product(matrix: &RawMat, sample: &[Int]) -> Vec<Int> {
    (0..matrix.rows())
        .map(|i| seq::inner_product(matrix.row(i), sample))
        .collect()
}

fn round_in_basis(tab: &Tab, sample: &[Int], tick: &mut Tick<'_>) -> IslResult<Vec<Int>> {
    let basis = tab.basis.as_ref().expect("initial sampling basis");
    let mut rounded = mat_vec_product(basis, sample);
    vec_ceil(&mut rounded);
    let vector = RawMat::from_packed(rounded.len(), 1, rounded);
    let (_, _, values) = basis
        .clone()
        .try_inverse_product::<IslError>(vector, tick)?
        .into_packed();
    Ok(values)
}

pub(crate) fn tab_sample(
    tab: &mut Tab,
    mut gbr_mode: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    if tab.empty {
        return Ok(Vec::new());
    }
    if tab.basis.is_none() {
        tab.basis = Some(initial_basis(tab, tick)?);
    }
    let dim = tab.var.len();
    let bounded = dim - tab.n_unbounded;
    if bounded == 0 {
        return round_in_basis(tab, &tab.get_sample_value(), tick);
    }

    tab.extend_cons(dim + 1);
    let mut min = vec![Int::zero(); dim];
    let mut max = min.clone();
    let mut snaps: Vec<TabSnap> = Vec::with_capacity(dim);
    let mut level = 0;
    let mut init = true;
    let mut reduced = false;
    loop {
        tick()?;
        if init {
            min[level] = compute_bound(tab, level, false, tick)?;
            if tab.sample_is_integer() {
                break;
            }
            max[level] = compute_bound(tab, level, true, tick)?;
            if tab.sample_is_integer() {
                break;
            }
            let choice = min[level] < max[level];
            if choice && greedy_search(tab, &mut min, &mut max, level, tick)? {
                break;
            }
            if !reduced && choice && gbr_mode != GbrMode::Never {
                if gbr_mode == GbrMode::Once {
                    gbr_mode = GbrMode::Never;
                }
                tab.n_zero = level;
                gbr::compute_reduced_basis(tab, gbr_mode == GbrMode::Always, tick)?;
                reduced = true;
                continue;
            }
            reduced = false;
            snaps.push(tab.snap());
        } else {
            min[level] += &Int::one();
        }
        if min[level] > max[level] {
            snaps.pop();
            if level == 0 {
                return Ok(Vec::new());
            }
            level -= 1;
            init = false;
            tab.rollback(snaps[level], tick)?;
            continue;
        }
        fix_level(tab, level, &min[level], tick)?;
        if level + 1 == bounded {
            break;
        }
        level += 1;
        init = true;
    }
    let sample = tab.get_sample_value();
    if tab.n_unbounded != 0 && sample[0] != 1 {
        round_in_basis(tab, &sample, tick)
    } else {
        Ok(sample)
    }
}

fn zero_sample(dim: usize) -> Vec<Int> {
    let mut sample = vec![Int::zero(); 1 + dim];
    sample[0] = Int::one();
    sample
}

fn interval_sample(mut data: BasicRelationData, tick: &mut Tick<'_>) -> IslResult<Vec<Int>> {
    simplify::simplify(&mut data, tick)?;
    if simplify::plain_is_empty(&data) {
        return Ok(Vec::new());
    }
    let (row, remaining) = if data.eq.rows() > 0 {
        (data.eq.row(0), 0)
    } else if data.ineq.rows() > 0 {
        (data.ineq.row(0), 1)
    } else {
        return Ok(zero_sample(1));
    };
    let sample = vec![
        Int::one(),
        if row[1] == 1 {
            -&row[0]
        } else {
            row[0].clone()
        },
    ];
    if remaining > 0
        && (remaining..data.ineq.rows()).any(|i| seq::inner_product(&sample, data.ineq.row(i)) < 0)
    {
        return Ok(Vec::new());
    }
    Ok(sample)
}

fn sample_eq(
    mut data: BasicRelationData,
    bounded: bool,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    let (transform, _) = equalities::basic_set_remove_equalities(&mut data, tick)?;
    let sample = if bounded {
        sample_bounded(&data, gbr, tick)?
    } else {
        basic_set_sample_data(&data, false, gbr, tick)?
    };
    if sample.is_empty() {
        Ok(sample)
    } else {
        Ok(mat_vec_product(&transform, &sample))
    }
}

pub(super) fn drop_set_dims(data: &mut BasicRelationData, first: usize, len: usize) {
    data.drop_columns(1 + first, len);
    let layout = data.layout();
    data.update_layout(RowLayout::for_set(0, layout.outputs - len, 0));
    data.clear_flags(F::COORDINATE_FACTS);
    *data.sample.get_mut() = None;
}

fn factored_sample(
    mut data: BasicRelationData,
    factors: morph::FactorBasis,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    debug_assert_eq!(factors.map.rows(), data.eq.columns());
    equalities::basic_set_preimage_mat(&mut data, &factors.inv, tick)?;
    let dim = data.layout().outputs;
    let mut result = vec![Int::one()];
    let mut first = 0;
    for len in factors.groups {
        let mut factor = data.clone();
        let end = first + len;
        simplify::drop_constraints_involving(&mut factor, 1 + end..1 + dim);
        simplify::drop_constraints_involving(&mut factor, 1..1 + first);
        drop_set_dims(&mut factor, end, dim - end);
        drop_set_dims(&mut factor, 0, first);
        let sample = sample_bounded(&factor, gbr, tick)?;
        if sample.is_empty() {
            return Ok(sample);
        }
        result.extend(sample.into_iter().skip(1));
        first = end;
    }
    Ok(mat_vec_product(&factors.inv, &result))
}

fn sample_bounded(
    data: &BasicRelationData,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    tick()?;
    if simplify::plain_is_empty(data) {
        return Ok(Vec::new());
    }
    match data.layout().outputs {
        0 => return Ok(zero_sample(0)),
        1 => return interval_sample(data.clone(), tick),
        _ => {}
    }
    if data.eq.rows() != 0 {
        return sample_eq(data.clone(), true, gbr, tick);
    }
    if let Some(factors) = morph::factor_basis(data, tick)? {
        return factored_sample(data.clone(), factors, gbr, tick);
    }

    let mut tab = Tab::from_basic_map(data, true, tick)?;
    if tab.empty {
        data.set_flags(F::EMPTY);
        return Ok(Vec::new());
    }
    if !data.flags.get().contains(F::NO_IMPLICIT) {
        tab.detect_implicit_equalities(tick)?;
    }
    let sample = tab_sample(&mut tab, gbr, tick)?;
    if !sample.is_empty() {
        *data.sample.borrow_mut() = Some(sample.clone());
    }
    Ok(sample)
}

pub(super) fn plug_in(
    data: &mut BasicRelationData,
    sample: &[Int],
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let rows = data.eq.columns();
    let mut transform = RawMat::zero(rows, 1 + rows - sample.len());
    for (i, value) in sample.iter().enumerate() {
        transform.row_mut(i)[0] = value.clone();
    }
    for i in sample.len()..rows {
        transform.row_mut(i)[1 + i - sample.len()] = Int::one();
    }
    equalities::basic_set_preimage_mat(data, &transform, tick)
}

fn rational_sample(data: &BasicRelationData, tick: &mut Tick<'_>) -> IslResult<Vec<Int>> {
    let tab = Tab::from_basic_map(data, false, tick)?;
    Ok(if tab.empty {
        Vec::new()
    } else {
        tab.get_sample_value()
    })
}

fn round_up_in_cone(
    sample: Vec<Int>,
    mut cone: BasicRelationData,
    transform: &RawMat,
    bounded: usize,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    if sample.first() == Some(&Int::one()) {
        return Ok(sample);
    }
    if sample.is_empty() {
        return Err(IslError::Internal("missing sample in cone".into()));
    }
    equalities::basic_set_preimage_mat(&mut cone, transform, tick)?;
    if bounded != 0 {
        simplify::eliminate_vars(&mut cone, 0, bounded, tick)?;
        drop_set_dims(&mut cone, 0, bounded);
        simplify::simplify(&mut cone, tick)?;
        simplify::finalize(&mut cone, &mut *tick)?;
    }
    for i in 0..cone.ineq.rows() {
        let row = cone.ineq.row_mut(i);
        let shift = seq::inner_product(&row[1..], &sample[1..]).div_ceil(&sample[0]);
        row[0] = &sum_negative(&row[1..]) - &shift;
    }
    let mut shifted = rational_sample(&cone, tick)?;
    if shifted.is_empty() {
        return Err(IslError::Internal("missing sample in shifted cone".into()));
    }
    vec_ceil(&mut shifted);
    Ok(shifted)
}

pub(super) fn sample_with_cone(
    mut data: BasicRelationData,
    cone: BasicRelationData,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    let dim = cone.layout().outputs;
    let bounded = cone.eq.rows();
    let eq = simplify::matrix_from_rows(&cone.eq, 0..bounded, 1 + dim);
    let (_, u, _) = eq
        .submatrix(0..bounded, 1..1 + dim)
        .to_owned()
        .try_hermite_left(false, true, false, &mut *tick)?;
    let transform = u.linear_to_affine(&mut *tick)?;
    equalities::basic_set_preimage_mat(&mut data, &transform, tick)?;
    let mut projection = data.clone();
    simplify::drop_constraints_involving(&mut projection, 1 + bounded..1 + dim);
    drop_set_dims(&mut projection, bounded, dim - bounded);
    let mut sample = sample_bounded(&projection, gbr, tick)?;
    if sample.is_empty() {
        return Ok(sample);
    }
    plug_in(&mut data, &sample, tick)?;
    let cone_sample = rational_sample(&data, tick)?;
    let rounded = round_up_in_cone(cone_sample, cone, &transform, bounded, tick)?;
    sample.extend(rounded.into_iter().skip(1));
    Ok(mat_vec_product(&transform, &sample))
}

pub(crate) fn basic_set_sample_vec(
    core: &mut std::rc::Rc<crate::relation::RelationCore>,
    bounded: bool,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    basic_set_sample_data(core.data(), bounded, gbr, tick)
}

pub(crate) fn basic_set_sample_data(
    data: &BasicRelationData,
    bounded: bool,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    tick()?;
    if simplify::plain_is_empty(data) {
        return Ok(Vec::new());
    }
    let layout = data.layout();
    if layout.parameters + layout.inputs + layout.locals != 0 {
        return Err(IslError::Invalid(
            "sampling requires an underlying set".into(),
        ));
    }
    if simplify::plain_is_non_empty(data) {
        return Ok(data.sample.borrow().as_ref().expect("valid sample").clone());
    }
    *data.sample.borrow_mut() = None;
    if data.eq.rows() != 0 {
        return sample_eq(data.clone(), bounded, gbr, tick);
    }
    match layout.outputs {
        0 => return Ok(zero_sample(0)),
        1 => return interval_sample(data.clone(), tick),
        _ => {}
    }
    if !bounded {
        let mut cone = data.clone();
        tab::recession_cone(&mut cone, tick)?;
        if cone.eq.rows() < layout.outputs {
            return sample_with_cone(data.clone(), cone, gbr, tick);
        }
    }
    sample_bounded(data, gbr, tick)
}

pub(crate) fn basic_set_from_vec(sample: Vec<Int>) -> BasicRelationData {
    let dim = sample.len() - 1;
    let mut data = BasicRelationData::new(RowLayout::for_set(0, dim, 0), DenseRows::empty(2 + dim));
    for i in (0..dim).rev() {
        let mut eq = vec![Int::zero(); 1 + dim];
        eq[0] = -&sample[1 + i];
        eq[1 + i] = sample[0].clone();
        data.eq.push(eq);
    }
    *data.sample.get_mut() = Some(sample);
    data
}
