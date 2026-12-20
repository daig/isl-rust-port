//! Integer lattice compression and residue classes from affine equalities.

use super::simplify::{self, gauss, plain_fixed, plain_is_empty};
use super::{raw_mat::RawMat, seq};
use crate::LimitResult;
use crate::int::Int;
use crate::relation::{BasicMapFlags as F, BasicRelationData};
use crate::storage::{DenseRows, RowLayout};

fn particular_solution(
    constraints: &RawMat,
    moduli: &[Int],
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<RawMat> {
    let rows = constraints.rows();
    let dim = constraints.columns() - 1;
    let mut system = RawMat::zero(rows, rows + dim);
    let mut rhs = RawMat::zero(1 + rows, 1);
    rhs.row_mut(0)[0] = Int::one();
    for (i, modulus) in moduli.iter().enumerate() {
        tick()?;
        system.row_mut(i)[i] = modulus.clone();
        system.row_mut(i)[rows..].clone_from_slice(&constraints.row(i)[1..]);
        seq::fdiv_r(&mut system.row_mut(i)[rows..], modulus);
        rhs.row_mut(1 + i)[0] = -&constraints.row(i)[0];
        seq::fdiv_r(rhs.row_mut(1 + i), modulus);
    }
    let (hermite, transform, _) = system.try_hermite_left(false, true, false, &mut *tick)?;
    let hermite = hermite
        .submatrix(0..rows, 0..rows)
        .to_owned()
        .linear_to_affine(&mut *tick)?;
    let mut rhs = hermite
        .try_inverse_product(rhs, || tick().map_err(crate::MatrixError::from))
        .map_err(crate::MatrixError::full_rank)?;
    let denominator = rhs.row(0)[0].clone();
    for i in 1..=rows {
        tick()?;
        if !rhs.row(i)[0].is_divisible_by(&denominator) {
            return Ok(RawMat::zero(dim, 0));
        }
        rhs.row_mut(i)[0].div_exact_assign(&denominator);
    }
    transform
        .submatrix(rows..rows + dim, 0..rows)
        .to_owned()
        .product(&rhs.submatrix(1..1 + rows, 0..1).to_owned(), &mut *tick)
}

fn parameter_compression_1(
    b: &RawMat,
    d: &[Int],
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<RawMat> {
    let size = b.columns() - 1;
    let mut u = RawMat::zero(size, size);
    u.row_mut(0).clone_from_slice(&b.row(0)[1..]);
    let u = u
        .try_unimodular_complete(1, || tick().map_err(crate::MatrixError::from))
        .map_err(crate::MatrixError::full_rank)?;
    let mut u = u
        .hermite_right_inverse(|| tick().map_err(crate::MatrixError::from))
        .map_err(crate::MatrixError::full_rank)?;
    for i in 0..size {
        tick()?;
        u.row_mut(i)[0] *= &d[0];
    }
    u.linear_to_affine(tick)
}

fn parameter_compression_multi(
    b: &RawMat,
    d: &[Int],
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<RawMat> {
    let denominator = seq::lcm(d);
    let size = b.columns() - 1;
    let mut a = RawMat::zero(size, b.rows() * size);
    for (i, modulus) in d.iter().enumerate() {
        let mut u = RawMat::zero(size, size);
        u.row_mut(0).clone_from_slice(&b.row(i)[1..]);
        let u = u
            .try_unimodular_complete(1, || tick().map_err(crate::MatrixError::from))
            .map_err(crate::MatrixError::full_rank)?;
        let first_scale = denominator.div_exact(modulus);
        for j in 0..size {
            tick()?;
            let scale = if j == 0 { &first_scale } else { &denominator };
            for k in 0..size {
                a.row_mut(k)[i * size + j] = scale * &u.row(j)[k];
            }
        }
    }
    let (a, _, _) = a.try_hermite_left(false, false, false, &mut *tick)?;
    let mut t = a
        .submatrix(0..size, 0..size)
        .to_owned()
        .linear_to_affine(&mut *tick)?;
    t.row_mut(0)[0] = denominator;
    let t = t
        .hermite_right_inverse(|| tick().map_err(crate::MatrixError::from))
        .map_err(crate::MatrixError::full_rank)?;
    debug_assert_eq!(t.row(0)[0], Int::one());
    t.transpose(tick)
}

pub(crate) fn parameter_compression(
    b: &RawMat,
    mut d: Vec<Int>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<RawMat> {
    tick()?;
    assert!(
        !(b.rows() != d.len() || b.columns() == 0 || d.iter().any(|m| m <= &Int::zero())),
        "invalid modulo constraints"
    );
    let cst = particular_solution(b, &d, &mut tick)?;
    let columns = b.columns();
    if cst.columns() == 0 {
        return Ok(RawMat::zero(columns, 0));
    }
    let mut reduced = Vec::new();
    let mut moduli = Vec::new();
    for (i, modulus) in d.iter_mut().enumerate() {
        tick()?;
        let mut row = b.row(i).to_vec();
        let gcd = seq::gcd(&row[1..]);
        if gcd.is_zero() {
            continue;
        }
        if gcd != 1 {
            seq::scale_down(&mut row[1..], &gcd);
            let common = gcd.gcd(modulus);
            modulus.div_exact_assign(&common);
        }
        reduced.extend(row);
        moduli.push(modulus.clone());
    }
    let b = RawMat::from_packed(moduli.len(), columns, reduced);
    let t = match b.rows() {
        0 => RawMat::identity(columns),
        1 => parameter_compression_1(&b, &moduli, &mut tick)?,
        _ => parameter_compression_multi(&b, &moduli, &mut tick)?,
    };
    let (mut t, _, _) = t.try_hermite_left(false, false, false, &mut tick)?;
    for i in 0..cst.rows() {
        tick()?;
        t.row_mut(1 + i)[0] = cst.row(i)[0].clone();
    }
    Ok(t)
}

pub(crate) fn parameter_compression_ext(
    b: &RawMat,
    coefficients: RawMat,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<RawMat> {
    tick()?;
    let rows = coefficients.rows();
    assert!(
        !(b.rows() != rows || rows > coefficients.columns()),
        "invalid equality matrix dimensions"
    );
    let (coefficients, _, _) = coefficients.try_hermite_left(false, false, false, &mut tick)?;
    let coefficients = coefficients
        .submatrix(0..rows, 0..rows)
        .to_owned()
        .linear_to_affine(&mut tick)?;
    let coefficients = coefficients
        .hermite_right_inverse(|| tick().map_err(crate::MatrixError::from))
        .map_err(crate::MatrixError::full_rank)?;
    let d = vec![coefficients.row(0)[0].clone(); rows];
    let b = coefficients
        .submatrix(1..1 + rows, 1..1 + rows)
        .to_owned()
        .product(b, &mut tick)?;
    parameter_compression(&b, d, tick)
}

pub(crate) fn final_variable_compression(
    constraints: &RawMat,
    first: usize,
    want_t2: bool,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<(RawMat, Option<RawMat>)> {
    tick()?;
    let Some(variables) = constraints
        .columns()
        .checked_sub(1)
        .and_then(|dim| dim.checked_sub(first))
    else {
        panic!("invalid first variable");
    };
    let rows = constraints.rows();
    let width = constraints.columns();
    assert!(variables >= rows, "too many equality constraints");
    let hermite = constraints.submatrix(0..rows, 1 + first..width).to_owned();
    let (hermite, basis, inverse) = hermite.try_hermite_left(false, true, want_t2, &mut tick)?;
    let t2 = if want_t2 {
        Some(RawMat::try_block_diagonal(
            RawMat::identity(1 + first),
            inverse.submatrix(rows..variables, 0..variables).to_owned(),
            &mut tick,
        )?)
    } else {
        None
    };
    let mut affine = RawMat::zero(1 + rows, 1 + first);
    affine.row_mut(0)[0] = Int::one();
    for i in 0..rows {
        tick()?;
        affine
            .row_mut(1 + i)
            .clone_from_slice(&constraints.row(i)[..=first]);
        seq::neg(affine.row_mut(1 + i));
    }
    let hermite = hermite
        .submatrix(0..rows, 0..rows)
        .to_owned()
        .linear_to_affine(&mut tick)?;
    let mut affine = hermite
        .try_inverse_product(affine, || tick().map_err(crate::MatrixError::from))
        .map_err(crate::MatrixError::full_rank)?;
    if affine.row(0)[0] != 1 {
        for i in 1..=rows {
            tick()?;
            let gcd = seq::gcd_with(&affine.row(0)[0], &affine.row(i)[1..]);
            if !affine.row(i)[0].is_divisible_by(&gcd) {
                return Ok((
                    RawMat::zero(width, 0),
                    want_t2.then(|| RawMat::zero(0, width)),
                ));
            }
        }
        affine.normalize(&mut tick)?;
    }
    let u1 = basis
        .submatrix(0..variables, 0..rows)
        .to_owned()
        .linear_to_affine(&mut tick)?;
    let u2 = basis
        .submatrix(0..variables, rows..variables)
        .to_owned()
        .linear_to_affine(&mut tick)?;
    let affine = u1
        .product(&affine, &mut tick)?
        .affine_direct_sum(&u2, &mut tick)?;
    let mut transform = RawMat::zero(width, affine.columns());
    transform.row_mut(0).clone_from_slice(affine.row(0));
    for i in 1..=first {
        tick()?;
        transform.row_mut(i)[i] = affine.row(0)[0].clone();
    }
    for i in 1..affine.rows() {
        tick()?;
        transform.row_mut(first + i).clone_from_slice(affine.row(i));
    }
    Ok((transform, t2))
}

pub(crate) fn variable_compression(
    b: &RawMat,
    want_t2: bool,
    tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<(RawMat, Option<RawMat>)> {
    final_variable_compression(b, 0, want_t2, tick)
}

pub(crate) fn basic_set_dim_residue_class(
    data: &BasicRelationData,
    pos: usize,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<(Int, Int)> {
    tick()?;
    let layout = data.layout();
    assert!(pos < layout.outputs, "set dimension out of bounds");
    let pos = layout.parameters + pos;
    if let Some(value) = plain_fixed(data, 1 + pos) {
        return Ok((Int::zero(), value));
    }
    if plain_is_empty(data) || data.eq.rows() == 0 {
        return Ok((Int::one(), Int::zero()));
    }
    let total = layout.variable_width();
    let rows = data.eq.rows();
    let linear = RawMat::from_packed(
        rows,
        total,
        (0..rows)
            .flat_map(|i| data.eq.row(i)[1..].iter().cloned())
            .collect(),
    );
    let (h, u, _) = linear.try_hermite_left(false, true, false, &mut tick)?;
    if rows > total || h.hermite_first_zero_col(0, rows) < rows {
        let mut scratch = data.clone();
        gauss(&mut scratch, &mut tick)?;
        return basic_set_dim_residue_class(&scratch, pos - layout.parameters, tick);
    }
    let modulo = seq::gcd(&u.row(pos)[rows..]);
    if modulo.is_zero() || modulo == 1 {
        return Ok((Int::one(), Int::zero()));
    }
    let mut rhs = RawMat::zero(1 + rows, 1);
    rhs.row_mut(0)[0] = Int::one();
    for i in 0..rows {
        tick()?;
        rhs.row_mut(1 + i)[0] = -&data.eq.row(i)[0];
    }
    let h = h
        .submatrix(0..rows, 0..rows)
        .to_owned()
        .linear_to_affine(&mut tick)?;
    let rhs = h
        .try_inverse_product(rhs, || tick().map_err(crate::MatrixError::from))
        .map_err(crate::MatrixError::full_rank)?;
    let value = seq::inner_product(
        &u.row(pos)[..rows],
        &(1..=rows)
            .map(|i| rhs.row(i)[0].clone())
            .collect::<Vec<_>>(),
    );
    let denominator = &rhs.row(0)[0];
    if !value.is_divisible_by(denominator) {
        return Ok((Int::one(), Int::zero()));
    }
    let mut residue = value.div_exact(denominator);
    seq::fdiv_r(std::slice::from_mut(&mut residue), &modulo);
    Ok((modulo, residue))
}

pub(crate) fn set_dim_residue_class<'a>(
    disjuncts: impl IntoIterator<Item = &'a BasicRelationData>,
    pos: usize,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<(Int, Int)> {
    tick()?;
    let mut parts = disjuncts.into_iter();
    let Some(first) = parts.next() else {
        return Ok((Int::zero(), Int::zero()));
    };
    let (mut modulo, mut residue) = basic_set_dim_residue_class(first, pos, &mut tick)?;
    for part in parts {
        if modulo == 1 {
            break;
        }
        let (m, r) = basic_set_dim_residue_class(part, pos, &mut tick)?;
        modulo = modulo.gcd(&m).gcd(&(&residue - &r));
        if !modulo.is_zero() {
            seq::fdiv_r(std::slice::from_mut(&mut residue), &modulo);
        }
    }
    Ok((modulo, residue))
}

pub(crate) fn basic_set_preimage_mat(
    data: &mut BasicRelationData,
    transform: &RawMat,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let old = data.layout();
    let input = transform.rows();
    let output = transform.columns();
    assert!(
        !(old.parameters != 0 || old.inputs != 0 || input != 1 + old.outputs || output == 0),
        "matrix preimage requires matching set dimensions and no parameters"
    );
    for (rows, offset) in [(&mut data.eq, 0), (&mut data.ineq, 0), (&mut data.div, 1)] {
        let mut updated = DenseRows::empty(output + offset + old.locals);
        for i in 0..rows.rows() {
            tick()?;
            let src = rows.row(i);
            let mut dst = vec![Int::zero(); updated.columns()];
            if offset != 0 {
                dst[0] = &src[0] * &transform.row(0)[0];
            }
            for (j, coefficient) in src[offset..offset + input].iter().enumerate() {
                seq::addmul(
                    &mut dst[offset..offset + output],
                    coefficient,
                    transform.row(j),
                );
            }
            dst[offset + output..].clone_from_slice(&src[offset + input..]);
            updated.push(dst);
        }
        *rows = updated;
    }
    data.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS);
    *data.sample.get_mut() = None;
    data.update_layout(RowLayout::for_set(0, output - 1, old.locals));
    simplify::simplify(data, tick)?;
    simplify::finalize(data, tick)
}

pub(crate) fn basic_set_remove_equalities(
    data: &mut BasicRelationData,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<(RawMat, RawMat)> {
    let layout = data.layout();
    assert!(
        !(layout.parameters != 0 || layout.inputs != 0),
        "equality compression requires no parameters"
    );
    gauss(data, &mut *tick)?;
    let width = 1 + layout.outputs;
    let identity = || (RawMat::identity(width), RawMat::identity(width));
    if plain_is_empty(data) {
        return Ok(identity());
    }
    assert!(
        data.div.rows() == 0,
        "equality compression requires no local divisions"
    );
    if data.eq.rows() == 0 {
        return Ok(identity());
    }
    let equalities = simplify::matrix_from_rows(&data.eq, 0..data.eq.rows(), width);
    let (forward, backward) = variable_compression(&equalities, true, &mut *tick)?;
    if forward.columns() == 0 {
        simplify::set_to_empty(data);
        return Ok(identity());
    }
    basic_set_preimage_mat(data, &forward, tick)?;
    let backward = backward.expect("missing inverse for equality compression");
    Ok((forward, backward))
}

#[cfg(test)]
mod tests {
    use crate::Context;

    #[test]
    fn compression_honors_quota_and_context_cancellation() {
        let ctx = Context::new();
        let b = ctx.int_mat(vec![vec![1, 2, 3], vec![0, 4, -1]]);
        let d = ctx.int_vec(vec![5, 3]);
        assert_eq!(
            ctx.with_max_operations(1, |_| b.variable_compression())
                .unwrap_err(),
            crate::LimitError::QuotaExceeded { max_operations: 1 },
        );
        assert_eq!(
            ctx.with_max_operations(1, |_| b.parameter_compression(&d))
                .unwrap_err(),
            crate::LimitError::QuotaExceeded { max_operations: 1 },
        );
        ctx.cancel_token().cancel();
        assert_eq!(
            b.variable_compression().unwrap_err(),
            crate::LimitError::Aborted
        );
        assert_eq!(
            b.parameter_compression(&d).unwrap_err(),
            crate::LimitError::Aborted
        );
        ctx.resume();
        assert!(b.variable_compression().is_ok());
        assert!(b.parameter_compression(&d).is_ok());
    }

    #[test]
    fn residue_class_handles_dependent_and_inconsistent_equalities() {
        let ctx = Context::new();
        let local = crate::LocalSpace::from(ctx.set_space(0, 2));
        let basic = |rows: &[[i64; 3]]| {
            let constraints = rows
                .iter()
                .map(|row| crate::Constraint::equality(local.clone(), ctx.int_vec(row.to_vec())))
                .collect();
            crate::BasicSet::from_constraints(local.clone(), constraints)
        };
        let (modulo, residue) = basic(&[[-1, -4, 1], [-2, -8, 2], [-3, -12, 3]])
            .dim_residue_class(1)
            .unwrap();
        assert_eq!((modulo.to_i64(), residue.to_i64()), (Some(4), Some(1)));
        let (modulo, residue) = basic(&[[-1, -4, 1], [-3, -8, 2]])
            .dim_residue_class(1)
            .unwrap();
        assert_eq!((modulo.to_i64(), residue.to_i64()), (Some(1), Some(0)));
    }

    #[test]
    fn compression_rejects_operands_from_different_contexts() {
        let ctx = Context::new();
        let other = Context::new();
        let b = ctx.int_mat(vec![vec![1, 2, 3]]);
        let d = other.int_vec(vec![5]);
        let a = other.int_mat(vec![vec![2]]);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.parameter_compression(&d)))
                .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                || b.parameter_compression_ext(&a)
            ))
            .is_err()
        );
    }
}
