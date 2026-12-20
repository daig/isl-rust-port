//! Normalize, simplify, and eliminate variables in basic relations.

use super::raw_mat::RawMat;
use super::{
    Tick, seq,
    tab::{self, Tab, TabLpResult},
};
use crate::LimitResult;
use crate::int::Int;
use crate::relation::{BasicMapFlags as F, BasicRelationData};
use crate::storage::DenseRows;
use core::cmp::Ordering;
use core::ops::Range;

fn div_offset(data: &BasicRelationData) -> usize {
    data.eq.columns() - data.div.rows()
}

fn drop_equality(data: &mut BasicRelationData, pos: usize) {
    data.eq.drop_rows(pos, 1);
}

pub(crate) fn drop_inequality(data: &mut BasicRelationData, pos: usize) {
    if pos + 1 != data.ineq.rows() {
        data.clear_flags(F::SORTED);
    }
    data.ineq.swap_remove_row(pos);
}

fn free_equality(data: &mut BasicRelationData, n: usize) {
    data.eq.drop_rows(data.eq.rows() - n, n);
}

fn free_inequality(data: &mut BasicRelationData, n: usize) {
    data.ineq.drop_rows(data.ineq.rows() - n, n);
}

pub(crate) fn drop_div(data: &mut BasicRelationData, pos: usize) {
    let column = div_offset(data) + pos;
    data.div.drop_rows(pos, 1);
    data.drop_columns(column, 1);
    data.clear_flags(F::NO_REDUNDANT | F::SORTED | F::REDUCED_COEFFICIENTS);
    *data.sample.get_mut() = None;
}

pub(crate) fn set_to_empty(data: &mut BasicRelationData) {
    let start = div_offset(data);
    let n_div = data.div.rows();
    data.div.drop_rows(0, n_div);
    data.drop_columns(start, n_div);
    free_inequality(data, data.ineq.rows());
    free_equality(data, data.eq.rows());
    data.eq.push_zero_row();
    data.eq.row_mut(0)[0] = Int::one();
    data.clear_flags(
        F::NO_IMPLICIT | F::NO_REDUNDANT | F::SORTED | F::ALL_EQUALITIES | F::REDUCED_COEFFICIENTS,
    );
    data.set_flags(F::EMPTY | F::FINAL | F::NORMALIZED_DIVS);
    *data.sample.get_mut() = None;
}

pub(crate) fn swap_div(data: &mut BasicRelationData, a: usize, b: usize) {
    if a == b {
        return;
    }
    let start = div_offset(data);
    data.div.swap_rows(a, b);
    for rows in [&mut data.eq, &mut data.ineq] {
        for i in 0..rows.rows() {
            rows.row_mut(i).swap(start + a, start + b);
        }
    }
    for i in 0..data.div.rows() {
        data.div.row_mut(i).swap(1 + start + a, 1 + start + b);
    }
    if let Some(sample) = data
        .sample
        .get_mut()
        .as_mut()
        .filter(|v| v.len() == data.eq.columns())
    {
        sample.swap(start + a, start + b);
    }
    data.clear_flags(F::SORTED);
}

pub(crate) fn order_divs(
    data: &mut BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let start = 1 + div_offset(data);
    let n = data.div.rows();
    for i in 0..n {
        for attempts in 0..=n - i {
            tick()?;
            let row = data.div.row(i);
            if row[0].is_zero() {
                break;
            }
            let Some(offset) = seq::first_non_zero(&row[start + i..]) else {
                break;
            };
            assert!(
                !(offset == 0 || attempts == n - i),
                "cyclic integer division"
            );
            swap_div(data, i, i + offset);
        }
    }
    Ok(())
}

pub(crate) fn sort_divs(
    data: &mut BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    order_divs(data, &mut tick)?;
    let start = 1 + div_offset(data);
    for i in 1..data.div.rows() {
        for j in (0..i).rev() {
            tick()?;
            let a = data.div.row(j);
            let b = data.div.row(j + 1);
            let last = |row: &[Int], pos| {
                if row[0].is_zero() {
                    start + pos
                } else {
                    seq::last_non_zero(row).expect("known div")
                }
            };
            if a[0].is_zero() && b[0].is_zero()
                || last(a, j).cmp(&last(b, j + 1)).then_with(|| seq::cmp(a, b)) != Ordering::Greater
            {
                break;
            }
            swap_div(data, j, j + 1);
        }
    }
    Ok(())
}

pub(crate) fn div_constraint(data: &BasicRelationData, div: usize, sign: i32) -> Vec<Int> {
    let definition = data.div.row(div);
    let mut row = definition[1..].to_vec();
    let pos = div_offset(data) + div;
    row[pos] = -&definition[0];
    if sign >= 0 {
        seq::neg(&mut row);
        row[0] += &definition[0];
        row[0] -= &Int::one();
    }
    row
}

pub(crate) fn add_div_constraint(data: &mut BasicRelationData, div: usize, sign: i32) {
    data.ineq.push(div_constraint(data, div, sign));
    data.clear_flags(
        F::NO_IMPLICIT | F::NO_REDUNDANT | F::SORTED | F::ALL_EQUALITIES | F::REDUCED_COEFFICIENTS,
    );
}

pub(crate) fn add_div_constraints(data: &mut BasicRelationData, div: usize) {
    add_div_constraint(data, div, -1);
    add_div_constraint(data, div, 1);
}

pub(crate) fn is_div_constraint(data: &BasicRelationData, row: &[Int], div: usize) -> bool {
    let pos = div_offset(data) + div;
    let definition = data.div.row(div);
    if seq::any_non_zero(&row[pos + 1..]) {
        return false;
    }
    if row[pos] == definition[0] {
        row[0] == &(&definition[0] - &definition[1]) - &Int::one()
            && seq::is_neg(&row[1..pos], &definition[2..=pos])
    } else {
        row[pos] == -&definition[0] && row[..pos] == definition[1..=pos]
    }
}

pub(crate) fn expand_divs(
    data: &mut BasicRelationData,
    div: &DenseRows,
    exp: &[usize],
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let old = data.div.rows();
    if div.rows() < old
        || div.columns() != 1 + div_offset(data) + div.rows()
        || exp.len() != old
        || exp.last().is_some_and(|&i| i >= div.rows())
        || !exp.windows(2).all(|pair| pair[0] < pair[1])
    {
        panic!("not a division expansion");
    }
    for _ in old..div.rows() {
        tick()?;
        data.alloc_div();
    }
    for (i, &target) in exp.iter().enumerate().rev() {
        tick()?;
        if i == target {
            break;
        }
        swap_div(data, i, target);
    }
    let mut old = exp.iter().copied().peekable();
    for i in 0..div.rows() {
        tick()?;
        if old.next_if_eq(&i).is_some() {
            continue;
        }
        data.div.row_mut(i).clone_from_slice(div.row(i));
        if !div.row(i)[0].is_zero() {
            add_div_constraints(data, i);
        }
    }
    Ok(())
}

pub(crate) fn div_is_known(data: &BasicRelationData, i: usize) -> bool {
    let mut needed = vec![false; 1 + i];
    needed[i] = true;
    let start = 1 + div_offset(data);
    for j in (0..=i).rev() {
        if !needed[j] {
            continue;
        }
        let row = data.div.row(j);
        if row[0].is_zero() {
            return false;
        }
        for (needed, value) in needed[..j].iter_mut().zip(&row[start..start + j]) {
            *needed |= !value.is_zero();
        }
    }
    true
}

pub(crate) fn align_divs(
    dst: &mut BasicRelationData,
    src: &BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let start = 1 + div_offset(src);
    for i in 0..src.div.rows() {
        tick()?;
        if !div_is_known(src, i) {
            dst.alloc_div();
            continue;
        }
        let end = start + i;
        let j = (i..dst.div.rows()).find(|&j| {
            let row = dst.div.row(j);
            row[..end] == src.div.row(i)[..end] && !seq::any_non_zero(&row[end..])
        });
        let j = if let Some(j) = j {
            j
        } else {
            let j = dst.alloc_div();
            dst.div.row_mut(j)[..end].clone_from_slice(&src.div.row(i)[..end]);
            add_div_constraints(dst, j);
            j
        };
        swap_div(dst, i, j);
    }
    if src.div.rows() == 0 {
        Ok(())
    } else {
        order_divs(dst, tick)
    }
}

pub(crate) fn shift_div(data: &mut BasicRelationData, div: usize, pos: usize, shift: &Int) {
    if shift.is_zero() {
        return;
    }
    let column = div_offset(data) + div;
    let denominator = data.div.row(div)[0].clone();
    data.div.row_mut(div)[1 + pos].addmul(shift, &denominator);
    for rows in [&mut data.eq, &mut data.ineq] {
        for i in 0..rows.rows() {
            let row = rows.row_mut(i);
            let coefficient = row[column].clone();
            row[pos].submul(shift, &coefficient);
        }
    }
    for i in 0..data.div.rows() {
        let row = data.div.row_mut(i);
        if !row[0].is_zero() {
            let coefficient = row[1 + column].clone();
            row[1 + pos].submul(shift, &coefficient);
        }
    }
    if let Some(sample) = data
        .sample
        .get_mut()
        .as_mut()
        .filter(|v| v.len() == data.eq.columns())
    {
        let value = sample[pos].clone();
        sample[column].addmul(shift, &value);
    }
}

fn modify_inequality(data: &BasicRelationData, equivalent: bool) {
    data.clear_flags(F::SORTED | F::REDUCED_COEFFICIENTS);
    if !equivalent {
        data.clear_flags(F::NO_REDUNDANT | F::NO_IMPLICIT);
    }
}

fn scale_down_inequality(data: &mut BasicRelationData, i: usize, factor: &Int) {
    if factor.is_zero() || factor == &Int::one() {
        return;
    }
    let row = data.ineq.row_mut(i);
    row[0] = row[0].div_floor(factor);
    seq::scale_down(&mut row[1..], factor);
    modify_inequality(data, false);
}

pub(crate) fn normalize_constraints(
    data: &mut BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let rational = data.flags.get().contains(F::RATIONAL);
    for i in (0..data.eq.rows()).rev() {
        tick()?;
        let row = data.eq.row_mut(i);
        let gcd = seq::gcd(&row[1..]);
        if gcd.is_zero() {
            if !row[0].is_zero() {
                set_to_empty(data);
                return Ok(());
            }
            drop_equality(data, i);
        } else {
            let gcd = if rational { gcd.gcd(&row[0]) } else { gcd };
            if gcd != 1 {
                if !row[0].is_divisible_by(&gcd) {
                    set_to_empty(data);
                    return Ok(());
                }
                seq::scale_down(row, &gcd);
            }
        }
    }
    for i in (0..data.ineq.rows()).rev() {
        tick()?;
        let row = data.ineq.row(i);
        let gcd = seq::gcd(&row[1..]);
        if gcd.is_zero() {
            if row[0] < 0 {
                set_to_empty(data);
                break;
            }
            drop_inequality(data, i);
        } else {
            let gcd = if rational { gcd.gcd(&row[0]) } else { gcd };
            scale_down_inequality(data, i, &gcd);
        }
    }
    Ok(())
}

pub(crate) fn reduce_div_coefficients(
    data: &mut BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let two = Int::from(2);
    for i in 0..data.div.rows() {
        let denominator = data.div.row(i)[0].clone();
        if denominator.is_zero() {
            continue;
        }
        for pos in 0..data.eq.columns() {
            tick()?;
            let value = &data.div.row(i)[1 + pos];
            let doubled = &two * value;
            if doubled.cmp_abs(&denominator) == Ordering::Less || doubled == denominator {
                continue;
            }
            let mut shift = value.div_floor(&denominator);
            if &two * &(value - &(&shift * &denominator)) > denominator {
                shift += &Int::one();
            }
            shift_div(data, i, pos, &-shift);
        }
    }
    Ok(())
}

pub(crate) fn normalize_div_expression(row: &mut [Int]) {
    if row[0].is_zero() {
        return;
    }
    let gcd = seq::gcd_with(&row[0], &row[2..]);
    if gcd != 1 {
        row[1] = row[1].div_floor(&gcd);
        row[0].div_exact_assign(&gcd);
        seq::scale_down(&mut row[2..], &gcd);
    }
}

pub(crate) fn normalize_div_expressions(
    data: &mut BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    for i in 0..data.div.rows() {
        tick()?;
        normalize_div_expression(data.div.row_mut(i));
    }
    Ok(())
}

fn mark_progress(progress: &mut Option<&mut bool>) {
    if let Some(progress) = progress.as_deref_mut() {
        *progress = true;
    }
}

pub(crate) struct EqualityPivot<'a> {
    pub(crate) row: &'a [Int],
    pub(crate) index: Option<usize>,
    pub(crate) keep_divs: bool,
    pub(crate) equivalent: bool,
}

pub(crate) fn eliminate_var_using_equality(
    data: &mut BasicRelationData,
    pos: usize,
    pivot: &EqualityPivot<'_>,
    progress: &mut Option<&mut bool>,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let start = div_offset(data);
    let eq = pivot.row;
    let last_div = seq::last_non_zero(&eq[start..]);
    for k in 0..data.eq.rows() {
        tick()?;
        let row = data.eq.row_mut(k);
        if Some(k) == pivot.index || row[pos].is_zero() {
            continue;
        }
        mark_progress(progress);
        seq::elim(row, eq, pos, None);
        seq::normalize(row);
    }
    for k in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row_mut(k);
        if row[pos].is_zero() {
            continue;
        }
        mark_progress(progress);
        seq::elim(row, eq, pos, None);
        let gcd = seq::gcd(row);
        scale_down_inequality(data, k, &gcd);
        modify_inequality(data, pivot.equivalent);
    }
    for k in 0..data.div.rows() {
        tick()?;
        let row = data.div.row_mut(k);
        if row[0].is_zero() || row[1 + pos].is_zero() {
            continue;
        }
        mark_progress(progress);
        if last_div.is_none_or(|last| pivot.keep_divs && last < k) {
            let (denominator, numerator) = row.split_first_mut().expect("division denominator");
            seq::elim(numerator, eq, pos, Some(denominator));
            normalize_div_expression(row);
        } else {
            seq::clr(row);
        }
    }
    Ok(())
}

fn set_div_from_eq(
    data: &mut BasicRelationData,
    div: usize,
    eq: usize,
    progress: &mut Option<&mut bool>,
) {
    let start = div_offset(data);
    let eq = data.eq.row(eq);
    if !data.div.row(div)[0].is_zero()
        || (0..div).any(|i| !eq[start + i].is_zero() && data.div.row(i)[0].is_zero())
    {
        return;
    }
    let row = data.div.row_mut(div);
    row[0] = eq[start + div].clone();
    row[1..].clone_from_slice(eq);
    seq::neg(&mut row[1..]);
    row[1 + start + div] = Int::zero();
    mark_progress(progress);
}

/// Use the last available variable as each pivot. The callbacks let a
/// caller update parallel equality storage in the same row order.
pub(crate) fn gauss5(
    data: &mut BasicRelationData,
    mut progress: Option<&mut bool>,
    mut swap: Option<&mut dyn FnMut(usize, usize) -> LimitResult<()>>,
    drop: Option<&mut dyn FnMut(usize) -> LimitResult<()>>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    if swap.is_none() && drop.is_none() {
        order_divs(data, &mut tick)?;
    }
    let start = div_offset(data);
    let n_eq = data.eq.rows();
    let mut done = 0;
    for pos in (1..data.eq.columns()).rev() {
        tick()?;
        if done == n_eq {
            break;
        }
        let Some(k) = (done..n_eq).find(|&i| !data.eq.row(i)[pos].is_zero()) else {
            continue;
        };
        if k != done {
            data.eq.swap_rows(k, done);
            if let Some(swap) = swap.as_deref_mut() {
                swap(k, done)?;
            }
        }
        if data.eq.row(done)[pos] < 0 {
            seq::neg(data.eq.row_mut(done));
        }
        let eq = data.eq.row(done).to_vec();
        eliminate_var_using_equality(
            data,
            pos,
            &EqualityPivot {
                row: &eq,
                index: Some(done),
                keep_divs: true,
                equivalent: true,
            },
            &mut progress,
            &mut tick,
        )?;
        if pos >= start {
            set_div_from_eq(data, pos - start, done, &mut progress);
        }
        done += 1;
    }
    if done == n_eq {
        return Ok(());
    }
    if (done..n_eq).any(|i| !data.eq.row(i)[0].is_zero()) {
        if let Some(drop) = drop {
            drop(n_eq)?;
        }
        set_to_empty(data);
    } else {
        free_equality(data, n_eq - done);
        if let Some(drop) = drop {
            drop(n_eq - done)?;
        }
    }
    Ok(())
}

pub(crate) fn gauss(
    data: &mut BasicRelationData,
    tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    gauss5(data, None, None, None, tick)
}

pub(crate) fn constraint_cmp(a: &[Int], b: &[Int]) -> Ordering {
    let last = seq::last_non_zero(&a[1..]);
    last.cmp(&seq::last_non_zero(&b[1..])).then_with(|| {
        let index = last.map_or(0, |i| i + 1);
        a[index]
            .cmp_abs(&b[index])
            .then_with(|| b[index].cmp(&a[index]))
            .then_with(|| seq::cmp(&a[1..], &b[1..]))
    })
}

pub(crate) fn sort_constraints(data: &mut BasicRelationData) {
    if data.ineq.rows() != 0 && !data.flags.get().contains(F::SORTED) {
        data.ineq.sort_rows_by(constraint_cmp);
        data.set_flags(F::SORTED);
    }
}

fn drop_constraints_by(data: &mut BasicRelationData, mut drop: impl FnMut(&[Int]) -> bool) {
    for i in (0..data.eq.rows()).rev() {
        if drop(data.eq.row(i)) {
            drop_equality(data, i);
        }
    }
    for i in (0..data.ineq.rows()).rev() {
        if drop(data.ineq.row(i)) {
            drop_inequality(data, i);
        }
    }
}

pub(crate) fn drop_constraints_involving(data: &mut BasicRelationData, range: Range<usize>) {
    if !range.is_empty() {
        drop_constraints_by(data, |row| seq::any_non_zero(&row[range.clone()]));
    }
}

pub(crate) fn remove_redundant_divs(
    data: &mut BasicRelationData,
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let start = div_offset(data);
    for i in (0..data.div.rows()).rev() {
        tick()?;
        let pos = start + i;
        if (0..data.eq.rows()).any(|j| !data.eq.row(j)[pos].is_zero())
            || (0..data.ineq.rows()).any(|j| {
                let row = data.ineq.row(j);
                !row[pos].is_zero() && !is_div_constraint(data, row, i)
            })
            || (0..data.div.rows()).any(|j| {
                let row = data.div.row(j);
                !row[0].is_zero() && !row[1 + pos].is_zero()
            })
        {
            continue;
        }
        drop_constraints_involving(data, pos..pos + 1);
        drop_div(data, i);
    }
    Ok(())
}

pub(crate) fn mark_final(data: &BasicRelationData) {
    data.set_flags(F::FINAL);
}

pub(crate) fn finalize(
    data: &mut BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    remove_redundant_divs(data, &mut tick)?;
    mark_final(data);
    Ok(())
}

pub(crate) fn plain_affine_hull(
    data: &mut BasicRelationData,
    tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    free_inequality(data, data.ineq.rows());
    finalize(data, tick)
}

pub(crate) fn plain_is_empty(data: &BasicRelationData) -> bool {
    data.flags.get().contains(F::EMPTY)
}

pub(crate) fn plain_is_universe(data: &BasicRelationData) -> bool {
    data.eq.rows() == 0 && data.ineq.rows() == 0
}

pub(crate) fn plain_fixed(data: &BasicRelationData, pos: usize) -> Option<Int> {
    let mut end = data.eq.columns();
    for i in 0..data.eq.rows() {
        let row = data.eq.row(i);
        while end > pos && row[end - 1].is_zero() {
            end -= 1;
        }
        if end <= pos {
            break;
        }
        if end == pos + 1 {
            return (row[pos] == 1
                && !seq::any_non_zero(&row[1..pos])
                && !seq::any_non_zero(&row[pos + 1..]))
            .then(|| -&row[0]);
        }
    }
    None
}

pub(crate) fn plain_gist(
    data: &mut BasicRelationData,
    context: &BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    tick()?;
    if plain_is_universe(context)
        || plain_is_universe(data)
        || plain_is_empty(context)
        || plain_is_empty(data)
    {
        return Ok(());
    }
    assert!(
        !(0..context.div.rows()).any(|i| context.div.row(i)[0].is_zero()),
        "context has unknown divs"
    );
    let mut context = context.clone();
    order_divs(&mut context, &mut tick)?;
    align_divs(data, &context, &mut tick)?;
    gauss(data, &mut tick)?;
    if plain_is_empty(data) {
        return Ok(());
    }
    sort_constraints(data);
    sort_constraints(&mut context);
    let width = context.eq.columns();
    let mut j = context.ineq.rows();
    for i in (0..data.ineq.rows()).rev() {
        tick()?;
        let row = data.ineq.row(i);
        if seq::any_non_zero(&row[width..]) {
            continue;
        }
        while j != 0 && constraint_cmp(&row[..width], context.ineq.row(j - 1)) == Ordering::Less {
            j -= 1;
        }
        if j == 0 {
            break;
        }
        if constraint_cmp(&row[..width], context.ineq.row(j - 1)) == Ordering::Equal {
            j -= 1;
            if row[0] == context.ineq.row(j)[0] {
                drop_inequality(data, i);
            }
        }
    }
    let mut j = context.eq.rows();
    for i in (0..data.eq.rows()).rev() {
        tick()?;
        let row = data.eq.row(i);
        if seq::any_non_zero(&row[width..]) {
            break;
        }
        let last = seq::last_non_zero(&row[1..width]);
        while j != 0 && last > seq::last_non_zero(&context.eq.row(j - 1)[1..]) {
            j -= 1;
        }
        if j == 0 {
            break;
        }
        if last == seq::last_non_zero(&context.eq.row(j - 1)[1..]) {
            j -= 1;
            if &row[..width] == context.eq.row(j) {
                drop_equality(data, i);
            }
        }
    }
    finalize(data, tick)
}

fn floor_remainder(value: &Int, divisor: &Int) -> Int {
    value - &(&value.div_floor(divisor) * divisor)
}

fn is_residue(base: &[Int], row: &[Int], sum: &Int) -> Option<Int> {
    let mut gcd = Int::zero();
    for (a, b) in base[1..].iter().zip(&row[1..]) {
        if !a.is_zero() {
            if a != b {
                return None;
            }
        } else if !b.is_zero() {
            gcd = gcd.gcd(b);
            if &gcd <= sum {
                return None;
            }
        }
    }
    (!gcd.is_zero()).then_some(gcd)
}

fn residue_exceeded(a: &Int, b: &Int, n: &Int, sum: &Int) -> bool {
    &(&floor_remainder(&(a - b), n) + sum) >= n
}

fn check_for_residues_in_divs(
    data: &mut BasicRelationData,
    bounds: [&[Int]; 2],
    pos: usize,
    sum: &Int,
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    let mut modified = false;
    for i in 0..data.div.rows() {
        tick()?;
        let row = data.div.row_mut(i);
        if &row[0] <= sum || row[1 + pos].is_zero() {
            continue;
        }
        let Some(base) = bounds.iter().find(|base| row[1 + pos] == base[pos]) else {
            continue;
        };
        let gcd = if row[2..] == base[1..] {
            row[0].clone()
        } else if let Some(gcd) = is_residue(base, &row[1..], sum) {
            gcd
        } else {
            continue;
        };
        if residue_exceeded(&row[1], &base[0], &gcd, sum) || !row[0].is_divisible_by(&gcd) {
            continue;
        }
        seq::sub(&mut row[1..], base);
        modified = true;
    }
    Ok(modified)
}

fn has_nested_unit_div(data: &BasicRelationData, base: &[Int], row: &[Int], n: &Int) -> bool {
    let start = div_offset(data);
    (0..data.div.rows()).any(|i| {
        let div = data.div.row(i);
        base[start + i].is_zero()
            && row[start + i].cmp_abs(n) == Ordering::Equal
            && !div[0].is_zero()
            && seq::any_non_zero(&div[1 + start..])
    })
}

fn check_for_residues(
    data: &mut BasicRelationData,
    k: usize,
    l: usize,
    sum: &Int,
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    if data.flags.get().contains(F::RATIONAL) {
        return Ok(false);
    }
    let k_row = data.ineq.row(k).to_vec();
    let l_row = data.ineq.row(l).to_vec();
    let Some(pos) = seq::last_non_zero(&k_row[1..]).map(|i| 1 + i) else {
        return Ok(false);
    };
    let bounds = [k_row.as_slice(), l_row.as_slice()];
    let mut modified = check_for_residues_in_divs(data, bounds, pos, sum, tick)?;
    let start = div_offset(data);
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(i);
        if i == k
            || i == l
            || row[pos].is_zero()
            || seq::last_non_zero(&row[start..])
                .is_some_and(|div| is_div_constraint(data, row, div))
        {
            continue;
        }
        let Some(base) = bounds.iter().find(|base| base[pos] == row[pos]) else {
            continue;
        };
        let Some(gcd) = is_residue(base, row, sum) else {
            continue;
        };
        if has_nested_unit_div(data, base, row, &gcd)
            || residue_exceeded(&row[0], &base[0], &gcd, sum)
        {
            continue;
        }
        seq::sub(data.ineq.row_mut(i), base);
        scale_down_inequality(data, i, &gcd);
        modified = true;
    }
    Ok(modified)
}

fn better_div_constraint(data: &BasicRelationData, div: usize, ineq: &[Int]) -> bool {
    let pos = div_offset(data) + div;
    let row = data.div.row(div);
    row[0].is_zero()
        || (!seq::any_non_zero(&ineq[pos + 1..])
            && seq::last_non_zero(&ineq[..pos]) < seq::last_non_zero(&row[1..]))
}

fn ok_to_set_div_from_bound(data: &BasicRelationData, div: usize, ineq: &[Int]) -> bool {
    let start = div_offset(data);
    (0..data.div.rows()).all(|i| {
        if i == div {
            return true;
        }
        let row = data.div.row(i);
        if row[0].is_zero() {
            ineq[start + i].is_zero()
        } else {
            row[1 + start + div].is_zero()
        }
    })
}

fn set_div_from_lower_bound_if_better(
    data: &mut BasicRelationData,
    div: usize,
    ineq: &[Int],
) -> bool {
    if !better_div_constraint(data, div, ineq) || !ok_to_set_div_from_bound(data, div, ineq) {
        return false;
    }
    let pos = div_offset(data) + div;
    let row = data.div.row_mut(div);
    row[0] = ineq[pos].clone();
    row[1..].clone_from_slice(ineq);
    seq::neg(&mut row[1..]);
    row[1] += &ineq[pos];
    row[1] -= &Int::one();
    row[1 + pos] = Int::zero();
    true
}

fn set_residue_div(
    data: &mut BasicRelationData,
    lower: usize,
    sum: &Int,
    div: usize,
    i: usize,
    j: usize,
) -> bool {
    let pos = div_offset(data) + div;
    let row = data.ineq.row(lower);
    let base = data.ineq.row(i);
    let Some(gcd) = is_residue(base, row, sum) else {
        return false;
    };
    let remainder = floor_remainder(&(&row[0] - &base[0]), &gcd);
    if &(&remainder + &base[0]) + &data.ineq.row(j)[0] >= row[pos] {
        return false;
    }
    let mut row = row.to_vec();
    seq::sub(&mut row, base);
    row[0] = row[0].div_floor(&gcd);
    seq::scale_down(&mut row[1..], &gcd);
    let offset = &row[pos] - &Int::one();
    row[0] += &offset;
    set_div_from_lower_bound_if_better(data, div, &row)
}

fn check_for_residue_div(
    data: &mut BasicRelationData,
    opposite: &[Option<usize>],
    lower: usize,
    sum: &Int,
    div: usize,
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    let mut modified = false;
    let pos = div_offset(data) + div;
    for (i, j) in opposite.iter().copied().enumerate() {
        tick()?;
        let Some(j) = j else { continue };
        if i == lower
            || j == lower
            || j < i
            || !data.ineq.row(i)[pos].is_zero()
            || &data.ineq.row(i)[0] + &data.ineq.row(j)[0] >= data.ineq.row(lower)[pos]
        {
            continue;
        }
        modified |= set_residue_div(data, lower, sum, div, i, j);
        modified |= set_residue_div(data, lower, sum, div, j, i);
    }
    Ok(modified)
}

fn check_for_div_constraints(
    data: &mut BasicRelationData,
    opposite: &[Option<usize>],
    k: usize,
    l: usize,
    sum: &Int,
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    let start = div_offset(data);
    for div in 0..data.div.rows() {
        tick()?;
        let pos = start + div;
        let coefficient = &data.ineq.row(k)[pos];
        if coefficient.is_zero() {
            continue;
        }
        let lower = if *coefficient > 0 { k } else { l };
        if sum >= &data.ineq.row(lower)[pos] {
            continue;
        }
        let mut modified = check_for_residue_div(data, opposite, lower, sum, div, tick)?;
        let ineq = data.ineq.row(lower).to_vec();
        modified |= set_div_from_lower_bound_if_better(data, div, &ineq);
        if modified {
            return Ok(true);
        }
    }
    Ok(false)
}

fn exploit_opposite_constraints(
    data: &mut BasicRelationData,
    opposite: &[Option<usize>],
    progress: &mut Option<&mut bool>,
    detect_divs: bool,
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    for (k, l) in opposite
        .iter()
        .copied()
        .enumerate()
        .take(data.ineq.rows().saturating_sub(1))
    {
        tick()?;
        let Some(l) = l.filter(|&l| l >= k) else {
            continue;
        };
        let sum = &data.ineq.row(k)[0] + &data.ineq.row(l)[0];
        match sum.cmp(&Int::zero()) {
            Ordering::Greater => {
                let residue = check_for_residues(data, k, l, &sum, tick)?;
                if detect_divs && check_for_div_constraints(data, opposite, k, l, &sum, tick)? {
                    mark_progress(progress);
                }
                if !residue {
                    continue;
                }
                mark_progress(progress);
            }
            Ordering::Equal => {
                mark_progress(progress);
                drop_inequality(data, l);
                data.inequality_to_equality(k);
            }
            Ordering::Less => set_to_empty(data),
        }
        break;
    }
    Ok(())
}

pub(crate) fn remove_duplicate_constraints(
    data: &mut BasicRelationData,
    mut progress: Option<&mut bool>,
    detect_divs: bool,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    use std::collections::HashMap;
    if data.ineq.rows() <= 1 {
        return Ok(());
    }
    let mut index = HashMap::with_capacity(data.ineq.rows());
    let mut k = 0;
    while k < data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(k);
        let entry = index.entry(row[1..].to_vec());
        match entry {
            std::collections::hash_map::Entry::Occupied(entry) => {
                let l = *entry.get();
                if row[0] < data.ineq.row(l)[0] {
                    data.ineq.swap_rows(k, l);
                }
                drop_inequality(data, k);
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(k);
                k += 1;
            }
        }
    }
    let mut opposite = vec![None; data.ineq.rows()];
    for k in 0..data.ineq.rows() {
        tick()?;
        if opposite[k].is_some() {
            continue;
        }
        let mut negated = data.ineq.row(k)[1..].to_vec();
        seq::neg(&mut negated);
        if let Some(&l) = index.get(&negated).filter(|&&l| l != k) {
            opposite[k] = Some(l);
            opposite[l] = Some(k);
        }
    }
    exploit_opposite_constraints(data, &opposite, &mut progress, detect_divs, &mut tick)
}

pub(crate) fn detect_inequality_pairs(
    data: &mut BasicRelationData,
    mut progress: Option<&mut bool>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    loop {
        let mut duplicate = false;
        remove_duplicate_constraints(data, Some(&mut duplicate), false, &mut tick)?;
        if !duplicate {
            return Ok(());
        }
        mark_progress(&mut progress);
    }
}

fn eliminate_div(
    data: &mut BasicRelationData,
    eq: &[Int],
    div: usize,
    skip: Option<usize>,
    equivalent: bool,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    eliminate_var_using_equality(
        data,
        div_offset(data) + div,
        &EqualityPivot {
            row: eq,
            index: skip,
            keep_divs: true,
            equivalent,
        },
        &mut None,
        tick,
    )?;
    drop_div(data, div);
    Ok(())
}

pub(crate) fn eliminate_divs_eq(
    data: &mut BasicRelationData,
    mut progress: Option<&mut bool>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    loop {
        order_divs(data, &mut tick)?;
        let start = div_offset(data);
        let mut modified = false;
        for div in (0..data.div.rows()).rev() {
            tick()?;
            let pos = start + div;
            let Some(i) = (0..data.eq.rows()).find(|&i| {
                let row = data.eq.row(i);
                if row[pos].cmp_abs(&Int::one()) != Ordering::Equal {
                    return false;
                }
                let last = seq::last_non_zero(&row[start..]).expect("pivot uses a div");
                last <= div
                    || (0..=last).all(|i| {
                        let row = data.div.row(i);
                        row[0].is_zero() || row[1 + pos].is_zero()
                    })
            }) else {
                continue;
            };
            let eq = data.eq.row(i).to_vec();
            eliminate_div(data, &eq, div, Some(i), true, &mut tick)?;
            drop_equality(data, i);
            modified = true;
            mark_progress(&mut progress);
        }
        if !modified {
            return Ok(());
        }
    }
}

pub(crate) fn remove_duplicate_divs(
    data: &mut BasicRelationData,
    mut progress: Option<&mut bool>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    order_divs(data, &mut tick)?;
    let start = div_offset(data);
    let mut index = std::collections::HashMap::new();
    let mut elim_for = vec![None; data.div.rows()];
    for i in (0..data.div.rows()).rev() {
        tick()?;
        let row = data.div.row(i);
        if row[0].is_zero() {
            continue;
        }
        if let Some(later) = index.insert(row.to_vec(), i) {
            elim_for[later] = Some(i);
            mark_progress(&mut progress);
        }
    }
    for (div, earlier) in elim_for.into_iter().enumerate().rev() {
        tick()?;
        if let Some(earlier) = earlier {
            let mut eq = vec![Int::zero(); data.eq.columns()];
            eq[start + earlier] = -Int::one();
            eq[start + div] = Int::one();
            eliminate_div(data, &eq, div, None, false, &mut tick)?;
        }
    }
    Ok(())
}

pub(crate) fn eliminate_integral_divs(
    data: &mut BasicRelationData,
    mut progress: Option<&mut bool>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let mut div = 0;
    while div < data.div.rows() {
        tick()?;
        if data.div.row(div)[0] != 1 {
            div += 1;
            continue;
        }
        let mut eq = data.div.row(div)[1..].to_vec();
        eq[div_offset(data) + div] = -Int::one();
        eliminate_div(data, &eq, div, None, false, &mut tick)?;
        mark_progress(&mut progress);
    }
    Ok(())
}

fn eliminate_selected_unit_divs(
    data: &mut BasicRelationData,
    pure: bool,
    mut progress: Option<&mut bool>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let start = div_offset(data);
    for div in 0..data.div.rows() {
        tick()?;
        let definition = data.div.row(div);
        if definition[0].is_zero() || definition[0] == 1 {
            continue;
        }
        let pos = start + div;
        if pure
            && (0..data.ineq.rows()).any(|i| {
                let row = data.ineq.row(i);
                row[pos].cmp_abs(&Int::one()) == Ordering::Greater
                    && !is_div_constraint(data, row, div)
            })
        {
            continue;
        }
        let definition = definition.to_vec();
        for i in 0..data.ineq.rows() {
            tick()?;
            let row = data.ineq.row_mut(i);
            if row[pos].cmp_abs(&Int::one()) != Ordering::Equal {
                continue;
            }
            let sign = if row[pos] < 0 { -1 } else { 1 };
            row[pos] = Int::zero();
            seq::combine(row, &definition[0], &definition[1..], &Int::from(sign));
            if sign < 0 {
                row[0] += &definition[0];
                row[0] -= &Int::one();
            }
            add_div_constraint(data, div, sign);
            mark_progress(&mut progress);
        }
    }
    Ok(())
}

pub(crate) fn eliminate_unit_divs(
    data: &mut BasicRelationData,
    progress: Option<&mut bool>,
    tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    eliminate_selected_unit_divs(data, false, progress, tick)
}

pub(crate) fn eliminate_pure_unit_divs(
    data: &mut BasicRelationData,
    tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    eliminate_selected_unit_divs(data, true, None, tick)
}

pub(crate) fn reduce_coefficients(
    data: &mut BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    tick()?;
    if data.flags.get().contains(F::REDUCED_COEFFICIENTS)
        || data.flags.get().contains(F::RATIONAL)
        || !(0..data.eq.rows()).any(|i| {
            let mut terms = data.eq.row(i)[1..]
                .iter()
                .filter(|coefficient| !coefficient.is_zero());
            terms
                .by_ref()
                .take(2)
                .any(|c| c.cmp_abs(&Int::one()) != Ordering::Equal)
                || terms.next().is_some()
        })
    {
        return Ok(());
    }
    let eq = matrix_from_rows(&data.eq, 0..data.eq.rows(), data.eq.columns());
    let (t, t2) = super::equalities::variable_compression(&eq, true, &mut tick)?;
    if t.columns() == 0 {
        set_to_empty(data);
        return Ok(());
    }
    let t2 = t2.expect("requested inverse");
    data.clear_flags(F::FINAL);
    if reduce_inequalities(data, &t, &t2, &mut tick)? {
        data.clear_flags(F::NO_REDUNDANT);
        let mut progress = false;
        detect_inequality_pairs(data, Some(&mut progress), &mut tick)?;
        if progress {
            gauss(data, &mut tick)?;
            if !plain_is_empty(data) {
                reduce_inequalities(data, &t, &t2, &mut tick)?;
            }
            eliminate_divs_eq(data, Some(&mut progress), &mut tick)?;
        }
    }
    Ok(())
}

fn reduce_inequalities(
    data: &mut BasicRelationData,
    t: &RawMat,
    t2: &RawMat,
    tick: &mut impl FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    let mut tightened = false;
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row_mut(i);
        let mut v = RawMat::from_packed(1, row.len(), row.to_vec()).product(t, &mut *tick)?;
        let values = v.row_mut(0);
        let gcd = seq::gcd(&values[1..]);
        if !gcd.is_zero() && gcd != 1 {
            tightened |= !values[0].is_divisible_by(&gcd);
            values[0] = values[0].div_floor(&gcd);
            seq::scale_down(&mut values[1..], &gcd);
        }
        row.clone_from_slice(v.product(t2, &mut *tick)?.row(0));
    }
    data.set_flags(F::REDUCED_COEFFICIENTS);
    Ok(tightened)
}

pub(crate) fn matrix_from_rows(rows: &DenseRows, range: Range<usize>, width: usize) -> RawMat {
    RawMat::from_packed(
        range.len(),
        width,
        range
            .flat_map(|i| rows.row(i)[..width].iter().cloned())
            .collect(),
    )
}

pub(crate) fn normalize_divs(
    data: &mut BasicRelationData,
    mut progress: Option<&mut bool>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    if data.div.rows() == 0 || data.eq.rows() == 0 || data.flags.get().contains(F::NORMALIZED_DIVS)
    {
        return Ok(());
    }
    let start = div_offset(data);
    let mut d = Vec::new();
    let mut end = data.eq.columns();
    for i in 0..data.eq.rows() {
        tick()?;
        let row = data.eq.row(i);
        let Some(last) = seq::last_non_zero(&row[start..end]) else {
            break;
        };
        if seq::any_non_zero(&row[start..start + last]) {
            return Ok(());
        }
        end = start + last + 1;
        d.push(row[end - 1].clone());
    }
    if d.is_empty() {
        return Ok(());
    }
    let div_eq = d.len();
    let mut b = matrix_from_rows(&data.eq, 0..div_eq, start);
    let mut inverse = None;
    if div_eq < data.eq.rows() {
        let eq = matrix_from_rows(&data.eq, div_eq..data.eq.rows(), start);
        let (c, c2) = super::equalities::variable_compression(&eq, true, &mut tick)?;
        if c.columns() == 0 {
            set_to_empty(data);
            return Ok(());
        }
        b = b.product(&c, &mut tick)?;
        inverse = c2;
    }
    let mut t = super::equalities::parameter_compression(&b, d, &mut tick)?;
    if t.columns() == 0 {
        set_to_empty(data);
        return Ok(());
    }
    for i in 1..t.rows() {
        tick()?;
        let shift = t.row(i)[0].div_floor(&t.row(i)[i]);
        if !shift.is_zero() {
            t.column_submul(0, 0, i, &shift);
        }
    }
    for j in (0..data.div.rows()).rev() {
        tick()?;
        if let Some(i) = (0..data.eq.rows()).find(|&i| !data.eq.row(i)[start + j].is_zero()) {
            drop_div(data, j);
            drop_equality(data, i);
        }
    }
    let mut positions: Vec<_> = (0..t.rows()).collect();
    for i in 1..t.rows() {
        tick()?;
        let denominator = &t.row(i)[i];
        if denominator == &Int::one() {
            continue;
        }
        let div = data.alloc_div();
        let pos = start + div;
        positions[i] = pos;
        let definition = data.div.row_mut(div);
        definition[0] = denominator.clone();
        if let Some(inverse) = &inverse {
            definition[1..=start].clone_from_slice(inverse.row(i));
        } else {
            definition[1 + i] = Int::one();
        }
        for (j, &pos) in positions[..i].iter().enumerate() {
            let coefficient = &t.row(i)[j];
            if coefficient.is_zero() {
                continue;
            }
            if let Some(inverse) = inverse.as_ref().filter(|_| pos < t.rows()) {
                seq::submul(&mut definition[1..=start], coefficient, inverse.row(pos));
            } else {
                definition[1 + pos] = -coefficient;
            }
        }
        let mut eq = definition[1..].to_vec();
        seq::neg(&mut eq);
        eq[pos] = denominator.clone();
        data.eq.push(eq);
        data.clear_flags(F::NO_IMPLICIT | F::NO_REDUNDANT | F::ALL_EQUALITIES);
    }
    mark_progress(&mut progress);
    data.set_flags(F::NORMALIZED_DIVS);
    Ok(())
}

pub(crate) fn add_known_div_constraints(
    data: &mut BasicRelationData,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    if data.div.rows() == 0 {
        return Ok(());
    }
    for i in 0..data.div.rows() {
        tick()?;
        if !data.div.row(i)[0].is_zero() {
            add_div_constraints(data, i);
        }
    }
    remove_duplicate_constraints(data, None, false, &mut tick)?;
    finalize(data, tick)
}

pub(crate) fn drop_constraints_not_involving_dims(
    data: &mut BasicRelationData,
    range: Range<usize>,
    tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    drop_constraints_by(data, |row| !seq::any_non_zero(&row[range.clone()]));
    add_known_div_constraints(data, tick)
}

#[allow(dead_code)] // Used by gist with tableau-based implication tests.
pub(crate) fn drop_unrelated_constraints(
    data: &mut BasicRelationData,
    mut relevant: Vec<bool>,
    mut tick: impl FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    assert_eq!(relevant.len() + 1, data.eq.columns());
    if relevant.iter().all(|&value| value) {
        return Ok(());
    }
    let root = |parents: &mut [usize], mut i| {
        while parents[i] != i {
            parents[i] = parents[parents[i]];
            i = parents[i];
        }
        i
    };
    let mut parents: Vec<_> = (0..relevant.len()).collect();
    for rows in [&data.eq, &data.ineq] {
        for i in 0..rows.rows() {
            tick()?;
            let mut variables = rows.row(i)[1..]
                .iter()
                .enumerate()
                .filter(|(_, value)| !value.is_zero());
            if let Some((first, _)) = variables.next() {
                for (j, _) in variables {
                    let leader = root(&mut parents, first);
                    let other = root(&mut parents, j);
                    parents[other] = leader;
                }
            }
        }
    }
    let mut connected = vec![false; relevant.len()];
    for (i, &needed) in relevant.iter().enumerate() {
        connected[root(&mut parents, i)] |= needed;
    }
    for (i, needed) in relevant.iter_mut().enumerate() {
        *needed = connected[root(&mut parents, i)];
    }
    if relevant.iter().all(|&value| value) {
        return Ok(());
    }
    drop_constraints_by(data, |row| {
        !row[1..]
            .iter()
            .zip(&relevant)
            .any(|(value, &needed)| needed && !value.is_zero())
    });
    Ok(())
}

pub(crate) fn plain_is_non_empty(data: &BasicRelationData) -> bool {
    data.sample.borrow().as_ref().is_some_and(|sample| {
        sample.len() == data.eq.columns()
            && (0..data.eq.rows()).all(|i| seq::inner_product(sample, data.eq.row(i)).is_zero())
            && (0..data.ineq.rows()).all(|i| seq::inner_product(sample, data.ineq.row(i)) >= 0)
    })
}

pub(crate) fn plain_is_singleton(data: &BasicRelationData) -> bool {
    data.div.rows() == 0 && data.ineq.rows() == 0 && data.eq.rows() + 1 == data.eq.columns()
}

pub(crate) fn plain_is_disjoint(a: &BasicRelationData, b: &BasicRelationData) -> bool {
    if a.div.rows() != 0 || b.div.rows() != 0 || a.eq.columns() <= 1 {
        return false;
    }
    let inconsistent = |eq: &DenseRows, rows: &DenseRows, equality: bool| {
        if eq.rows() == 0 {
            return false;
        }
        let mut index = vec![None; eq.columns()];
        for i in 0..eq.rows() {
            if let Some(pos) = seq::last_non_zero(&eq.row(i)[1..]) {
                index[pos + 1] = Some(i);
            }
        }
        (0..rows.rows()).any(|i| {
            let row = rows.row(i);
            let mut reduced = None;
            for pos in (1..row.len()).rev() {
                if let Some(j) = index[pos].filter(|_| !row[pos].is_zero()) {
                    seq::elim(
                        reduced.get_or_insert_with(|| row.to_vec()),
                        eq.row(j),
                        pos,
                        None,
                    );
                }
            }
            reduced.is_some_and(|row| {
                !seq::any_non_zero(&row[1..])
                    && if equality {
                        !row[0].is_zero()
                    } else {
                        row[0] < 0
                    }
            })
        })
    };
    inconsistent(&a.eq, &b.eq, true)
        || inconsistent(&a.eq, &b.ineq, false)
        || inconsistent(&b.eq, &a.ineq, false)
}

fn div_may_involve_output(
    div: &DenseRows,
    output_start: usize,
    local_start: usize,
    i: usize,
    cache: &mut [Option<bool>],
    tick: &mut Tick<'_>,
) -> LimitResult<bool> {
    tick()?;
    if let Some(known) = cache[i] {
        return Ok(known);
    }
    // A back edge is conservatively output-dependent.
    cache[i] = Some(true);
    let row = div.row(i);
    if row[0].is_zero() || seq::any_non_zero(&row[output_start..local_start]) {
        return Ok(true);
    }
    for (j, value) in row[local_start..].iter().enumerate() {
        if !value.is_zero()
            && div_may_involve_output(div, output_start, local_start, j, cache, tick)?
        {
            return Ok(true);
        }
    }
    cache[i] = Some(false);
    Ok(false)
}

fn find_modulo_constraint_pair(
    data: &BasicRelationData,
    pos: usize,
    m: &Int,
    depends: &[bool],
    tick: &mut Tick<'_>,
) -> LimitResult<Option<usize>> {
    let start = div_offset(data);
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(i);
        if row[pos].abs() != 1
            || seq::any_non_zero(&row[pos + 1..start])
            || row[start..]
                .iter()
                .zip(depends)
                .any(|(v, &dep)| dep && !v.is_zero())
        {
            continue;
        }
        for j in i + 1..data.ineq.rows() {
            tick()?;
            let other = data.ineq.row(j);
            if seq::is_neg(&row[1..], &other[1..]) {
                if (&row[0] + &other[0]).cmp_abs(m) == Ordering::Less {
                    return Ok(Some(if row[pos] == 1 { i } else { j }));
                }
                break;
            }
        }
    }
    Ok(None)
}

pub(crate) fn output_div_dependencies(
    data: &BasicRelationData,
    tick: &mut Tick<'_>,
) -> LimitResult<Vec<bool>> {
    let start = div_offset(data);
    let output = start - data.layout().outputs;
    let mut cache = vec![None; data.div.rows()];
    (0..data.div.rows())
        .map(|i| div_may_involve_output(&data.div, 1 + output, 1 + start, i, &mut cache, tick))
        .collect()
}

type DefiningEquality = (usize, Option<(usize, usize)>);

pub(crate) fn output_defining_equality(
    data: &BasicRelationData,
    pos: usize,
    depends: &[bool],
    tick: &mut Tick<'_>,
) -> LimitResult<Option<DefiningEquality>> {
    let start = div_offset(data);
    let col = start - data.layout().outputs + pos;
    for i in 0..data.eq.rows() {
        tick()?;
        let row = data.eq.row(i);
        if row[col].is_zero() || seq::any_non_zero(&row[col + 1..start]) {
            continue;
        }
        let mut dependent = row[start..]
            .iter()
            .enumerate()
            .zip(depends)
            .filter_map(|((k, value), &dep)| (dep && !value.is_zero()).then_some((k, value)));
        let Some((div, m)) = dependent.next() else {
            return Ok(Some((i, None)));
        };
        if row[col].abs() == 1
            && dependent.next().is_none()
            && let Some(lower) = find_modulo_constraint_pair(data, col, m, depends, tick)?
        {
            return Ok(Some((i, Some((div, lower)))));
        }
    }
    Ok(None)
}

pub(crate) fn try_plain_is_single_valued(
    data: &BasicRelationData,
    tick: &mut Tick<'_>,
) -> LimitResult<bool> {
    let depends = output_div_dependencies(data, tick)?;
    for pos in 0..data.layout().outputs {
        if output_defining_equality(data, pos, &depends, tick)?.is_none() {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn plain_is_single_valued(data: &BasicRelationData) -> bool {
    try_plain_is_single_valued(data, &mut || Ok(())).expect("infallible equality search")
}

fn remove_dependent_vars(data: &mut BasicRelationData, pos: usize) {
    for i in 0..data.div.rows() {
        let row = data.div.row_mut(i);
        if !row[1 + pos].is_zero() {
            row[0] = Int::zero();
        }
    }
}

/// Eliminate columns by substitution or Fourier–Motzkin, retaining their slots.
pub(crate) fn eliminate_vars(
    data: &mut BasicRelationData,
    pos: usize,
    count: usize,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    if count == 0 || plain_is_empty(data) {
        return Ok(());
    }
    let end = pos
        .checked_add(count)
        .filter(|&end| end < data.eq.columns())
        .expect("variable elimination range out of bounds");
    let start = div_offset(data);
    for col in (pos + 1..=end).rev() {
        tick()?;
        remove_dependent_vars(data, col);
    }
    for col in start.max(pos + 1)..=end {
        seq::clr(data.div.row_mut(col - start));
    }

    let mut need_gauss = false;
    for col in (pos + 1..=end).rev() {
        tick()?;
        if let Some(i) = (0..data.eq.rows()).find(|&i| !data.eq.row(i)[col].is_zero()) {
            let row = data.eq.row(i).to_vec();
            eliminate_var_using_equality(
                data,
                col,
                &EqualityPivot {
                    row: &row,
                    index: Some(i),
                    keep_divs: false,
                    equivalent: true,
                },
                &mut None,
                tick,
            )?;
            drop_equality(data, i);
            need_gauss = true;
            continue;
        }
        let positive = (0..data.ineq.rows()).any(|i| data.ineq.row(i)[col] > 0);
        let negative = (0..data.ineq.rows()).any(|i| data.ineq.row(i)[col] < 0);
        let mut next = data.ineq.rows().checked_sub(1);
        while let Some(i) = next {
            tick()?;
            next = i.checked_sub(1);
            let row = data.ineq.row(i);
            if row[col].is_zero() {
                continue;
            }
            let row = row.to_vec();
            next = None;
            for j in 0..i {
                let other = data.ineq.row(j);
                if other[col].is_zero() {
                    continue;
                }
                next = Some(j);
                if (row[col] > 0) == (other[col] > 0) {
                    continue;
                }
                tick()?;
                let mut combined = row.clone();
                seq::elim(&mut combined, other, col, None);
                data.ineq.push(combined);
            }
            drop_inequality(data, i);
        }
        if positive && negative {
            data.clear_flags(
                F::NO_IMPLICIT | F::NO_REDUNDANT | F::SORTED | F::REDUCED_COEFFICIENTS,
            );
            normalize_constraints(data, &mut *tick)?;
            remove_duplicate_constraints(data, None, false, &mut *tick)?;
            gauss(data, &mut *tick)?;
            tab::remove_redundancies(data, tick)?;
            need_gauss = false;
            if plain_is_empty(data) {
                break;
            }
        }
    }
    *data.sample.get_mut() = None;
    if need_gauss {
        gauss(data, tick)?;
    }
    Ok(())
}

pub(crate) fn remove_divs(data: &mut BasicRelationData, tick: &mut Tick<'_>) -> LimitResult<()> {
    let count = data.div.rows();
    let visible = data.layout().variable_width() - count;
    eliminate_vars(data, visible, count, tick)?;
    for index in (0..data.div.rows()).rev() {
        tick()?;
        drop_div(data, index);
    }
    finalize(data, tick)
}

pub(crate) fn eliminate_divs_ineq(
    data: &mut BasicRelationData,
    mut progress: Option<&mut bool>,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let start = div_offset(data);
    let one = Int::one();
    for i in (0..data.div.rows()).rev() {
        tick()?;
        let col = start + i;
        if (0..data.eq.rows()).any(|j| !data.eq.row(j)[col].is_zero())
            || (0..data.ineq.rows()).any(|j| data.ineq.row(j)[col].cmp_abs(&one).is_gt())
        {
            continue;
        }
        mark_progress(&mut progress);
        eliminate_vars(data, col - 1, 1, tick)?;
        if plain_is_empty(data) {
            break;
        }
        drop_div(data, i);
    }
    Ok(())
}

pub(crate) fn simplify(
    data: &mut BasicRelationData,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let mut progress = true;
    while progress && !plain_is_empty(data) {
        progress = false;
        normalize_constraints(data, &mut *tick)?;
        reduce_div_coefficients(data, &mut *tick)?;
        normalize_div_expressions(data, &mut *tick)?;
        remove_duplicate_divs(data, Some(&mut progress), &mut *tick)?;
        eliminate_unit_divs(data, Some(&mut progress), &mut *tick)?;
        eliminate_divs_eq(data, Some(&mut progress), &mut *tick)?;
        eliminate_divs_ineq(data, Some(&mut progress), tick)?;
        eliminate_integral_divs(data, Some(&mut progress), &mut *tick)?;
        gauss5(data, Some(&mut progress), None, None, &mut *tick)?;
        normalize_divs(data, Some(&mut progress), &mut *tick)?;
        remove_duplicate_constraints(data, Some(&mut progress), true, &mut *tick)?;
    }
    Ok(())
}

pub(crate) fn remove_local(
    data: &mut BasicRelationData,
    pos: usize,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    eliminate_vars(data, div_offset(data) + pos - 1, 1, tick)?;
    if pos < data.div.rows() {
        drop_div(data, pos);
    }
    simplify(data, tick)?;
    finalize(data, tick)
}

pub(crate) fn remove_unknown_divs(
    data: &mut BasicRelationData,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    while let Some(i) = (0..data.div.rows()).rev().find(|&i| !div_is_known(data, i)) {
        tick()?;
        remove_local(data, i, tick)?;
    }
    Ok(())
}

fn any_div_involves(data: &BasicRelationData, first_div: usize, col: usize) -> bool {
    (first_div..data.div.rows()).any(|i| {
        let row = data.div.row(i);
        !row[0].is_zero() && !row[1 + col].is_zero()
    })
}

fn divs_depending_on(data: &BasicRelationData, range: &Range<usize>) -> Vec<bool> {
    let start = 1 + div_offset(data);
    let mut depends = vec![false; data.div.rows()];
    loop {
        let mut changed = false;
        for i in 0..data.div.rows() {
            let row = data.div.row(i);
            if depends[i] || row[0].is_zero() {
                continue;
            }
            if seq::any_non_zero(&row[1 + range.start..=range.end])
                || row[start..]
                    .iter()
                    .zip(&depends)
                    .any(|(c, &depends)| depends && !c.is_zero())
            {
                depends[i] = true;
                changed = true;
            }
        }
        if !changed {
            return depends;
        }
    }
}

fn insert_bounds_on_div(
    data: &mut BasicRelationData,
    div: usize,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let definition = data.div.row(div).to_vec();
    let (denom, expression) = definition.split_first().expect("division denominator");
    if denom.is_zero() {
        return Ok(());
    }
    let col = div_offset(data) + div;
    let lower = (0..data.ineq.rows()).any(|i| data.ineq.row(i)[col] < 0);
    let upper = (0..data.ineq.rows()).any(|i| data.ineq.row(i)[col] > 0);
    if !lower && !upper {
        return Ok(());
    }
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(i);
        if !row[col].is_zero() {
            continue;
        }
        let mut bounds = Vec::new();
        if lower
            && row[1..]
                .iter()
                .zip(&expression[1..])
                .all(|(a, b)| (a - b).is_divisible_by(denom))
        {
            let mut bound: Vec<_> = row
                .iter()
                .zip(expression)
                .map(|(a, b)| (a - b).div_ceil(denom))
                .collect();
            bound[col] = Int::one();
            bounds.push(bound);
        }
        if upper
            && row[1..]
                .iter()
                .zip(&expression[1..])
                .all(|(a, b)| (a + b).is_divisible_by(denom))
        {
            let mut bound: Vec<_> = row
                .iter()
                .zip(expression)
                .map(|(a, b)| (a + b).div_floor(denom))
                .collect();
            bound[col] = Int::from(-1);
            bounds.push(bound);
        }
        for bound in bounds {
            data.ineq.push(bound);
            modify_inequality(data, false);
        }
    }
    Ok(())
}

pub(crate) fn remove_divs_involving_vars(
    data: &mut BasicRelationData,
    range: Range<usize>,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    while let Some(i) = divs_depending_on(data, &range)
        .iter()
        .rposition(|&involves| involves)
    {
        tick()?;
        insert_bounds_on_div(data, i, tick)?;
        remove_local(data, i, tick)?;
    }
    Ok(())
}

pub(crate) fn drop_shifted_inequalities(
    data: &mut BasicRelationData,
    context: &BasicRelationData,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    let mut index = std::collections::HashMap::new();
    for i in 0..context.ineq.rows() {
        tick()?;
        let row = context.ineq.row(i);
        index.insert(&row[1..], &row[0]);
    }
    let mut i = 0;
    while i < data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(i);
        if index
            .get(&row[1..])
            .is_some_and(|&constant| &row[0] >= constant)
        {
            drop_inequality(data, i);
        } else {
            i += 1;
        }
    }
    Ok(())
}

pub(crate) fn drop_constraints_involving_unknown_divs(
    data: &mut BasicRelationData,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    while let Some(i) = (0..data.div.rows()).find(|&i| !div_is_known(data, i)) {
        tick()?;
        let col = div_offset(data) + i;
        remove_dependent_vars(data, col);
        drop_constraints_involving(data, col..col + 1);
        add_known_div_constraints(data, &mut *tick)?;
        // With no local uses left the division is immediately redundant.
        finalize(data, &mut *tick)?;
    }
    Ok(())
}

fn reduce_unknown_div_equality(
    data: &mut BasicRelationData,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    if data.eq.rows() == 0 || (0..data.div.rows()).all(|i| div_is_known(data, i)) {
        return Ok(false);
    }
    sort_divs(data, &mut *tick)?;
    let first = (0..data.div.rows())
        .find(|&i| !div_is_known(data, i))
        .expect("unknown division remains after sorting");
    let start = div_offset(data) + first;
    for i in 0..data.eq.rows() {
        tick()?;
        let row = data.eq.row(i);
        let Some(j) = seq::first_non_zero(&row[start..]) else {
            continue;
        };
        let first = start + j;
        if !seq::any_non_zero(&row[first + 1..]) {
            continue;
        }
        let n = row.len() - first;
        let mut transform = RawMat::zero(n, n);
        transform.row_mut(0).clone_from_slice(&row[first..]);
        seq::normalize(transform.row_mut(0));
        let transform = transform
            .try_unimodular_complete(1, || tick().map_err(crate::MatrixError::from))
            .map_err(crate::MatrixError::full_rank)?
            .hermite_right_inverse(|| tick().map_err(crate::MatrixError::from))
            .map_err(crate::MatrixError::full_rank)?;
        let div_start = div_offset(data);
        for d in first - div_start..data.div.rows() {
            data.div.row_mut(d)[0] = Int::zero();
        }
        let mut scratch = vec![Int::zero(); n];
        for (rows, offset) in [(&mut data.eq, 0), (&mut data.ineq, 0), (&mut data.div, 1)] {
            for k in 0..rows.rows() {
                let row = rows.row_mut(k);
                if offset == 1 && row[0].is_zero() {
                    continue;
                }
                let coefficients = &mut row[first + offset..];
                if !seq::any_non_zero(coefficients) {
                    continue;
                }
                tick()?;
                seq::clr(&mut scratch);
                for (j, factor) in coefficients.iter().enumerate() {
                    seq::addmul(&mut scratch, factor, transform.row(j));
                }
                coefficients.swap_with_slice(&mut scratch);
            }
        }
        data.clear_flags(F::SORTED | F::REDUCED_COEFFICIENTS | F::NORMALIZED_DIVS);
        *data.sample.get_mut() = None;
        simplify(data, tick)?;
        return Ok(true);
    }
    Ok(false)
}

fn fixed_lower_bound(data: &BasicRelationData, lower: usize, col: usize) -> Option<Int> {
    let row = data.ineq.row(lower);
    let mut parallel = None;
    let mut opposite = None;
    for i in 0..data.ineq.rows() {
        let candidate = data.ineq.row(i);
        if !candidate[col].is_zero() {
            continue;
        }
        if parallel.is_none()
            && row[1..col] == candidate[1..col]
            && row[col + 1..] == candidate[col + 1..]
        {
            parallel = Some((&candidate[0] - &row[0]).div_ceil(&row[col]));
        } else if opposite.is_none()
            && seq::is_neg(&row[1..col], &candidate[1..col])
            && seq::is_neg(&row[col + 1..], &candidate[col + 1..])
        {
            opposite = Some((-(&candidate[0] + &row[0])).div_ceil(&row[col]));
        }
        if let (Some(low), Some(high)) = (&parallel, &opposite) {
            return (low == high).then(|| low.clone());
        }
    }
    None
}

fn drop_bounds(data: &mut BasicRelationData, lower: usize, upper: usize) {
    drop_inequality(data, lower.max(upper));
    drop_inequality(data, lower.min(upper));
}

fn redundant_div_bounds(
    data: &mut BasicRelationData,
    pairs: &mut [usize],
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    let start = div_offset(data);
    for (i, pair) in pairs.iter_mut().enumerate() {
        tick()?;
        let col = start + i;
        if any_div_involves(data, i + 1, col)
            || (0..data.eq.rows()).any(|j| !data.eq.row(j)[col].is_zero())
        {
            continue;
        }
        let (mut pos, mut neg, mut lower, mut upper) = (0, 0, 0, 0);
        for j in 0..data.ineq.rows() {
            let coefficient = &data.ineq.row(j)[col];
            if *coefficient > 0 {
                pos += 1;
                lower = j;
            }
            if *coefficient < 0 {
                neg += 1;
                upper = j;
            }
        }
        *pair = pos * neg;
        if *pair == 0 {
            for j in (0..data.ineq.rows()).rev() {
                if !data.ineq.row(j)[col].is_zero() {
                    drop_inequality(data, j);
                }
            }
            drop_div(data, i);
            return Ok(true);
        }
        let row = data.ineq.row(lower);
        let opposite = *pair == 1 && seq::is_neg(&row[1..], &data.ineq.row(upper)[1..]);
        if opposite {
            let span = &(&row[0] + &data.ineq.row(upper)[0]) + &Int::one();
            if span >= row[col] {
                drop_bounds(data, lower, upper);
                drop_div(data, i);
                return Ok(true);
            }
            if data.div.row(i)[0].is_zero() && ok_to_set_div_from_bound(data, i, row) {
                let row = row.to_vec();
                set_div_from_lower_bound_if_better(data, i, &row);
                simplify(data, tick)?;
                return Ok(true);
            }
            *pair = 0;
        } else if pos == 1
            && !div_is_known(data, i)
            && (0..data.div.rows())
                .all(|j| j == i || row[start + j].is_zero() || div_is_known(data, j))
        {
            if row[col] == 1 {
                data.inequality_to_equality(lower);
                simplify(data, tick)?;
                return Ok(true);
            }
            if let Some(value) = fixed_lower_bound(data, lower, col) {
                let mut eq = vec![Int::zero(); data.eq.columns()];
                eq[0] = -value;
                eq[col] = Int::one();
                data.eq.push(eq);
                data.clear_flags(F::NO_IMPLICIT | F::NO_REDUNDANT | F::SORTED | F::NORMALIZED_DIVS);
                *data.sample.get_mut() = None;
                simplify(data, tick)?;
                finalize(data, tick)?;
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn div_find_coalesce(
    data: &BasicRelationData,
    pairs: &[usize],
    div: usize,
    lower: usize,
    upper: usize,
) -> Option<(usize, Int)> {
    let start = div_offset(data);
    let col = start + div;
    let lo = data.ineq.row(lower);
    let hi = data.ineq.row(upper);
    if seq::any_non_zero(&lo[start..col])
        || seq::any_non_zero(&lo[col + 1..])
        || !seq::is_neg(&lo[1..], &hi[1..])
        || any_div_involves(data, 0, col)
    {
        return None;
    }
    let size = &(&lo[0] + &hi[0]) + &Int::one();
    if size <= 0 {
        return None;
    }
    pairs.iter().enumerate().find_map(|(i, &pair)| {
        let other = start + i;
        (i != div
            && pair > 0
            && !any_div_involves(data, 0, other)
            && (0..data.ineq.rows()).all(|j| {
                if j == lower || j == upper {
                    return true;
                }
                let row = data.ineq.row(j);
                if row[col].is_zero() {
                    row[other] >= -1 && row[other] <= 1
                } else {
                    !row[other].is_zero() && &row[col] * &size == row[other]
                }
            }))
        .then(|| (i, size.clone()))
    })
}

fn coalesce_divs(
    data: &mut BasicRelationData,
    div: usize,
    other: usize,
    lower: usize,
    upper: usize,
    size: &Int,
) {
    let start = div_offset(data);
    let (a, b) = (start + div, start + other);
    for i in 0..data.ineq.rows() {
        if i == lower || i == upper || data.ineq.row(i)[b].is_zero() {
            continue;
        }
        if data.ineq.row(i)[a].is_zero() {
            let j = if data.ineq.row(i)[b] > 0 {
                lower
            } else {
                upper
            };
            let (row, bound) = data.ineq.row_pair_mut(i, j);
            seq::combine(row, size, bound, &Int::one());
        }
        let row = data.ineq.row_mut(i);
        row[b] = core::mem::replace(&mut row[a], Int::zero());
    }
    drop_bounds(data, lower, upper);
    data.div.row_mut(other)[0] = Int::zero();
    drop_div(data, div);
}

fn int_between_bounds(
    data: &BasicRelationData,
    tab: &mut Option<Tab>,
    col: usize,
    lower: usize,
    upper: usize,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    let lo = data.ineq.row(lower);
    let hi = data.ineq.row(upper);
    let common = lo[col].gcd(&hi[col]);
    let fl = lo[col].div_exact(&common);
    let fu = -hi[col].div_exact(&common);
    let mut test = hi.to_vec();
    seq::combine(&mut test, &fl, lo, &fu);
    let mut threshold = &(&common * &fl) * &fu;
    threshold -= &fl;
    threshold -= &fu;
    threshold += &Int::one();
    let constant = &test[0] - &threshold;
    let gcd = seq::gcd(&test[1..]);
    if gcd.is_zero() {
        return Ok(constant >= 0);
    }
    if gcd == 1 {
        test[0] = constant;
    } else {
        let constant = constant.div_floor(&gcd);
        if constant == test[0].div_floor(&gcd) {
            return Ok(true);
        }
        test[0] = constant;
        seq::scale_down(&mut test[1..], &gcd);
    }
    if tab.is_none() {
        *tab = Some(Tab::from_basic_map(data, false, tick)?);
    }
    Ok(
        matches!(tab.as_mut().expect("bounds tableau").min(&test, &Int::one(), false, false, tick)?,
        TabLpResult::Optimal { numerator, .. } if numerator >= 0),
    )
}

fn drop_more_redundant_divs(
    data: &mut BasicRelationData,
    mut pairs: Vec<usize>,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<bool> {
    let start = div_offset(data);
    for (div, &pair) in pairs.iter().enumerate() {
        if pair == 0 {
            continue;
        }
        let col = start + div;
        for l in 0..data.ineq.rows() {
            if data.ineq.row(l)[col] != 1 {
                continue;
            }
            for u in 0..data.ineq.rows() {
                tick()?;
                if data.ineq.row(u)[col] != -1 {
                    continue;
                }
                if let Some((other, size)) = div_find_coalesce(data, &pairs, div, l, u) {
                    coalesce_divs(data, div, other, l, u, &size);
                    return Ok(true);
                }
            }
        }
    }
    let mut tab = None;
    while let Some((div, _)) = pairs
        .iter()
        .enumerate()
        .filter(|&(_, &pair)| pair > 0)
        .min_by_key(|&(_, &pair)| pair)
    {
        let col = start + div;
        let mut removable = true;
        'bounds: for l in 0..data.ineq.rows() {
            if data.ineq.row(l)[col] <= 1 {
                continue;
            }
            for u in 0..data.ineq.rows() {
                tick()?;
                if data.ineq.row(u)[col] >= -1 {
                    continue;
                }
                if !int_between_bounds(data, &mut tab, col, l, u, tick)? {
                    removable = false;
                    break 'bounds;
                }
            }
        }
        if tab.as_ref().is_some_and(|tab| tab.empty) {
            set_to_empty(data);
            return Ok(false);
        }
        if removable {
            remove_local(data, div, tick)?;
            return Ok(true);
        }
        pairs[div] = 0;
    }
    Ok(false)
}

pub(crate) fn drop_redundant_divs(
    data: &mut BasicRelationData,
    tick: &mut dyn FnMut() -> LimitResult<()>,
) -> LimitResult<()> {
    while data.div.rows() != 0 {
        tick()?;
        if reduce_unknown_div_equality(data, tick)? {
            continue;
        }
        let mut pairs = vec![0; data.div.rows()];
        if !redundant_div_bounds(data, &mut pairs, tick)?
            && !drop_more_redundant_divs(data, pairs, tick)?
        {
            break;
        }
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Constraint, Context, LocalSpace};

    fn data(ctx: &Context, eq: &[&[i64]], ineq: &[&[i64]]) -> BasicRelationData {
        let local = LocalSpace::from(ctx.set_space(0, 2));
        let constraints = eq
            .iter()
            .map(|row| Constraint::equality(local.clone(), ctx.int_vec(row.to_vec())))
            .chain(
                ineq.iter()
                    .map(|row| Constraint::inequality(local.clone(), ctx.int_vec(row.to_vec()))),
            )
            .collect();
        crate::BasicSet::from_constraints(local, constraints)
            .into_core()
            .data()
            .clone()
    }

    #[test]
    fn gauss_callbacks_report_pivot_swap_and_all_rows_on_contradiction() {
        let ctx = Context::new();
        let mut data = data(&ctx, &[&[1, 0, 0], &[0, 1, 1], &[0, 1, 0]], &[]);
        let mut swaps = Vec::new();
        let mut drops = Vec::new();
        let mut progress = false;
        gauss5(
            &mut data,
            Some(&mut progress),
            Some(&mut |a, b| {
                swaps.push((a, b));
                Ok(())
            }),
            Some(&mut |n| {
                drops.push(n);
                Ok(())
            }),
            || Ok(()),
        )
        .unwrap();
        assert_eq!(swaps, [(1, 0), (2, 1)]);
        assert_eq!(drops, [3]);
        assert!(progress);
        assert_eq!(data.eq.row(0), &[Int::one(), Int::zero(), Int::zero()]);
        assert!(
            data.flags
                .get()
                .contains(F::EMPTY | F::FINAL | F::NORMALIZED_DIVS)
        );
    }

    #[test]
    fn normalize_divs_canonicalizes_the_affine_offset() {
        let ctx = Context::new();
        let local = LocalSpace::from(ctx.set_space(0, 1)).add_unknown();
        let constraints = vec![Constraint::equality(
            local.clone(),
            ctx.int_vec(vec![-5, -1, 2]),
        )];
        let mut data = crate::BasicSet::from_constraints(local, constraints)
            .into_core()
            .data()
            .clone();
        gauss(&mut data, || Ok(())).unwrap();
        normalize_divs(&mut data, None, || Ok(())).unwrap();
        let values = |row: &[Int]| row.iter().map(|v| v.to_i64().unwrap()).collect::<Vec<_>>();
        assert_eq!(values(data.div.row(0)), [2, -1, 1, 0]);
        assert_eq!(values(data.eq.row(0)), [1, -1, 2]);
        assert!(data.flags.get().contains(F::NORMALIZED_DIVS));
    }

    #[test]
    fn dropping_equalities_keeps_order_and_dropping_inequalities_swaps() {
        let ctx = Context::new();
        let rows = [&[1, 1, 0][..], &[2, 0, 1], &[3, 1, 0], &[4, 1, 0]];
        let mut data = data(&ctx, &rows, &rows);
        data.set_flags(F::SORTED);
        drop_constraints_involving(&mut data, 2..3);
        let constants = |rows: &DenseRows| {
            (0..rows.rows())
                .map(|i| rows.row(i)[0].to_i64().unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(constants(&data.eq), [1, 3, 4]);
        assert_eq!(constants(&data.ineq), [1, 4, 3]);
        assert!(!data.flags.get().contains(F::SORTED));
    }

    #[test]
    fn integer_tightening_can_make_fourier_motzkin_elimination_empty() {
        Context::with(|ctx| {
            let mut relation = data(&ctx, &[], &[&[-1, 2, 0], &[1, -2, 0]]);
            eliminate_vars(&mut relation, 0, 1, &mut || ctx.check_tick()).unwrap();
            // Fourier–Motzkin combines the rational bounds. Normalizing
            // integer bounds before the same elimination detects the gap.
            assert!(!plain_is_empty(&relation));
            let mut relation = data(&ctx, &[], &[&[-1, 2, 0], &[1, -2, 0]]);
            simplify(&mut relation, &mut || ctx.check_tick()).unwrap();
            assert!(plain_is_empty(&relation));
        });
    }
}
