// Copyright 2008-2009 Katholieke Universiteit Leuven
// MIT-licensed algorithm from isl_ilp.c.

use super::{
    Tick, equalities,
    lp::{self, RawLpResult, SolveOptions},
    sample, seq, simplify,
};
use crate::int::Int;
use crate::relation::{BasicMapFlags as F, BasicRelationData};
use crate::{GbrMode, LimitResult};

fn lp_min(
    data: &BasicRelationData,
    objective: &[Int],
    tick: &mut Tick<'_>,
) -> LimitResult<RawLpResult> {
    lp::basic_solve(
        data,
        objective,
        &Int::one(),
        SolveOptions {
            maximize: false,
            exact: false,
            witness: true,
        },
        tick,
    )
}

fn initial_solution(
    data: &BasicRelationData,
    objective: &[Int],
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> LimitResult<Vec<Int>> {
    let mut unit_box = data.clone();
    unit_box.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS | F::RATIONAL);
    for i in 0..unit_box.ineq.rows() {
        tick()?;
        let (constant, coefficients) = unit_box
            .ineq
            .row_mut(i)
            .split_first_mut()
            .expect("constant");
        for coefficient in coefficients.iter().filter(|&value| value < &0) {
            *constant += coefficient;
        }
    }
    if let RawLpResult::Optimal {
        witness: Some(mut witness),
        ..
    } = lp_min(&unit_box, objective, tick)?
    {
        sample::vec_ceil(&mut witness);
        return Ok(witness);
    }
    sample::basic_set_sample_data(data, false, gbr, tick)
}

fn add_bounds(
    data: &BasicRelationData,
    objective: &[Int],
    lower: &Int,
    upper: &Int,
) -> BasicRelationData {
    let mut slice = data.clone();
    let mut low = objective.to_vec();
    low[0] -= lower;
    slice.ineq.push(low);
    let mut high: Vec<_> = objective.iter().map(core::ops::Neg::neg).collect();
    high[0] += upper;
    slice.ineq.push(high);
    slice.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS);
    slice
}

fn solve_ilp_search(
    data: &BasicRelationData,
    objective: &[Int],
    mut lower: Int,
    mut incumbent: Vec<Int>,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> LimitResult<(Int, Vec<Int>)> {
    let mut best = seq::inner_product(objective, &incumbent);
    let mut upper = &best - &Int::one();
    let mut divide = true;
    while lower <= upper {
        tick()?;
        let bound = if divide {
            (&lower + &upper).div_floor(&Int::from(2))
        } else {
            upper.clone()
        };
        let slice = add_bounds(data, objective, &lower, &bound);
        let sample = sample::basic_set_sample_data(&slice, false, gbr, tick)?;
        if sample.is_empty() {
            if !divide {
                break;
            }
            lower = &bound + &Int::one();
            divide = false;
        } else {
            best = seq::inner_product(objective, &sample);
            upper = &best - &Int::one();
            incumbent = sample;
            divide = true;
        }
    }
    Ok((best, incumbent))
}

fn solve_ilp(
    data: &BasicRelationData,
    objective: &[Int],
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> LimitResult<RawLpResult> {
    let result = lp_min(data, objective, tick)?;
    let lower = match &result {
        RawLpResult::Empty => return Ok(result),
        RawLpResult::Unbounded => Int::zero(),
        RawLpResult::Optimal {
            numerator, witness, ..
        } => {
            if witness.as_ref().is_some_and(|witness| witness[0] == 1) {
                return Ok(result);
            }
            numerator.clone()
        }
    };

    let sample = initial_solution(data, objective, gbr, tick)?;
    if sample.is_empty() {
        return Ok(RawLpResult::Empty);
    }
    if matches!(result, RawLpResult::Unbounded) {
        return Ok(result);
    }
    let (best, solution) = solve_ilp_search(data, objective, lower, sample, gbr, tick)?;
    Ok(RawLpResult::Optimal {
        numerator: best,
        denominator: Int::one(),
        witness: Some(solution),
    })
}

pub(crate) fn basic_set_solve_ilp(
    data: &BasicRelationData,
    mut objective: Vec<Int>,
    maximize: bool,
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> LimitResult<RawLpResult> {
    tick()?;
    if simplify::plain_is_empty(data) {
        return Ok(RawLpResult::Empty);
    }
    if data.eq.rows() != 0 {
        let mut compressed = data.clone();
        let (forward, _) = equalities::basic_set_remove_equalities(&mut compressed, tick)?;
        let mut transformed = vec![Int::zero(); forward.columns()];
        for (i, value) in objective.iter().enumerate() {
            seq::addmul(&mut transformed, value, forward.row(i));
        }
        let mut result = basic_set_solve_ilp(&compressed, transformed, maximize, gbr, tick)?;
        if let RawLpResult::Optimal {
            witness: Some(witness),
            ..
        } = &mut result
        {
            *witness = sample::mat_vec_product(&forward, witness);
        }
        return Ok(result);
    }
    if maximize {
        seq::neg(&mut objective);
    }
    let mut result = solve_ilp(data, &objective, gbr, tick)?;
    if maximize && let RawLpResult::Optimal { numerator, .. } = &mut result {
        numerator.neg_assign();
    }
    Ok(result)
}
