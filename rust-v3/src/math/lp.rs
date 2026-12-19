/*
 * Copyright 2008-2009 Katholieke Universiteit Leuven
 *
 * Use of this software is governed by the MIT license
 *
 * Written by Sven Verdoolaege, K.U.Leuven, Departement
 * Computerwetenschappen, Celestijnenlaan 200A, B-3001 Leuven, Belgium
 */

//! Linear optimization over the rational relaxation of basic relations.

use super::{
    seq, simplify,
    tab::{Tab, TabLpResult},
};
use crate::int::Int;
use crate::relation::BasicRelationData;
use crate::{IslError, IslResult};
use core::cmp::Ordering;

#[derive(Clone, Copy)]
pub(crate) struct SolveOptions {
    pub(crate) maximize: bool,
    pub(crate) exact: bool,
    pub(crate) witness: bool,
}

pub(crate) enum RawLpResult {
    Empty,
    Unbounded,
    Optimal {
        numerator: Int,
        denominator: Int,
        witness: Option<Vec<Int>>,
    },
}

pub(crate) fn basic_solve(
    data: &BasicRelationData,
    objective: &[Int],
    denominator: &Int,
    options: SolveOptions,
    tick: &mut dyn FnMut() -> IslResult<()>,
) -> IslResult<RawLpResult> {
    if objective.len() != data.layout().constraint_width() || *denominator <= 0 {
        return Err(IslError::Invalid(
            "invalid LP objective width or denominator".into(),
        ));
    }
    let mut data = data.clone();
    simplify::gauss(&mut data, &mut *tick)?;
    let mut tab = Tab::from_basic_map(&data, false, tick)?;
    let mut negated;
    let objective = if options.maximize {
        negated = objective.to_vec();
        seq::neg(&mut negated);
        &negated
    } else {
        objective
    };
    Ok(
        match tab.min(objective, denominator, false, options.exact, tick)? {
            TabLpResult::Empty => RawLpResult::Empty,
            TabLpResult::Unbounded => RawLpResult::Unbounded,
            TabLpResult::Optimal {
                mut numerator,
                denominator,
            } => {
                if options.maximize {
                    numerator.neg_assign();
                }
                RawLpResult::Optimal {
                    numerator,
                    denominator,
                    witness: options.witness.then(|| tab.get_sample_value()),
                }
            }
        },
    )
}

impl RawLpResult {
    pub(crate) fn improves(&self, previous: &Self, maximize: bool) -> bool {
        match (self, previous) {
            (Self::Empty, _) | (_, Self::Unbounded) => false,
            (Self::Unbounded, _) | (Self::Optimal { .. }, Self::Empty) => true,
            (
                Self::Optimal {
                    numerator: a,
                    denominator: b,
                    ..
                },
                Self::Optimal {
                    numerator: c,
                    denominator: d,
                    ..
                },
            ) => {
                let comparison = (a * d).cmp(&(c * b));
                comparison
                    == if maximize {
                        Ordering::Greater
                    } else {
                        Ordering::Less
                    }
            }
        }
    }
}

pub(crate) fn union_solve<'a>(
    parts: impl IntoIterator<Item = &'a BasicRelationData>,
    width: usize,
    objective: &[Int],
    denominator: &Int,
    options: SolveOptions,
    tick: &mut dyn FnMut() -> IslResult<()>,
) -> IslResult<RawLpResult> {
    if objective.len() != width || *denominator <= 0 {
        return Err(IslError::Invalid(
            "invalid union LP objective width or denominator".into(),
        ));
    }
    let mut best = RawLpResult::Empty;
    let mut coefficients = objective.to_vec();
    for data in parts {
        coefficients.resize_with(data.layout().constraint_width(), Int::zero);
        let result = basic_solve(data, &coefficients, denominator, options, tick)?;
        if matches!(result, RawLpResult::Unbounded) {
            return Ok(result);
        }
        if result.improves(&best, options.maximize) {
            best = result;
        }
    }
    Ok(best)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::storage::{DenseRows, RowLayout};

    #[test]
    fn maximization_rounds_toward_negative_infinity() {
        let mut data = BasicRelationData::new(RowLayout::for_set(0, 1, 0), DenseRows::empty(3));
        data.ineq.push(vec![Int::zero(), Int::one()]);
        data.ineq.push(vec![Int::from(5), Int::from(-2)]);
        let result = basic_solve(
            &data,
            &[Int::zero(), Int::one()],
            &Int::from(2),
            SolveOptions {
                maximize: true,
                exact: false,
                witness: true,
            },
            &mut || Ok(()),
        )
        .unwrap();
        let RawLpResult::Optimal {
            numerator,
            denominator,
            witness,
        } = result
        else {
            panic!("expected an optimum")
        };
        assert_eq!((numerator, denominator), (Int::one(), Int::one()));
        assert_eq!(witness.unwrap(), [Int::from(2), Int::from(5)]);
    }

    #[test]
    fn union_solve_can_omit_the_witness() {
        let mut data = BasicRelationData::new(RowLayout::for_set(0, 1, 0), DenseRows::empty(3));
        data.ineq.push(vec![Int::one(), Int::from(-2)]);
        let result = union_solve(
            [&data],
            2,
            &[Int::zero(), Int::one()],
            &Int::one(),
            SolveOptions {
                maximize: true,
                exact: true,
                witness: false,
            },
            &mut || Ok(()),
        )
        .unwrap();
        assert!(
            matches!(result, RawLpResult::Optimal { numerator, denominator, witness: None }
            if numerator == 1 && denominator == 2)
        );
    }
}
