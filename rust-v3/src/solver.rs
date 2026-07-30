use crate::Context;
use rug::{Integer, Rational};

#[derive(Clone, Debug)]
pub(crate) struct LinearSystem {
    pub(crate) variables: usize,
    pub(crate) inequalities: Vec<Vec<Integer>>,
    pub(crate) equalities: Vec<Vec<Integer>>,
    pub(crate) integer: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CoordinateBound {
    Infeasible,
    Unbounded,
    Finite(Rational),
}

impl LinearSystem {
    pub(crate) fn feasible_sample(&self, ctx: &Context<'_>) -> Option<Vec<Rational>> {
        if self.integer {
            integer_sample(ctx, self)
        } else {
            rational_sample(ctx, &all_inequalities(self), self.variables)
        }
    }

    pub(crate) fn coordinate_bound(
        &self,
        ctx: &Context<'_>,
        variable: usize,
        minimize: bool,
    ) -> CoordinateBound {
        assert!(
            variable < self.variables,
            "optimization variable out of bounds"
        );
        let Some(sample) = self.feasible_sample(ctx) else {
            return CoordinateBound::Infeasible;
        };
        let relaxation = rational_coordinate_bound(ctx, self, variable, minimize);
        let CoordinateBound::Finite(relaxation) = relaxation else {
            return relaxation;
        };
        if !self.integer {
            return CoordinateBound::Finite(relaxation);
        }

        let sample_value = rational_integer(&sample[variable])
            .expect("integer feasibility returned a fractional sample");
        let relaxation_limit = if minimize {
            rational_ceil(&relaxation)
        } else {
            rational_floor(&relaxation)
        };
        let optimum = integer_coordinate_optimum(
            ctx,
            self,
            variable,
            minimize,
            relaxation_limit,
            sample_value,
        );
        CoordinateBound::Finite(Rational::from(optimum))
    }

    pub(crate) fn with_inequality(&self, row: Vec<Integer>) -> Self {
        assert_eq!(row.len(), self.variables + 1, "linear row width mismatch");
        let mut result = self.clone();
        result.inequalities.push(row);
        result
    }
}

fn all_inequalities(system: &LinearSystem) -> Vec<Vec<Integer>> {
    let mut rows =
        Vec::with_capacity(system.inequalities.len() + system.equalities.len().saturating_mul(2));
    rows.extend(system.inequalities.iter().cloned());
    for equality in &system.equalities {
        rows.push(equality.clone());
        rows.push(equality.iter().map(|value| -value.clone()).collect());
    }
    rows
}

fn rational_sample(
    ctx: &Context<'_>,
    rows: &[Vec<Integer>],
    variables: usize,
) -> Option<Vec<Rational>> {
    let mut current = normalize_rows(rows.to_vec(), variables)?;
    let mut stages = vec![Vec::new(); variables];
    for variable in (0..variables).rev() {
        stages[variable] = current.clone();
        current = eliminate_last_variable(ctx, current, variable)?;
    }
    if current.iter().any(|row| row[0] < 0) {
        return None;
    }

    let mut sample = vec![Rational::from(0); variables];
    for variable in 0..variables {
        let mut lower: Option<Rational> = None;
        let mut upper: Option<Rational> = None;
        for row in &stages[variable] {
            let coefficient = &row[1 + variable];
            if coefficient == &0 {
                continue;
            }
            let mut rest = Rational::from(row[0].clone());
            for prior in 0..variable {
                let mut term = Rational::from(row[1 + prior].clone());
                term *= &sample[prior];
                rest += term;
            }
            rest = -rest;
            rest /= coefficient;
            if coefficient > &0 {
                if lower.as_ref().is_none_or(|bound| &rest > bound) {
                    lower = Some(rest);
                }
            } else if upper.as_ref().is_none_or(|bound| &rest < bound) {
                upper = Some(rest);
            }
        }
        let value = match (lower, upper) {
            (Some(lower), Some(upper)) => {
                if lower > upper {
                    return None;
                }
                lower
            }
            (Some(lower), None) => lower,
            (None, Some(upper)) => upper,
            (None, None) => Rational::from(0),
        };
        sample[variable] = value;
    }
    Some(sample)
}

fn eliminate_last_variable(
    ctx: &Context<'_>,
    rows: Vec<Vec<Integer>>,
    variable: usize,
) -> Option<Vec<Vec<Integer>>> {
    let column = 1 + variable;
    let mut positive = Vec::new();
    let mut negative = Vec::new();
    let mut zero = Vec::new();
    for row in rows {
        match row[column].cmp0() {
            core::cmp::Ordering::Greater => positive.push(row),
            core::cmp::Ordering::Less => negative.push(row),
            core::cmp::Ordering::Equal => {
                let mut projected = row;
                projected.remove(column);
                zero.push(projected);
            }
        }
    }
    for lower in &positive {
        for upper in &negative {
            // One charge per generated Fourier-Motzkin inequality pair.
            ctx.charge_work();
            let lower_factor = -upper[column].clone();
            let upper_factor = lower[column].clone();
            let mut combined = Vec::with_capacity(column);
            for position in 0..column {
                combined.push(
                    Integer::from(&lower[position] * &lower_factor)
                        + Integer::from(&upper[position] * &upper_factor),
                );
            }
            zero.push(combined);
        }
    }
    normalize_rows(zero, variable)
}

fn normalize_rows(rows: Vec<Vec<Integer>>, variables: usize) -> Option<Vec<Vec<Integer>>> {
    let mut result: Vec<Vec<Integer>> = Vec::new();
    for mut row in rows {
        assert_eq!(row.len(), variables + 1, "linear row width mismatch");
        let mut divisor = Integer::from(0);
        for value in &row {
            divisor = integer_gcd(divisor, value.clone());
            if divisor == 1 {
                break;
            }
        }
        if divisor > 1 {
            for value in &mut row {
                *value /= &divisor;
            }
        }
        if row[1..].iter().all(|value| value == &0) {
            if row[0] < 0 {
                return None;
            }
            continue;
        }
        if !result.contains(&row) {
            result.push(row);
        }
    }
    Some(result)
}

#[derive(Clone, Debug)]
struct IntegerFormula {
    variables: usize,
    inequalities: Vec<Vec<Integer>>,
    divisibilities: Vec<(Integer, Vec<Integer>)>,
}

fn integer_sample(ctx: &Context<'_>, system: &LinearSystem) -> Option<Vec<Rational>> {
    let formula = IntegerFormula {
        variables: system.variables,
        inequalities: all_inequalities(system),
        divisibilities: Vec::new(),
    };
    integer_formula_sample(ctx, formula)
        .map(|sample| sample.into_iter().map(Rational::from).collect())
}

fn integer_formula_sample(ctx: &Context<'_>, formula: IntegerFormula) -> Option<Vec<Integer>> {
    ctx.checkpoint();
    let formula = normalize_integer_formula(formula)?;
    if formula.variables == 0 {
        return Some(Vec::new());
    }

    let variable = choose_integer_elimination_variable(&formula);
    let (scaled, scale) = scale_integer_variable(formula, variable);
    let period = integer_formula_period(&scaled, variable);
    let lower_bounds = scaled
        .inequalities
        .iter()
        .filter(|row| row[1 + variable] > 0)
        .map(|row| {
            row_without_variable(row, variable)
                .into_iter()
                .map(|value| -value)
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();

    if lower_bounds.is_empty() {
        let mut residue = Integer::from(0);
        while residue < period {
            // One charge per Cooper residue/search branch.
            ctx.charge_work();
            let reduced = integer_formula_at_negative_infinity(&scaled, variable, &residue);
            if let Some(mut sample) = integer_formula_sample(ctx, reduced) {
                let mut scaled_value = residue.clone();
                let upper = scaled
                    .inequalities
                    .iter()
                    .filter(|row| row[1 + variable] < 0)
                    .map(|row| evaluate_integer_row(&row_without_variable(row, variable), &sample))
                    .min();
                if let Some(upper) = upper
                    && scaled_value > upper
                {
                    let distance = Integer::from(&scaled_value - &upper);
                    let steps = ceil_div_positive(&distance, &period);
                    scaled_value -= Integer::from(steps * &period);
                }
                if Integer::from(&scaled_value % &scale) == 0 {
                    let value = Integer::from(scaled_value / &scale);
                    sample.insert(variable, value);
                    debug_assert!(integer_formula_satisfied(
                        &scaled, &sample, variable, &scale
                    ));
                    return Some(sample);
                }
            }
            residue += 1;
        }
        return None;
    }

    for lower in lower_bounds {
        let mut offset = Integer::from(0);
        while offset < period {
            // One charge per Cooper lower-bound/search branch.
            ctx.charge_work();
            let mut candidate = lower.clone();
            candidate[0] += &offset;
            let reduced = substitute_integer_variable(&scaled, variable, &candidate);
            if let Some(mut sample) = integer_formula_sample(ctx, reduced) {
                let scaled_value = evaluate_integer_row(&candidate, &sample);
                if Integer::from(&scaled_value % &scale) == 0 {
                    let value = Integer::from(scaled_value / &scale);
                    sample.insert(variable, value);
                    debug_assert!(integer_formula_satisfied(
                        &scaled, &sample, variable, &scale
                    ));
                    return Some(sample);
                }
            }
            offset += 1;
        }
    }
    None
}

fn normalize_integer_formula(mut formula: IntegerFormula) -> Option<IntegerFormula> {
    let mut inequalities = Vec::with_capacity(formula.inequalities.len());
    for mut row in formula.inequalities {
        assert_eq!(
            row.len(),
            formula.variables + 1,
            "integer inequality width mismatch"
        );
        let mut divisor = Integer::from(0);
        for value in &row {
            divisor = integer_gcd(divisor, value.clone());
            if divisor == 1 {
                break;
            }
        }
        if divisor > 1 {
            for value in &mut row {
                *value /= &divisor;
            }
        }
        if row[1..].iter().all(|value| value == &0) {
            if row[0] < 0 {
                return None;
            }
            continue;
        }
        if !inequalities.contains(&row) {
            inequalities.push(row);
        }
    }

    let mut divisibilities = Vec::with_capacity(formula.divisibilities.len());
    for (mut modulus, mut row) in formula.divisibilities {
        assert_ne!(modulus, 0, "integer divisibility modulus must be nonzero");
        assert_eq!(
            row.len(),
            formula.variables + 1,
            "integer divisibility width mismatch"
        );
        modulus.abs_mut();
        let mut divisor = modulus.clone();
        for value in &row {
            divisor = integer_gcd(divisor, value.clone());
            if divisor == 1 {
                break;
            }
        }
        if divisor > 1 {
            modulus /= &divisor;
            for value in &mut row {
                *value /= &divisor;
            }
        }
        if modulus == 1 {
            continue;
        }
        if row[1..].iter().all(|value| value == &0) {
            if Integer::from(&row[0] % &modulus) != 0 {
                return None;
            }
            continue;
        }
        let atom = (modulus, row);
        if !divisibilities.contains(&atom) {
            divisibilities.push(atom);
        }
    }
    formula.inequalities = inequalities;
    formula.divisibilities = divisibilities;
    Some(formula)
}

fn choose_integer_elimination_variable(formula: &IntegerFormula) -> usize {
    (0..formula.variables)
        .min_by_key(|variable| {
            let mut lcm = Integer::from(1);
            let mut occurrences = 0_usize;
            for row in &formula.inequalities {
                let coefficient = &row[1 + variable];
                if coefficient != &0 {
                    lcm = integer_lcm(lcm, coefficient.clone());
                    occurrences += 1;
                }
            }
            for (_, row) in &formula.divisibilities {
                let coefficient = &row[1 + variable];
                if coefficient != &0 {
                    lcm = integer_lcm(lcm, coefficient.clone());
                    occurrences += 1;
                }
            }
            (lcm.significant_bits(), occurrences, *variable)
        })
        .expect("a nonempty integer formula has a variable")
}

fn scale_integer_variable(formula: IntegerFormula, variable: usize) -> (IntegerFormula, Integer) {
    let mut scale = Integer::from(1);
    for row in &formula.inequalities {
        let coefficient = &row[1 + variable];
        if coefficient != &0 {
            scale = integer_lcm(scale, coefficient.clone());
        }
    }
    for (_, row) in &formula.divisibilities {
        let coefficient = &row[1 + variable];
        if coefficient != &0 {
            scale = integer_lcm(scale, coefficient.clone());
        }
    }
    if scale == 0 {
        scale = Integer::from(1);
    }

    let inequalities = formula
        .inequalities
        .into_iter()
        .map(|row| scale_integer_inequality(row, variable, &scale))
        .collect();
    let mut divisibilities = formula
        .divisibilities
        .into_iter()
        .map(|(modulus, row)| scale_integer_divisibility(modulus, row, variable, &scale))
        .collect::<Vec<_>>();
    if scale > 1 {
        let mut row = vec![Integer::from(0); formula.variables + 1];
        row[1 + variable] = Integer::from(1);
        divisibilities.push((scale.clone(), row));
    }
    (
        IntegerFormula {
            variables: formula.variables,
            inequalities,
            divisibilities,
        },
        scale,
    )
}

fn scale_integer_inequality(
    mut row: Vec<Integer>,
    variable: usize,
    scale: &Integer,
) -> Vec<Integer> {
    let column = 1 + variable;
    let coefficient = row[column].clone();
    if coefficient == 0 {
        return row;
    }
    let mut magnitude = coefficient.clone();
    magnitude.abs_mut();
    let factor = Integer::from(scale / magnitude);
    for (position, value) in row.iter_mut().enumerate() {
        if position != column {
            *value *= &factor;
        }
    }
    row[column] = Integer::from(if coefficient > 0 { 1 } else { -1 });
    row
}

fn scale_integer_divisibility(
    mut modulus: Integer,
    mut row: Vec<Integer>,
    variable: usize,
    scale: &Integer,
) -> (Integer, Vec<Integer>) {
    let column = 1 + variable;
    let coefficient = row[column].clone();
    if coefficient == 0 {
        return (modulus, row);
    }
    let mut magnitude = coefficient.clone();
    magnitude.abs_mut();
    let factor = Integer::from(scale / magnitude);
    modulus *= &factor;
    for (position, value) in row.iter_mut().enumerate() {
        if position != column {
            *value *= &factor;
        }
    }
    row[column] = Integer::from(if coefficient > 0 { 1 } else { -1 });
    (modulus, row)
}

fn integer_formula_period(formula: &IntegerFormula, variable: usize) -> Integer {
    formula
        .divisibilities
        .iter()
        .filter(|(_, row)| row[1 + variable] != 0)
        .fold(Integer::from(1), |period, (modulus, _)| {
            integer_lcm(period, modulus.clone())
        })
}

fn integer_formula_at_negative_infinity(
    formula: &IntegerFormula,
    variable: usize,
    residue: &Integer,
) -> IntegerFormula {
    let inequalities = formula
        .inequalities
        .iter()
        .filter(|row| row[1 + variable] == 0)
        .map(|row| row_without_variable(row, variable))
        .collect();
    let mut replacement = vec![Integer::from(0); formula.variables];
    replacement[0] = residue.clone();
    let divisibilities = formula
        .divisibilities
        .iter()
        .map(|(modulus, row)| {
            (
                modulus.clone(),
                substitute_integer_row(row, variable, &replacement),
            )
        })
        .collect();
    IntegerFormula {
        variables: formula.variables - 1,
        inequalities,
        divisibilities,
    }
}

fn substitute_integer_variable(
    formula: &IntegerFormula,
    variable: usize,
    replacement: &[Integer],
) -> IntegerFormula {
    assert_eq!(
        replacement.len(),
        formula.variables,
        "integer substitution width mismatch"
    );
    IntegerFormula {
        variables: formula.variables - 1,
        inequalities: formula
            .inequalities
            .iter()
            .map(|row| substitute_integer_row(row, variable, replacement))
            .collect(),
        divisibilities: formula
            .divisibilities
            .iter()
            .map(|(modulus, row)| {
                (
                    modulus.clone(),
                    substitute_integer_row(row, variable, replacement),
                )
            })
            .collect(),
    }
}

fn substitute_integer_row(
    row: &[Integer],
    variable: usize,
    replacement: &[Integer],
) -> Vec<Integer> {
    let coefficient = &row[1 + variable];
    let mut result = Vec::with_capacity(row.len() - 1);
    result.push(row[0].clone() + Integer::from(coefficient * &replacement[0]));
    let mut replacement_position = 1;
    for source in 0..row.len() - 1 {
        if source == variable {
            continue;
        }
        result.push(
            row[1 + source].clone()
                + Integer::from(coefficient * &replacement[replacement_position]),
        );
        replacement_position += 1;
    }
    result
}

fn row_without_variable(row: &[Integer], variable: usize) -> Vec<Integer> {
    let mut result = row.to_vec();
    result.remove(1 + variable);
    result
}

fn evaluate_integer_row(row: &[Integer], values: &[Integer]) -> Integer {
    assert_eq!(
        row.len(),
        values.len() + 1,
        "integer row evaluation width mismatch"
    );
    row[1..]
        .iter()
        .zip(values)
        .fold(row[0].clone(), |sum, (coefficient, value)| {
            sum + Integer::from(coefficient * value)
        })
}

fn ceil_div_positive(value: &Integer, divisor: &Integer) -> Integer {
    debug_assert!(value >= &0);
    debug_assert!(divisor > &0);
    let mut quotient = Integer::from(value / divisor);
    if Integer::from(value % divisor) != 0 {
        quotient += 1;
    }
    quotient
}

fn integer_formula_satisfied(
    scaled: &IntegerFormula,
    sample: &[Integer],
    variable: usize,
    scale: &Integer,
) -> bool {
    let mut scaled_sample = sample.to_vec();
    scaled_sample[variable] *= scale;
    scaled
        .inequalities
        .iter()
        .all(|row| evaluate_integer_row(row, &scaled_sample) >= 0)
        && scaled.divisibilities.iter().all(|(modulus, row)| {
            Integer::from(evaluate_integer_row(row, &scaled_sample) % modulus) == 0
        })
}

fn rational_coordinate_bound(
    ctx: &Context<'_>,
    system: &LinearSystem,
    variable: usize,
    minimize: bool,
) -> CoordinateBound {
    let mut rows = all_inequalities(system);
    if variable != 0 {
        for row in &mut rows {
            row.swap(1, 1 + variable);
        }
    }
    let mut remaining = system.variables;
    while remaining > 1 {
        let Some(projected) = eliminate_last_variable(ctx, rows, remaining - 1) else {
            return CoordinateBound::Infeasible;
        };
        rows = projected;
        remaining -= 1;
    }
    let mut bound: Option<Rational> = None;
    for row in rows {
        let coefficient = &row[1];
        if coefficient == &0 {
            if row[0] < 0 {
                return CoordinateBound::Infeasible;
            }
            continue;
        }
        if (minimize && coefficient < &0) || (!minimize && coefficient > &0) {
            continue;
        }
        let mut candidate = Rational::from(-row[0].clone());
        candidate /= coefficient;
        let improves = if minimize {
            bound.as_ref().is_none_or(|current| &candidate > current)
        } else {
            bound.as_ref().is_none_or(|current| &candidate < current)
        };
        if improves {
            bound = Some(candidate);
        }
    }
    bound.map_or(CoordinateBound::Unbounded, CoordinateBound::Finite)
}

fn integer_coordinate_optimum(
    ctx: &Context<'_>,
    system: &LinearSystem,
    variable: usize,
    minimize: bool,
    relaxation_limit: Integer,
    sample: Integer,
) -> Integer {
    if relaxation_limit == sample {
        return sample;
    }
    let (mut low, mut high) = if minimize {
        (relaxation_limit, sample)
    } else {
        (sample, relaxation_limit)
    };
    while low < high {
        // One charge per integer optimization search node.
        ctx.charge_work();
        let mut midpoint = Integer::from(&low + &high);
        if !minimize {
            midpoint += 1;
        }
        midpoint >>= 1;
        let candidate = if minimize {
            let mut row = vec![Integer::from(0); system.variables + 1];
            row[0] = midpoint.clone();
            row[1 + variable] = Integer::from(-1);
            system.with_inequality(row)
        } else {
            let mut row = vec![Integer::from(0); system.variables + 1];
            row[0] = -midpoint.clone();
            row[1 + variable] = Integer::from(1);
            system.with_inequality(row)
        };
        let feasible = candidate.feasible_sample(ctx).is_some();
        if minimize {
            if feasible {
                high = midpoint;
            } else {
                low = Integer::from(midpoint + 1);
            }
        } else if feasible {
            low = midpoint;
        } else {
            high = Integer::from(midpoint - 1);
        }
    }
    low
}

pub(crate) fn rational_floor(value: &Rational) -> Integer {
    let numerator = value.numer();
    let denominator = value.denom();
    let mut quotient = Integer::from(numerator / denominator);
    if numerator < &0 && Integer::from(numerator % denominator) != 0 {
        quotient -= 1;
    }
    quotient
}

pub(crate) fn rational_ceil(value: &Rational) -> Integer {
    -rational_floor(&(-value.clone()))
}

pub(crate) fn rational_integer(value: &Rational) -> Option<Integer> {
    (value.denom() == &1).then(|| value.numer().clone())
}

fn integer_lcm(mut left: Integer, mut right: Integer) -> Integer {
    left.abs_mut();
    right.abs_mut();
    if left == 0 || right == 0 {
        return Integer::from(0);
    }
    let divisor = integer_gcd(left.clone(), right.clone());
    Integer::from(Integer::from(left / divisor) * right)
}

fn integer_gcd(mut left: Integer, mut right: Integer) -> Integer {
    left.abs_mut();
    right.abs_mut();
    while right != 0 {
        let remainder = Integer::from(&left % &right);
        left = right;
        right = remainder;
    }
    left
}
