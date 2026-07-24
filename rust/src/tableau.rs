use crate::basic_map::BasicMapData;
#[cfg(test)]
use crate::int::gcd_slice;
use crate::int::{IntMatrix, normalize_seq};
use rug::{Integer, Rational};
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TabVarRef {
    Variable(usize),
    Constraint(usize),
}

impl TabVarRef {
    fn order_key(self) -> isize {
        match self {
            Self::Variable(variable) => variable as isize,
            Self::Constraint(constraint) => -(constraint as isize) - 1,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct TabVar {
    index: Option<usize>,
    is_row: bool,
    is_nonnegative: bool,
    is_zero: bool,
    is_redundant: bool,
    negated: bool,
}

impl TabVar {
    fn column(index: usize) -> Self {
        Self {
            index: Some(index),
            is_row: false,
            is_nonnegative: false,
            is_zero: false,
            is_redundant: false,
            negated: false,
        }
    }

    fn row(index: usize) -> Self {
        Self {
            index: Some(index),
            is_row: true,
            is_nonnegative: false,
            is_zero: false,
            is_redundant: false,
            negated: false,
        }
    }
}

/// Exact rational tableau using the same row representation and pivot rule as
/// `isl_tab`.
///
/// Each row is `[denominator, constant numerator, column numerators...]` and
/// represents one row variable as an affine expression of the column
/// variables.  Column variables have sample value zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RationalLpResult {
    Empty,
    Unbounded,
    Optimal(Rational),
}

#[derive(Clone, Debug)]
pub(crate) struct Tableau {
    matrix: IntMatrix,
    variables: Vec<TabVar>,
    constraints: Vec<TabVar>,
    row_variables: Vec<TabVarRef>,
    column_variables: Vec<TabVarRef>,
    dead_columns: usize,
    redundant_rows: usize,
    equality_count: usize,
    rational: bool,
    empty: bool,
}

impl Tableau {
    pub(crate) fn new(variable_count: usize) -> Self {
        Self {
            matrix: IntMatrix::zero(0, 2 + variable_count),
            variables: (0..variable_count).map(TabVar::column).collect(),
            constraints: Vec::new(),
            row_variables: Vec::new(),
            column_variables: (0..variable_count).map(TabVarRef::Variable).collect(),
            dead_columns: 0,
            redundant_rows: 0,
            equality_count: 0,
            rational: false,
            empty: false,
        }
    }
    pub(crate) fn from_constraints(
        variable_count: usize,
        equalities: &[Vec<Integer>],
        inequalities: &[Vec<Integer>],
        rational: bool,
    ) -> Self {
        let mut tableau = Self::new(variable_count);
        tableau.rational = rational;
        for equality in equalities {
            tableau.add_valid_equality(equality);
            if tableau.empty {
                return tableau;
            }
        }
        for inequality in inequalities {
            tableau.add_inequality(inequality);
            if tableau.empty {
                return tableau;
            }
        }
        tableau
    }

    pub(crate) fn from_basic_map(map: &BasicMapData) -> Self {
        let mut normalized = map.clone();
        normalized.normalize();
        let mut tableau = Self::new(normalized.total_dimension());
        tableau.rational = normalized.flags().rational;
        if normalized.is_plain_empty() {
            tableau.empty = true;
            return tableau;
        }
        for equality in 0..normalized.equality_count() {
            tableau.add_valid_equality(normalized.equalities().row(equality));
            if tableau.empty {
                return tableau;
            }
        }
        for inequality in 0..normalized.inequality_count() {
            tableau.add_inequality(normalized.inequalities().row(inequality));
            if tableau.empty {
                return tableau;
            }
        }
        for inequality in normalized.known_division_inequalities() {
            tableau.add_inequality(&inequality);
            if tableau.empty {
                return tableau;
            }
        }
        tableau
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.empty
    }

    pub(crate) fn row_count(&self) -> usize {
        self.row_variables.len()
    }

    pub(crate) fn column_count(&self) -> usize {
        self.column_variables.len()
    }

    pub(crate) fn variable_count(&self) -> usize {
        self.variables.len()
    }

    fn tab_var(&self, variable: TabVarRef) -> &TabVar {
        match variable {
            TabVarRef::Variable(variable) => &self.variables[variable],
            TabVarRef::Constraint(constraint) => &self.constraints[constraint],
        }
    }

    fn tab_var_mut(&mut self, variable: TabVarRef) -> &mut TabVar {
        match variable {
            TabVarRef::Variable(variable) => &mut self.variables[variable],
            TabVarRef::Constraint(constraint) => &mut self.constraints[constraint],
        }
    }

    fn variable_from_row(&self, row: usize) -> TabVarRef {
        self.row_variables[row]
    }

    fn variable_from_column(&self, column: usize) -> TabVarRef {
        self.column_variables[column]
    }

    fn allocate_constraint(&mut self) -> usize {
        let constraint = self.constraints.len();
        let row = self.row_count();
        self.constraints.push(TabVar::row(row));
        self.row_variables.push(TabVarRef::Constraint(constraint));
        self.matrix.insert_zero_rows(row, 1);
        constraint
    }

    /// Express an affine row over the original variables in terms of the
    /// current column variables and add it as a new constraint row.
    fn add_row(&mut self, line: &[Integer]) -> usize {
        assert_eq!(
            line.len(),
            1 + self.variable_count(),
            "tableau row has incompatible dimensions"
        );
        let constraint = self.allocate_constraint();
        let row_index = self.constraints[constraint].index.unwrap();
        self.matrix[(row_index, 0)] = Integer::from(1);
        self.matrix[(row_index, 1)] = line[0].clone();

        for variable in 0..self.variable_count() {
            if self.variables[variable].is_zero || line[1 + variable] == 0 {
                continue;
            }
            if self.variables[variable].is_row {
                let variable_row = self.variables[variable].index.unwrap();
                let row_denominator = self.matrix[(row_index, 0)].clone();
                let variable_denominator = self.matrix[(variable_row, 0)].clone();
                let lcm = row_denominator.clone().lcm(&variable_denominator);
                let row_factor = lcm.clone() / row_denominator;
                let mut variable_factor = lcm.clone() / variable_denominator;
                variable_factor *= &line[1 + variable];
                for column in 1..self.matrix.columns() {
                    let mut value = self.matrix[(row_index, column)].clone();
                    value *= &row_factor;
                    let mut term = self.matrix[(variable_row, column)].clone();
                    term *= &variable_factor;
                    value += term;
                    self.matrix[(row_index, column)] = value;
                }
                self.matrix[(row_index, 0)] = lcm;
            } else {
                let column = self.variables[variable].index.unwrap();
                let mut term = line[1 + variable].clone();
                term *= self.matrix[(row_index, 0)].clone();
                self.matrix[(row_index, 2 + column)] += term;
            }
        }
        normalize_seq(self.matrix.row_mut(row_index));
        constraint
    }

    fn row_compare(&self, left: usize, right: usize, column: usize) -> Ordering {
        let mut cross = self.matrix[(left, 1)].clone();
        cross *= &self.matrix[(right, 2 + column)];
        let mut other = self.matrix[(right, 1)].clone();
        other *= &self.matrix[(left, 2 + column)];
        cross -= other;
        cross.cmp0()
    }

    /// Select the most stringent limiting row, matching isl's ratio and
    /// Bland-style tie-breaking rules.
    fn pivot_row(&self, skip: Option<TabVarRef>, direction: i32, column: usize) -> Option<usize> {
        let mut selected = None;
        for row in self.redundant_rows..self.row_count() {
            if skip.is_some_and(|skip| {
                self.tab_var(skip).is_row && self.tab_var(skip).index == Some(row)
            }) {
                continue;
            }
            let row_variable = self.variable_from_row(row);
            if !self.tab_var(row_variable).is_nonnegative {
                continue;
            }
            let coefficient_sign = self.matrix[(row, 2 + column)].cmp0();
            let coefficient_sign = match coefficient_sign {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            };
            if direction * coefficient_sign >= 0 {
                continue;
            }
            let Some(previous) = selected else {
                selected = Some(row);
                continue;
            };
            let comparison = self.row_compare(previous, row, column);
            let signed_comparison = if direction > 0 {
                comparison
            } else {
                comparison.reverse()
            };
            if signed_comparison == Ordering::Less
                || (signed_comparison == Ordering::Equal
                    && self.variable_from_row(row).order_key()
                        < self.variable_from_row(previous).order_key())
            {
                selected = Some(row);
            }
        }
        selected
    }

    /// Find a pivot that moves a row variable in `direction`.
    fn find_pivot(
        &self,
        variable: TabVarRef,
        skip: Option<TabVarRef>,
        direction: i32,
    ) -> Option<(usize, usize)> {
        let tab_variable = self.tab_var(variable);
        assert!(tab_variable.is_row, "pivot search requires a row variable");
        let variable_row = tab_variable.index.unwrap();
        let mut column = None;
        for candidate in self.dead_columns..self.column_count() {
            let coefficient = &self.matrix[(variable_row, 2 + candidate)];
            if coefficient == &0 {
                continue;
            }
            let sign = if coefficient > &0 { 1 } else { -1 };
            if sign != direction
                && self
                    .tab_var(self.variable_from_column(candidate))
                    .is_nonnegative
            {
                continue;
            }
            if column.is_none_or(|selected| {
                self.variable_from_column(candidate).order_key()
                    < self.variable_from_column(selected).order_key()
            }) {
                column = Some(candidate);
            }
        }
        let column = column?;
        let coefficient_direction = if self.matrix[(variable_row, 2 + column)] > 0 {
            direction
        } else {
            -direction
        };
        let row = self
            .pivot_row(skip, coefficient_direction, column)
            .unwrap_or(variable_row);
        Some((row, column))
    }

    pub(crate) fn pivot(&mut self, row: usize, column: usize) {
        assert!(row < self.row_count(), "tableau row out of bounds");
        assert!(column < self.column_count(), "tableau column out of bounds");
        assert_ne!(self.matrix[(row, 2 + column)], 0, "tableau pivot is zero");

        let pivot_offset = 2 + column;
        let denominator = self.matrix[(row, 0)].clone();
        let pivot = self.matrix[(row, pivot_offset)].clone();
        self.matrix[(row, 0)] = pivot;
        self.matrix[(row, pivot_offset)] = denominator;
        let positive_pivot = self.matrix[(row, 0)] > 0;
        if !positive_pivot {
            self.matrix[(row, 0)] = -self.matrix[(row, 0)].clone();
            self.matrix[(row, pivot_offset)] = -self.matrix[(row, pivot_offset)].clone();
        } else {
            for offset in 1..self.matrix.columns() {
                if offset != pivot_offset {
                    self.matrix[(row, offset)] = -self.matrix[(row, offset)].clone();
                }
            }
        }
        if self.matrix[(row, 0)] != 1 {
            normalize_seq(self.matrix.row_mut(row));
        }

        let pivot_row = self.matrix.row(row).to_vec();
        for other_row in 0..self.row_count() {
            if other_row == row || self.matrix[(other_row, pivot_offset)] == 0 {
                continue;
            }
            let other_pivot = self.matrix[(other_row, pivot_offset)].clone();
            let pivot_denominator = pivot_row[0].clone();
            self.matrix[(other_row, 0)] *= &pivot_denominator;
            for offset in 1..self.matrix.columns() {
                if offset == pivot_offset {
                    continue;
                }
                let mut value = self.matrix[(other_row, offset)].clone();
                value *= &pivot_denominator;
                let mut term = pivot_row[offset].clone();
                term *= &other_pivot;
                value += term;
                self.matrix[(other_row, offset)] = value;
            }
            self.matrix[(other_row, pivot_offset)] = other_pivot * &pivot_row[pivot_offset];
            if self.matrix[(other_row, 0)] != 1 {
                normalize_seq(self.matrix.row_mut(other_row));
            }
        }

        let row_variable = self.row_variables[row];
        let column_variable = self.column_variables[column];
        self.row_variables[row] = column_variable;
        self.column_variables[column] = row_variable;
        {
            let variable = self.tab_var_mut(column_variable);
            variable.is_row = true;
            variable.index = Some(row);
        }
        {
            let variable = self.tab_var_mut(row_variable);
            variable.is_row = false;
            variable.index = Some(column);
        }
    }

    fn row_is_negative(&self, row: usize) -> bool {
        self.matrix[(row, 1)] < 0
    }

    fn restore_row(&mut self, variable: TabVarRef) -> bool {
        while {
            let tab_variable = self.tab_var(variable);
            tab_variable.is_row && self.row_is_negative(tab_variable.index.unwrap())
        } {
            let Some((row, column)) = self.find_pivot(variable, Some(variable), 1) else {
                break;
            };
            self.pivot(row, column);
            if !self.tab_var(variable).is_row {
                return true;
            }
        }
        let variable = self.tab_var(variable);
        !variable.is_row || !self.row_is_negative(variable.index.unwrap())
    }

    fn drop_new_constraint_row(&mut self, constraint: usize) {
        assert_eq!(constraint + 1, self.constraints.len());
        let variable = &self.constraints[constraint];
        assert!(variable.is_row, "new constraint is not a row variable");
        let row = variable.index.unwrap();
        assert_eq!(row + 1, self.row_count());
        self.matrix.drop_rows(row, 1);
        self.row_variables.pop();
        self.constraints.pop();
    }

    fn swap_columns(&mut self, left: usize, right: usize) {
        if left == right {
            return;
        }
        self.column_variables.swap(left, right);
        self.matrix.swap_columns(2 + left, 2 + right);
        let left_variable = self.column_variables[left];
        let right_variable = self.column_variables[right];
        self.tab_var_mut(left_variable).index = Some(left);
        self.tab_var_mut(right_variable).index = Some(right);
    }

    fn kill_column(&mut self, column: usize) {
        let variable = self.variable_from_column(column);
        self.tab_var_mut(variable).is_zero = true;
        let last = self.column_count() - 1;
        if column != last {
            self.swap_columns(column, last);
        }
        let removed = self.column_variables.pop().unwrap();
        debug_assert_eq!(removed, variable);
        self.tab_var_mut(variable).index = None;
        self.matrix.drop_columns(2 + last, 1);
    }

    /// Add an equality already known to be consistent with preceding
    /// equalities.  A newly exposed non-zero constant marks the tableau empty.
    pub(crate) fn add_valid_equality(&mut self, equality: &[Integer]) {
        if self.empty {
            return;
        }
        let constraint = self.add_row(equality);
        let row = self.constraints[constraint].index.unwrap();
        let pivot = (self.dead_columns..self.column_count())
            .find(|column| self.matrix[(row, 2 + *column)] != 0);
        let Some(column) = pivot else {
            if self.matrix[(row, 1)] != 0 {
                self.empty = true;
            }
            self.drop_new_constraint_row(constraint);
            return;
        };
        self.pivot(row, column);
        self.kill_column(column);
        self.equality_count += 1;
    }

    pub(crate) fn add_inequality(&mut self, inequality: &[Integer]) {
        if self.empty {
            return;
        }
        let constraint = self.add_row(inequality);
        self.constraints[constraint].is_nonnegative = true;
        if !self.restore_row(TabVarRef::Constraint(constraint)) {
            self.empty = true;
        }
    }
    pub(crate) fn minimize(&mut self, objective: &[Integer]) -> RationalLpResult {
        if self.empty {
            return RationalLpResult::Empty;
        }
        let objective_constraint = self.add_row(objective);
        let objective_variable = TabVarRef::Constraint(objective_constraint);
        loop {
            let objective_row = self.tab_var(objective_variable).index.unwrap();
            let Some((row, column)) =
                self.find_pivot(objective_variable, Some(objective_variable), -1)
            else {
                return RationalLpResult::Optimal(Rational::from((
                    self.matrix[(objective_row, 1)].clone(),
                    self.matrix[(objective_row, 0)].clone(),
                )));
            };
            if row == objective_row {
                return RationalLpResult::Unbounded;
            }
            self.pivot(row, column);
        }
    }

    #[cfg(test)]
    pub(crate) fn maximize(&mut self, objective: &[Integer]) -> RationalLpResult {
        let negated = objective
            .iter()
            .map(|value| -value.clone())
            .collect::<Vec<_>>();
        match self.minimize(&negated) {
            RationalLpResult::Optimal(value) => RationalLpResult::Optimal(-value),
            other => other,
        }
    }

    pub(crate) fn sample(&self) -> Vec<Rational> {
        (0..self.variable_count())
            .map(|variable| {
                let variable = &self.variables[variable];
                if variable.is_zero || !variable.is_row {
                    Rational::from((0, 1))
                } else {
                    let row = variable.index.unwrap();
                    Rational::from((self.matrix[(row, 1)].clone(), self.matrix[(row, 0)].clone()))
                }
            })
            .collect()
    }

    pub(crate) fn sample_is_integral(&self) -> bool {
        self.sample().iter().all(|value| value.denom() == &1)
    }
    pub(crate) fn integer_sample(&self) -> Option<Vec<Integer>> {
        if self.empty || !self.sample_is_integral() {
            return None;
        }
        Some(
            self.sample()
                .into_iter()
                .map(|value| value.numer().clone())
                .collect(),
        )
    }

    #[cfg(test)]
    pub(crate) fn manifestly_nonintegral_variable(&self) -> Option<usize> {
        if self.rational || self.empty {
            return None;
        }
        (0..self.variable_count()).find(|variable| {
            let variable = &self.variables[*variable];
            if !variable.is_row {
                return false;
            }
            let row = variable.index.unwrap();
            self.matrix.row(row)[2 + self.dead_columns..]
                .iter()
                .all(|value| value == &0)
                && !self.matrix[(row, 1)].is_divisible(&self.matrix[(row, 0)])
        })
    }

    #[cfg(test)]
    pub(crate) fn assert_feasible_sample(&self) {
        if self.empty {
            return;
        }
        for row in self.redundant_rows..self.row_count() {
            let variable = self.variable_from_row(row);
            if self.tab_var(variable).is_nonnegative {
                assert!(
                    self.matrix[(row, 1)] >= 0,
                    "tableau sample violates a constraint"
                );
            }
        }
        for row in 0..self.row_count() {
            assert!(
                self.matrix[(row, 0)] > 0,
                "tableau denominator is not positive"
            );
            assert_eq!(
                gcd_slice(self.matrix.row(row)),
                1,
                "tableau row is not primitive"
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::int::IntVec;
    use crate::{Context, Space};

    fn int_vec(values: &[i32]) -> IntVec {
        IntVec::from_values(values.iter().copied().map(Integer::from))
    }

    fn line(values: &[i32]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    fn evaluate(line: &[Integer], point: &[Rational]) -> Rational {
        let mut value = Rational::from(&line[0]);
        for (coefficient, coordinate) in line[1..].iter().zip(point) {
            value += Rational::from(coefficient) * coordinate;
        }
        value
    }

    #[test]
    fn inequality_pivots_to_feasible_sample() {
        let mut tableau = Tableau::new(1);
        let lower = line(&[-1, 1]);
        tableau.add_inequality(&lower);
        tableau.assert_feasible_sample();
        assert!(!tableau.is_empty());
        assert_eq!(tableau.sample(), vec![Rational::from((1, 1))]);
        assert!(evaluate(&lower, &tableau.sample()) >= 0);
    }

    #[test]
    fn contradictory_inequalities_are_empty() {
        let mut tableau = Tableau::new(1);
        tableau.add_inequality(&line(&[-1, 1]));
        tableau.add_inequality(&line(&[0, -1]));
        assert!(tableau.is_empty());
    }

    #[test]
    fn bounded_polyhedron_keeps_every_constraint_feasible() {
        let inequalities = [
            line(&[0, 1, 0]),
            line(&[0, 0, 1]),
            line(&[5, -1, -1]),
            line(&[-3, 1, 1]),
        ];
        let mut tableau = Tableau::new(2);
        for inequality in &inequalities {
            tableau.add_inequality(inequality);
        }
        tableau.assert_feasible_sample();
        assert!(!tableau.is_empty());
        let sample = tableau.sample();
        assert!(
            inequalities
                .iter()
                .all(|inequality| evaluate(inequality, &sample) >= 0)
        );
    }

    #[test]
    fn equality_eliminates_a_column_exactly() {
        let mut tableau = Tableau::new(2);
        tableau.add_valid_equality(&line(&[-2, 1, 0]));
        tableau.add_inequality(&line(&[-3, 1, 1]));
        tableau.add_inequality(&line(&[0, 0, -1]));
        assert!(tableau.is_empty());

        let mut feasible = Tableau::new(2);
        feasible.add_valid_equality(&line(&[-2, 1, 0]));
        feasible.add_inequality(&line(&[-3, 1, 1]));
        feasible.add_inequality(&line(&[1, 0, -1]));
        feasible.assert_feasible_sample();
        let sample = feasible.sample();
        assert_eq!(sample[0], 2);
        assert!(evaluate(&line(&[-3, 1, 1]), &sample) >= 0);
        assert!(evaluate(&line(&[1, 0, -1]), &sample) >= 0);
    }

    #[test]
    fn fixed_fraction_is_detected_for_integer_tableau() {
        let mut tableau = Tableau::new(1);
        tableau.add_valid_equality(&line(&[-1, 2]));
        tableau.assert_feasible_sample();
        assert_eq!(tableau.sample(), vec![Rational::from((1, 2))]);
        assert!(!tableau.sample_is_integral());
        assert_eq!(tableau.manifestly_nonintegral_variable(), Some(0));
    }

    #[test]
    fn unrestricted_columns_can_move_negative() {
        let inequalities = [line(&[-2, -1]), line(&[5, 1])];
        let mut tableau = Tableau::new(1);
        for inequality in &inequalities {
            tableau.add_inequality(inequality);
        }
        tableau.assert_feasible_sample();
        let sample = tableau.sample();
        assert!(sample[0] <= -2);
        assert!(sample[0] >= -5);
    }

    #[test]
    fn rational_optimization_detects_optima_and_unboundedness() {
        let inequalities = [line(&[-1, 2]), line(&[5, -1])];
        let mut minimum = Tableau::new(1);
        for inequality in &inequalities {
            minimum.add_inequality(inequality);
        }
        assert_eq!(
            minimum.minimize(&line(&[0, 1])),
            RationalLpResult::Optimal(Rational::from((1, 2)))
        );

        let mut maximum = Tableau::new(1);
        for inequality in &inequalities {
            maximum.add_inequality(inequality);
        }
        assert_eq!(
            maximum.maximize(&line(&[0, 1])),
            RationalLpResult::Optimal(Rational::from((5, 1)))
        );

        let mut unbounded = Tableau::new(1);
        unbounded.add_inequality(&line(&[-1, 1]));
        assert_eq!(
            unbounded.maximize(&line(&[0, 1])),
            RationalLpResult::Unbounded
        );
    }

    #[test]
    fn basic_map_conversion_preserves_normalized_constraints() {
        let context = Context::new();
        let mut map = BasicMapData::universe(Space::set(&context, 0, 2));
        map.add_equality(int_vec(&[-2, 1, 0]));
        map.add_inequality(int_vec(&[-3, 1, 1]));
        map.add_inequality(int_vec(&[1, 0, -1]));
        let tableau = Tableau::from_basic_map(&map);
        tableau.assert_feasible_sample();
        assert!(!tableau.is_empty());
        let sample = tableau.sample();
        assert_eq!(sample[0], 2);
        assert!(evaluate(&line(&[-3, 1, 1]), &sample) >= 0);
        assert!(evaluate(&line(&[1, 0, -1]), &sample) >= 0);
    }
}
