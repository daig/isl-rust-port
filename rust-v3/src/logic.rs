use crate::Context;
use crate::solver::LinearSystem;
use rug::Integer;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum AtomKind {
    NonStrict,
    Strict,
    Divisible(Integer),
    NotDivisible(Integer),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LinearAtom {
    pub(crate) kind: AtomKind,
    pub(crate) row: Vec<Integer>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Conjunction {
    pub(crate) variables: usize,
    pub(crate) atoms: Vec<LinearAtom>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Formula {
    variables: usize,
    integer: bool,
    disjuncts: Vec<Conjunction>,
}

impl Formula {
    pub(crate) fn false_formula(variables: usize, integer: bool) -> Self {
        Self {
            variables,
            integer,
            disjuncts: Vec::new(),
        }
    }

    pub(crate) fn from_linear_system(system: &LinearSystem) -> Self {
        let mut atoms = Vec::with_capacity(
            system.inequalities.len() + system.equalities.len().saturating_mul(2),
        );
        atoms.extend(system.inequalities.iter().cloned().map(|row| LinearAtom {
            kind: AtomKind::NonStrict,
            row,
        }));
        for equality in &system.equalities {
            atoms.push(LinearAtom {
                kind: AtomKind::NonStrict,
                row: equality.clone(),
            });
            atoms.push(LinearAtom {
                kind: AtomKind::NonStrict,
                row: equality.iter().map(|value| -value.clone()).collect(),
            });
        }
        Self {
            variables: system.variables,
            integer: system.integer,
            disjuncts: vec![Conjunction {
                variables: system.variables,
                atoms,
            }],
        }
        .normalized()
    }

    pub(crate) fn from_disjuncts(
        variables: usize,
        integer: bool,
        disjuncts: Vec<Conjunction>,
    ) -> Self {
        assert!(
            disjuncts
                .iter()
                .all(|conjunction| conjunction.variables == variables),
            "formula disjunct width mismatch"
        );
        Self {
            variables,
            integer,
            disjuncts,
        }
        .normalized()
    }

    pub(crate) fn variables(&self) -> usize {
        self.variables
    }

    pub(crate) fn is_integer(&self) -> bool {
        self.integer
    }

    pub(crate) fn into_disjuncts(self) -> Vec<Conjunction> {
        self.disjuncts
    }
    pub(crate) fn into_integer_domain(mut self) -> Self {
        if !self.integer {
            assert!(
                self.disjuncts.iter().all(|conjunction| {
                    conjunction.atoms.iter().all(|atom| {
                        !matches!(
                            atom.kind,
                            AtomKind::Divisible(_) | AtomKind::NotDivisible(_)
                        )
                    })
                }),
                "rational formula unexpectedly contains divisibility"
            );
            self.integer = true;
            self = self.normalized();
        }
        self
    }

    pub(crate) fn or(mut self, other: Self) -> Self {
        self.assert_compatible(&other);
        self.disjuncts.extend(other.disjuncts);
        self.normalized()
    }

    pub(crate) fn and(self, ctx: &Context<'_>, other: Self) -> Self {
        self.assert_compatible(&other);
        let mut disjuncts =
            Vec::with_capacity(self.disjuncts.len().saturating_mul(other.disjuncts.len()));
        for left in self.disjuncts {
            for right in &other.disjuncts {
                // One charge per disjunct pair entering an exact semantic binary test.
                ctx.charge_work();
                let mut atoms = left.atoms.clone();
                atoms.extend(right.atoms.iter().cloned());
                disjuncts.push(Conjunction {
                    variables: self.variables,
                    atoms,
                });
            }
        }
        Self::from_disjuncts(self.variables, self.integer, disjuncts)
    }

    pub(crate) fn negated(self, ctx: &Context<'_>) -> Self {
        ctx.checkpoint();
        let mut result = vec![Conjunction {
            variables: self.variables,
            atoms: Vec::new(),
        }];
        for conjunction in self.disjuncts {
            if conjunction.atoms.is_empty() {
                return Self::false_formula(self.variables, self.integer);
            }
            let alternatives = conjunction
                .atoms
                .into_iter()
                .map(|atom| Conjunction {
                    variables: self.variables,
                    atoms: vec![negate_atom(atom, self.integer)],
                })
                .collect::<Vec<_>>();
            let prefixes = core::mem::take(&mut result);
            result = Vec::with_capacity(prefixes.len().saturating_mul(alternatives.len()));
            for prefix in prefixes {
                for alternative in &alternatives {
                    ctx.charge_work();
                    let mut atoms = prefix.atoms.clone();
                    atoms.extend(alternative.atoms.iter().cloned());
                    result.push(Conjunction {
                        variables: self.variables,
                        atoms,
                    });
                }
            }
            if result.is_empty() {
                break;
            }
        }
        Self::from_disjuncts(self.variables, self.integer, result)
    }

    pub(crate) fn remap(self, destination_variables: usize, mapping: &[usize]) -> Self {
        assert_eq!(
            mapping.len(),
            self.variables,
            "formula mapping arity mismatch"
        );
        assert!(
            mapping
                .iter()
                .all(|destination| *destination < destination_variables),
            "formula mapping destination out of bounds"
        );
        let disjuncts = self
            .disjuncts
            .into_iter()
            .map(|conjunction| Conjunction {
                variables: destination_variables,
                atoms: conjunction
                    .atoms
                    .into_iter()
                    .map(|atom| {
                        let mut row = vec![Integer::from(0); destination_variables + 1];
                        row[0] = atom.row[0].clone();
                        for (source, destination) in mapping.iter().copied().enumerate() {
                            row[1 + destination] += &atom.row[1 + source];
                        }
                        LinearAtom {
                            kind: atom.kind,
                            row,
                        }
                    })
                    .collect(),
            })
            .collect();
        Self::from_disjuncts(destination_variables, self.integer, disjuncts)
    }

    pub(crate) fn project_range(
        mut self,
        ctx: &Context<'_>,
        position: usize,
        count: usize,
    ) -> Self {
        let end = position
            .checked_add(count)
            .expect("formula projection range overflow");
        assert!(
            end <= self.variables,
            "formula projection range out of bounds"
        );
        for variable in (position..end).rev() {
            self = self.eliminate_variable(ctx, variable);
        }
        self
    }

    pub(crate) fn is_feasible(self, ctx: &Context<'_>) -> bool {
        self.disjuncts
            .into_iter()
            .any(|conjunction| conjunction_is_feasible(ctx, conjunction, self.integer))
    }

    fn eliminate_variable(self, ctx: &Context<'_>, variable: usize) -> Self {
        assert!(variable < self.variables, "formula variable out of bounds");
        ctx.checkpoint();
        let mut disjuncts = Vec::new();
        for conjunction in self.disjuncts {
            if self.integer {
                disjuncts.extend(eliminate_integer_variable(ctx, conjunction, variable));
            } else {
                if let Some(conjunction) = eliminate_rational_variable(ctx, conjunction, variable) {
                    disjuncts.push(conjunction);
                }
            }
        }
        Self::from_disjuncts(self.variables - 1, self.integer, disjuncts)
    }

    fn normalized(mut self) -> Self {
        let mut disjuncts = Vec::with_capacity(self.disjuncts.len());
        for conjunction in self.disjuncts {
            if let Some(conjunction) = normalize_conjunction(conjunction, self.integer)
                && !disjuncts.contains(&conjunction)
            {
                disjuncts.push(conjunction);
            }
        }
        self.disjuncts = disjuncts;
        self
    }

    fn assert_compatible(&self, other: &Self) {
        assert_eq!(self.variables, other.variables, "formula arity mismatch");
        assert_eq!(self.integer, other.integer, "formula domain mismatch");
    }
}

fn negate_atom(mut atom: LinearAtom, integer: bool) -> LinearAtom {
    match atom.kind {
        AtomKind::NonStrict if integer => {
            for coefficient in &mut atom.row {
                *coefficient = -coefficient.clone();
            }
            atom.row[0] -= 1;
            atom.kind = AtomKind::NonStrict;
        }
        AtomKind::NonStrict => {
            for coefficient in &mut atom.row {
                *coefficient = -coefficient.clone();
            }
            atom.kind = AtomKind::Strict;
        }
        AtomKind::Strict => {
            for coefficient in &mut atom.row {
                *coefficient = -coefficient.clone();
            }
            atom.kind = AtomKind::NonStrict;
        }
        AtomKind::Divisible(modulus) => atom.kind = AtomKind::NotDivisible(modulus),
        AtomKind::NotDivisible(modulus) => atom.kind = AtomKind::Divisible(modulus),
    }
    atom
}

fn normalize_conjunction(conjunction: Conjunction, integer: bool) -> Option<Conjunction> {
    let mut atoms: Vec<LinearAtom> = Vec::with_capacity(conjunction.atoms.len());
    for mut atom in conjunction.atoms {
        assert_eq!(
            atom.row.len(),
            conjunction.variables + 1,
            "formula atom width mismatch"
        );
        if integer && matches!(atom.kind, AtomKind::Strict) {
            atom.row[0] -= 1;
            atom.kind = AtomKind::NonStrict;
        }
        match &mut atom.kind {
            AtomKind::NonStrict | AtomKind::Strict => {
                let mut divisor = Integer::from(0);
                for value in &atom.row {
                    divisor = integer_gcd(divisor, value.clone());
                    if divisor == 1 {
                        break;
                    }
                }
                if divisor > 1 {
                    for value in &mut atom.row {
                        *value /= &divisor;
                    }
                }
                if atom.row[1..].iter().all(|value| value == &0) {
                    let satisfied = match atom.kind {
                        AtomKind::NonStrict => atom.row[0] >= 0,
                        AtomKind::Strict => atom.row[0] > 0,
                        AtomKind::Divisible(_) | AtomKind::NotDivisible(_) => unreachable!(),
                    };
                    if !satisfied {
                        return None;
                    }
                    continue;
                }
            }
            AtomKind::Divisible(modulus) | AtomKind::NotDivisible(modulus) => {
                assert_ne!(modulus, &0, "formula divisibility modulus must be nonzero");
                modulus.abs_mut();
                let mut divisor = modulus.clone();
                for value in &atom.row {
                    divisor = integer_gcd(divisor, value.clone());
                    if divisor == 1 {
                        break;
                    }
                }
                if divisor > 1 {
                    *modulus /= &divisor;
                    for value in &mut atom.row {
                        *value /= &divisor;
                    }
                }
                if modulus == &1 {
                    if matches!(atom.kind, AtomKind::NotDivisible(_)) {
                        return None;
                    }
                    continue;
                }
                if atom.row[1..].iter().all(|value| value == &0) {
                    let divisible = Integer::from(&atom.row[0] % &*modulus) == 0;
                    let satisfied = match atom.kind {
                        AtomKind::Divisible(_) => divisible,
                        AtomKind::NotDivisible(_) => !divisible,
                        AtomKind::NonStrict | AtomKind::Strict => unreachable!(),
                    };
                    if !satisfied {
                        return None;
                    }
                    continue;
                }
            }
        }
        if atoms
            .iter()
            .any(|existing| atoms_are_negations(existing, &atom, integer))
        {
            return None;
        }
        if !atoms.contains(&atom) {
            atoms.push(atom);
        }
    }
    Some(Conjunction {
        variables: conjunction.variables,
        atoms,
    })
}

fn atoms_are_negations(left: &LinearAtom, right: &LinearAtom, integer: bool) -> bool {
    match (&left.kind, &right.kind) {
        (AtomKind::Divisible(left_modulus), AtomKind::NotDivisible(right_modulus))
        | (AtomKind::NotDivisible(left_modulus), AtomKind::Divisible(right_modulus)) => {
            left_modulus == right_modulus && left.row == right.row
        }
        _ if integer => false,
        (AtomKind::NonStrict, AtomKind::Strict) | (AtomKind::Strict, AtomKind::NonStrict) => left
            .row
            .iter()
            .zip(&right.row)
            .all(|(left, right)| left == &(-right.clone())),
        _ => false,
    }
}

fn eliminate_rational_variable(
    ctx: &Context<'_>,
    conjunction: Conjunction,
    variable: usize,
) -> Option<Conjunction> {
    let conjunction = normalize_conjunction(conjunction, false)?;
    let mut positive = Vec::new();
    let mut negative = Vec::new();
    let mut atoms = Vec::new();
    for atom in conjunction.atoms {
        assert!(
            matches!(atom.kind, AtomKind::NonStrict | AtomKind::Strict),
            "rational formula cannot contain divisibility"
        );
        match atom.row[1 + variable].cmp0() {
            core::cmp::Ordering::Greater => positive.push(atom),
            core::cmp::Ordering::Less => negative.push(atom),
            core::cmp::Ordering::Equal => atoms.push(LinearAtom {
                kind: atom.kind,
                row: row_without_variable(&atom.row, variable),
            }),
        }
    }
    for lower in &positive {
        for upper in &negative {
            // One charge per generated Fourier-Motzkin inequality pair.
            ctx.charge_work();
            let lower_factor = -upper.row[1 + variable].clone();
            let upper_factor = lower.row[1 + variable].clone();
            let row = lower
                .row
                .iter()
                .zip(&upper.row)
                .map(|(left, right)| {
                    Integer::from(left * &lower_factor) + Integer::from(right * &upper_factor)
                })
                .collect::<Vec<_>>();
            atoms.push(LinearAtom {
                kind: if matches!(lower.kind, AtomKind::Strict)
                    || matches!(upper.kind, AtomKind::Strict)
                {
                    AtomKind::Strict
                } else {
                    AtomKind::NonStrict
                },
                row: row_without_variable(&row, variable),
            });
        }
    }
    normalize_conjunction(
        Conjunction {
            variables: conjunction.variables - 1,
            atoms,
        },
        false,
    )
}

fn conjunction_is_feasible(ctx: &Context<'_>, conjunction: Conjunction, integer: bool) -> bool {
    let Some(conjunction) = normalize_conjunction(conjunction, integer) else {
        return false;
    };
    if integer {
        let relaxation = crate::solver::LinearSystem {
            variables: conjunction.variables,
            inequalities: conjunction
                .atoms
                .iter()
                .filter(|atom| matches!(atom.kind, AtomKind::NonStrict))
                .map(|atom| atom.row.clone())
                .collect(),
            equalities: Vec::new(),
            integer: false,
        };
        let Some(sample) = relaxation.feasible_sample(ctx) else {
            return false;
        };
        if let Some(sample) = sample
            .iter()
            .map(crate::solver::rational_integer)
            .collect::<Option<Vec<_>>>()
            && integer_assignment_satisfies(&conjunction, &sample)
        {
            return true;
        }
    }
    if conjunction.variables == 0 {
        return true;
    }
    let variable = choose_conjunction_variable(&conjunction);
    if integer {
        integer_conjunction_is_feasible(ctx, conjunction, variable)
    } else {
        eliminate_rational_variable(ctx, conjunction, variable)
            .is_some_and(|reduced| conjunction_is_feasible(ctx, reduced, false))
    }
}

fn integer_assignment_satisfies(conjunction: &Conjunction, sample: &[Integer]) -> bool {
    conjunction.atoms.iter().all(|atom| {
        let value = atom.row[1..]
            .iter()
            .zip(sample)
            .fold(atom.row[0].clone(), |sum, (coefficient, value)| {
                sum + Integer::from(coefficient * value)
            });
        match &atom.kind {
            AtomKind::NonStrict => value >= 0,
            AtomKind::Divisible(modulus) => Integer::from(value % modulus) == 0,
            AtomKind::NotDivisible(modulus) => Integer::from(value % modulus) != 0,
            AtomKind::Strict => unreachable!("integer strict atom was normalized"),
        }
    })
}

fn choose_conjunction_variable(conjunction: &Conjunction) -> usize {
    (0..conjunction.variables)
        .min_by_key(|variable| {
            let mut lcm = Integer::from(1);
            let mut occurrences = 0_usize;
            for atom in &conjunction.atoms {
                let coefficient = &atom.row[1 + variable];
                if coefficient != &0 {
                    lcm = integer_lcm(lcm, coefficient.clone());
                    occurrences += 1;
                }
            }
            (lcm.significant_bits(), occurrences, *variable)
        })
        .expect("nonzero-arity conjunction has a variable")
}

fn integer_conjunction_is_feasible(
    ctx: &Context<'_>,
    conjunction: Conjunction,
    variable: usize,
) -> bool {
    let (scaled, _) = scale_integer_conjunction(conjunction, variable);
    let period = integer_period(&scaled, variable);
    let lower_bounds = scaled
        .atoms
        .iter()
        .filter(|atom| matches!(atom.kind, AtomKind::NonStrict) && atom.row[1 + variable] > 0)
        .map(|atom| {
            row_without_variable(&atom.row, variable)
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
            let mut replacement = vec![Integer::from(0); scaled.variables];
            replacement[0] = residue.clone();
            let mut atoms = Vec::new();
            for atom in &scaled.atoms {
                match atom.kind {
                    AtomKind::NonStrict if atom.row[1 + variable] == 0 => {
                        atoms.push(LinearAtom {
                            kind: AtomKind::NonStrict,
                            row: row_without_variable(&atom.row, variable),
                        });
                    }
                    AtomKind::NonStrict => {
                        debug_assert!(atom.row[1 + variable] < 0);
                    }
                    AtomKind::Divisible(_) | AtomKind::NotDivisible(_) => {
                        atoms.push(LinearAtom {
                            kind: atom.kind.clone(),
                            row: substitute_row(&atom.row, variable, &replacement),
                        });
                    }
                    AtomKind::Strict => unreachable!("integer strict atom was normalized"),
                }
            }
            if conjunction_is_feasible(
                ctx,
                Conjunction {
                    variables: scaled.variables - 1,
                    atoms,
                },
                true,
            ) {
                return true;
            }
            residue += 1;
        }
        return false;
    }

    for lower in lower_bounds {
        let mut offset = Integer::from(0);
        while offset < period {
            // One charge per Cooper lower-bound/search branch.
            ctx.charge_work();
            let mut replacement = lower.clone();
            replacement[0] += &offset;
            let atoms = scaled
                .atoms
                .iter()
                .map(|atom| LinearAtom {
                    kind: atom.kind.clone(),
                    row: substitute_row(&atom.row, variable, &replacement),
                })
                .collect();
            if conjunction_is_feasible(
                ctx,
                Conjunction {
                    variables: scaled.variables - 1,
                    atoms,
                },
                true,
            ) {
                return true;
            }
            offset += 1;
        }
    }
    false
}

fn eliminate_integer_variable(
    ctx: &Context<'_>,
    conjunction: Conjunction,
    variable: usize,
) -> Vec<Conjunction> {
    let Some(conjunction) = normalize_conjunction(conjunction, true) else {
        return Vec::new();
    };
    let (scaled, scale) = scale_integer_conjunction(conjunction, variable);
    let period = integer_period(&scaled, variable);
    let lower_bounds = scaled
        .atoms
        .iter()
        .filter(|atom| matches!(atom.kind, AtomKind::NonStrict) && atom.row[1 + variable] > 0)
        .map(|atom| {
            row_without_variable(&atom.row, variable)
                .into_iter()
                .map(|value| -value)
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut result = Vec::new();

    if lower_bounds.is_empty() {
        let mut residue = Integer::from(0);
        while residue < period {
            // One charge per Cooper residue/search branch.
            ctx.charge_work();
            let mut replacement = vec![Integer::from(0); scaled.variables];
            replacement[0] = residue.clone();
            let mut atoms = Vec::new();
            for atom in &scaled.atoms {
                match atom.kind {
                    AtomKind::NonStrict => {
                        if atom.row[1 + variable] == 0 {
                            atoms.push(LinearAtom {
                                kind: AtomKind::NonStrict,
                                row: row_without_variable(&atom.row, variable),
                            });
                        } else {
                            assert!(
                                atom.row[1 + variable] < 0,
                                "negative-infinity branch cannot retain a lower bound"
                            );
                        }
                    }
                    AtomKind::Divisible(_) | AtomKind::NotDivisible(_) => atoms.push(LinearAtom {
                        kind: atom.kind.clone(),
                        row: substitute_row(&atom.row, variable, &replacement),
                    }),
                    AtomKind::Strict => unreachable!("integer strict atom was normalized"),
                }
            }
            if let Some(conjunction) = normalize_conjunction(
                Conjunction {
                    variables: scaled.variables - 1,
                    atoms,
                },
                true,
            ) && !result.contains(&conjunction)
            {
                result.push(conjunction);
            }
            residue += 1;
        }
        return result;
    }

    for lower in lower_bounds {
        let mut offset = Integer::from(0);
        while offset < period {
            // One charge per Cooper lower-bound/search branch.
            ctx.charge_work();
            let mut replacement = lower.clone();
            replacement[0] += &offset;
            let atoms = scaled
                .atoms
                .iter()
                .map(|atom| LinearAtom {
                    kind: atom.kind.clone(),
                    row: substitute_row(&atom.row, variable, &replacement),
                })
                .collect();
            if let Some(conjunction) = normalize_conjunction(
                Conjunction {
                    variables: scaled.variables - 1,
                    atoms,
                },
                true,
            ) && !result.contains(&conjunction)
            {
                result.push(conjunction);
            }
            offset += 1;
        }
    }
    let _ = scale;
    result
}

fn scale_integer_conjunction(conjunction: Conjunction, variable: usize) -> (Conjunction, Integer) {
    let mut scale = Integer::from(1);
    for atom in &conjunction.atoms {
        let coefficient = &atom.row[1 + variable];
        if coefficient != &0 {
            scale = integer_lcm(scale, coefficient.clone());
        }
    }
    if scale == 0 {
        scale = Integer::from(1);
    }
    let mut atoms = conjunction
        .atoms
        .into_iter()
        .map(|mut atom| {
            let column = 1 + variable;
            let coefficient = atom.row[column].clone();
            if coefficient == 0 {
                return atom;
            }
            let mut magnitude = coefficient.clone();
            magnitude.abs_mut();
            let factor = Integer::from(&scale / magnitude);
            for (position, value) in atom.row.iter_mut().enumerate() {
                if position != column {
                    *value *= &factor;
                }
            }
            atom.row[column] = Integer::from(if coefficient > 0 { 1 } else { -1 });
            match &mut atom.kind {
                AtomKind::Divisible(modulus) | AtomKind::NotDivisible(modulus) => {
                    *modulus *= factor;
                }
                AtomKind::NonStrict => {}
                AtomKind::Strict => unreachable!("integer strict atom was normalized"),
            }
            atom
        })
        .collect::<Vec<_>>();
    if scale > 1 {
        let mut row = vec![Integer::from(0); conjunction.variables + 1];
        row[1 + variable] = Integer::from(1);
        atoms.push(LinearAtom {
            kind: AtomKind::Divisible(scale.clone()),
            row,
        });
    }
    (
        Conjunction {
            variables: conjunction.variables,
            atoms,
        },
        scale,
    )
}

fn integer_period(conjunction: &Conjunction, variable: usize) -> Integer {
    conjunction
        .atoms
        .iter()
        .filter_map(|atom| match &atom.kind {
            AtomKind::Divisible(modulus) | AtomKind::NotDivisible(modulus)
                if atom.row[1 + variable] != 0 =>
            {
                Some(modulus.clone())
            }
            _ => None,
        })
        .fold(Integer::from(1), integer_lcm)
}

fn substitute_row(row: &[Integer], variable: usize, replacement: &[Integer]) -> Vec<Integer> {
    assert_eq!(
        replacement.len(),
        row.len() - 1,
        "formula substitution width mismatch"
    );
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

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(kind: AtomKind, row: &[i64]) -> LinearAtom {
        LinearAtom {
            kind,
            row: row.iter().copied().map(Integer::from).collect(),
        }
    }

    #[test]
    fn cooper_elimination_proves_an_unbounded_fractional_strip_integer_empty() {
        Context::with(|ctx| {
            let formula = Formula::from_disjuncts(
                2,
                true,
                vec![Conjunction {
                    variables: 2,
                    atoms: vec![
                        atom(AtomKind::NonStrict, &[-1, 3, -3]),
                        atom(AtomKind::NonStrict, &[2, -3, 3]),
                    ],
                }],
            );
            assert!(!formula.is_feasible(&ctx));
        });
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn exact_feasibility_respects_the_lexical_work_budget() {
        use crate::WorkBudget;

        Context::with(|ctx| {
            let formula = Formula::from_disjuncts(
                2,
                true,
                vec![Conjunction {
                    variables: 2,
                    atoms: vec![
                        atom(AtomKind::NonStrict, &[-1, 3, -3]),
                        atom(AtomKind::NonStrict, &[2, -3, 3]),
                    ],
                }],
            );
            let error = ctx
                .with_work_budget(WorkBudget::new(0), |_| formula.is_feasible(&ctx))
                .unwrap_err();
            assert_eq!((error.limit(), error.consumed()), (0, 1));
        });
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn formula_negation_charges_before_expanding_dnf() {
        use crate::WorkBudget;

        Context::with(|ctx| {
            let formula = Formula::from_disjuncts(
                1,
                true,
                vec![Conjunction {
                    variables: 1,
                    atoms: vec![
                        atom(AtomKind::NonStrict, &[0, 1]),
                        atom(AtomKind::NonStrict, &[1, -1]),
                    ],
                }],
            );
            let error = ctx
                .with_work_budget(WorkBudget::new(0), |_| formula.negated(&ctx))
                .unwrap_err();
            assert_eq!((error.limit(), error.consumed()), (0, 1));
        });
    }

    #[test]
    fn integer_projection_and_formula_negation_preserve_congruences() {
        Context::with(|ctx| {
            let even = Formula::from_disjuncts(
                1,
                true,
                vec![Conjunction {
                    variables: 1,
                    atoms: vec![atom(AtomKind::Divisible(Integer::from(2)), &[0, 1])],
                }],
            );
            let odd = even.clone().negated(&ctx);
            assert!(!even.clone().and(&ctx, odd.clone()).is_feasible(&ctx));
            assert!(odd.is_feasible(&ctx));
        });
    }

    #[test]
    fn rational_strict_complement_is_exact() {
        Context::with(|ctx| {
            let nonnegative = Formula::from_disjuncts(
                1,
                false,
                vec![Conjunction {
                    variables: 1,
                    atoms: vec![atom(AtomKind::NonStrict, &[0, 1])],
                }],
            );
            let negative = nonnegative.clone().negated(&ctx);
            assert!(!nonnegative.and(&ctx, negative.clone()).is_feasible(&ctx));
            assert!(negative.is_feasible(&ctx));
        });
    }
    #[test]
    fn exact_integer_feasibility_matches_bounded_exhaustive_search() {
        Context::with(|ctx| {
            let mut state = 0x9e37_79b9_7f4a_7c15_u64;
            let mut next_small = || {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                i64::try_from((state >> 32) % 7).expect("sample fits i64") - 3
            };
            for case in 0..128 {
                let mut specifications = vec![
                    (0_u8, [3_i64, 1, 0]),
                    (0, [3, -1, 0]),
                    (0, [3, 0, 1]),
                    (0, [3, 0, -1]),
                ];
                for _ in 0..5 {
                    let tag =
                        u8::try_from(next_small().unsigned_abs()).expect("sample fits u8") % 3;
                    specifications.push((tag, [next_small(), next_small(), next_small()]));
                }
                let expected = (-3_i64..=3).any(|x| {
                    (-3_i64..=3).any(|y| {
                        specifications.iter().all(|(tag, row)| {
                            let value = row[0] + row[1] * x + row[2] * y;
                            match tag {
                                0 => value >= 0,
                                1 => value % 2 == 0,
                                2 => value % 2 != 0,
                                _ => unreachable!(),
                            }
                        })
                    })
                });
                let atoms = specifications
                    .iter()
                    .map(|(tag, row)| {
                        let kind = match tag {
                            0 => AtomKind::NonStrict,
                            1 => AtomKind::Divisible(Integer::from(2)),
                            2 => AtomKind::NotDivisible(Integer::from(2)),
                            _ => unreachable!(),
                        };
                        atom(kind, row)
                    })
                    .collect();
                let formula = Formula::from_disjuncts(
                    2,
                    true,
                    vec![Conjunction {
                        variables: 2,
                        atoms,
                    }],
                );
                assert_eq!(
                    formula.is_feasible(&ctx),
                    expected,
                    "bounded integer feasibility mismatch in generated case {case}: {specifications:?}"
                );
            }
        });
    }
}
