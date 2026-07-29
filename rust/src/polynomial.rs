use crate::aff::{
    NativeAff, aff_from_native, canonicalize_aff_piece, compile_aff_expression,
    input_formula_to_set, lifted_context_affine_hull,
};
use crate::basic_map::BasicMapData;
use crate::ctx::{Context, Parse, ParseError};
use crate::formula::{
    ParsedExpr, ParsedFormula, ParsedPiece, ParsedTuple, ParsedTupleElement,
    parse_polynomial_document,
};
use crate::int::{IntMatrix, eliminate_seq, last_non_zero, negate_seq, normalize_division_row};
use crate::native_relation::RelationData;
use crate::relation::{SetCore, TupleShape, align_params, format_set, input_var, set_space};
use crate::space::SetDim;
use crate::tuple::{Dyn, TupleSpec};
use crate::{LocalSpace, Point, Set, Space, SpaceDim, SpaceTuple, UnionSet, Val};
use rug::{Integer, Rational};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Mul, Neg, RangeBounds, Sub};
use std::rc::Rc;

/// Recursive exact polynomial used by `isl_qpolynomial`.
///
/// This is the native counterpart of `isl_poly_cst`/`isl_poly_rec` in
/// `isl_polynomial_private.h`: constants carry an exact numerator and
/// denominator (including the canonical `±1/0` and `0/0` special values);
/// recursive nodes store coefficients in ascending powers of `var`.
#[derive(Clone, Debug, PartialEq, Eq)]
enum NativePoly {
    Constant {
        numerator: Integer,
        denominator: Integer,
    },
    Recursive {
        var: usize,
        coefficients: Vec<NativePoly>,
    },
}

impl NativePoly {
    fn rational(value: Rational) -> Self {
        Self::constant(value.numer().clone(), value.denom().clone())
    }

    fn integer(value: impl Into<Integer>) -> Self {
        Self::constant(value.into(), Integer::from(1))
    }

    fn constant(mut numerator: Integer, mut denominator: Integer) -> Self {
        if denominator == 0 {
            numerator = Integer::from(match numerator.cmp0() {
                std::cmp::Ordering::Less => -1,
                std::cmp::Ordering::Equal => 0,
                std::cmp::Ordering::Greater => 1,
            });
        } else {
            if denominator < 0 {
                numerator = -numerator;
                denominator = -denominator;
            }
            let gcd = numerator.clone().gcd(&denominator);
            if gcd != 0 && gcd != 1 {
                numerator /= &gcd;
                denominator /= gcd;
            }
        }
        Self::Constant {
            numerator,
            denominator,
        }
    }

    fn nan() -> Self {
        Self::constant(Integer::from(0), Integer::from(0))
    }

    fn infinity(negative: bool) -> Self {
        Self::constant(
            Integer::from(if negative { -1 } else { 1 }),
            Integer::from(0),
        )
    }

    fn variable(var: usize) -> Self {
        Self::recursive(var, vec![Self::integer(0), Self::integer(1)])
    }

    fn recursive(var: usize, mut coefficients: Vec<Self>) -> Self {
        while coefficients.len() > 1 && coefficients.last().is_some_and(Self::is_zero) {
            coefficients.pop();
        }
        if coefficients.len() <= 1 {
            coefficients.pop().unwrap_or_else(|| Self::integer(0))
        } else {
            Self::Recursive { var, coefficients }
        }
    }

    fn is_zero(&self) -> bool {
        matches!(
            self,
            Self::Constant {
                numerator,
                denominator
            } if numerator == &0 && denominator != &0
        )
    }

    fn as_constant(&self) -> Option<(&Integer, &Integer)> {
        match self {
            Self::Constant {
                numerator,
                denominator,
            } => Some((numerator, denominator)),
            Self::Recursive { .. } => None,
        }
    }

    fn affine_coefficients(&self, variable_count: usize) -> Option<Vec<Rational>> {
        match self {
            Self::Constant {
                numerator,
                denominator,
            } => {
                if denominator == &0 {
                    return None;
                }
                let mut result = vec![Rational::from(0); 1 + variable_count];
                result[0] = Rational::from((numerator.clone(), denominator.clone()));
                Some(result)
            }
            Self::Recursive { var, coefficients } => {
                if *var >= variable_count
                    || coefficients
                        .iter()
                        .skip(2)
                        .any(|coefficient| !coefficient.is_zero())
                {
                    return None;
                }
                let mut result = coefficients.first().map_or_else(
                    || Some(vec![Rational::from(0); 1 + variable_count]),
                    |coefficient| coefficient.affine_coefficients(variable_count),
                )?;
                if let Some(linear) = coefficients.get(1) {
                    let (numerator, denominator) = linear.as_constant()?;
                    if denominator == &0 {
                        return None;
                    }
                    result[1 + *var] += Rational::from((numerator.clone(), denominator.clone()));
                }
                Some(result)
            }
        }
    }

    fn is_nan(&self) -> bool {
        match self {
            Self::Constant {
                numerator,
                denominator,
            } => numerator == &0 && denominator == &0,
            Self::Recursive { coefficients, .. } => coefficients.iter().any(Self::is_nan),
        }
    }

    fn is_infinity(&self) -> bool {
        matches!(
            self,
            Self::Constant {
                numerator,
                denominator
            } if numerator > &0 && denominator == &0
        )
    }

    fn is_neg_infinity(&self) -> bool {
        matches!(
            self,
            Self::Constant {
                numerator,
                denominator
            } if numerator < &0 && denominator == &0
        )
    }

    fn signum(&self) -> Option<i32> {
        let (numerator, _) = self.as_constant()?;
        Some(match numerator.cmp0() {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        })
    }

    fn neg(self) -> Self {
        match self {
            Self::Constant {
                numerator,
                denominator,
            } => Self::constant(-numerator, denominator),
            Self::Recursive { var, coefficients } => {
                Self::recursive(var, coefficients.into_iter().map(Self::neg).collect())
            }
        }
    }

    fn add(self, other: Self) -> Self {
        match (self, other) {
            (
                Self::Constant {
                    numerator: left_n,
                    denominator: left_d,
                },
                Self::Constant {
                    numerator: right_n,
                    denominator: right_d,
                },
            ) => {
                if left_d == 0 || right_d == 0 {
                    if left_n == 0
                        || right_n == 0
                        || (left_d == 0 && right_d == 0 && left_n.cmp0() != right_n.cmp0())
                    {
                        Self::nan()
                    } else if left_d == 0 {
                        Self::constant(left_n, left_d)
                    } else {
                        Self::constant(right_n, right_d)
                    }
                } else {
                    Self::constant(left_n * &right_d + right_n * &left_d, left_d * right_d)
                }
            }
            (
                Self::Recursive {
                    var,
                    mut coefficients,
                },
                constant @ Self::Constant { .. },
            ) => {
                coefficients[0] = coefficients[0].clone().add(constant);
                Self::recursive(var, coefficients)
            }
            (constant @ Self::Constant { .. }, recursive @ Self::Recursive { .. }) => {
                recursive.add(constant)
            }
            (
                Self::Recursive {
                    var: left_var,
                    mut coefficients,
                },
                Self::Recursive {
                    var: right_var,
                    coefficients: right,
                },
            ) => match left_var.cmp(&right_var) {
                std::cmp::Ordering::Equal => {
                    coefficients
                        .resize_with(coefficients.len().max(right.len()), || Self::integer(0));
                    for (position, coefficient) in right.into_iter().enumerate() {
                        coefficients[position] = coefficients[position].clone().add(coefficient);
                    }
                    Self::recursive(left_var, coefficients)
                }
                std::cmp::Ordering::Greater => {
                    coefficients[0] = coefficients[0].clone().add(Self::Recursive {
                        var: right_var,
                        coefficients: right,
                    });
                    Self::recursive(left_var, coefficients)
                }
                std::cmp::Ordering::Less => {
                    let left = Self::Recursive {
                        var: left_var,
                        coefficients,
                    };
                    let mut right = right;
                    right[0] = right[0].clone().add(left);
                    Self::recursive(right_var, right)
                }
            },
        }
    }

    fn sub(self, other: Self) -> Self {
        self.add(other.neg())
    }

    fn mul(self, other: Self) -> Self {
        if self.is_nan() || other.is_nan() {
            return Self::nan();
        }
        match (self, other) {
            (
                Self::Constant {
                    numerator: left_n,
                    denominator: left_d,
                },
                Self::Constant {
                    numerator: right_n,
                    denominator: right_d,
                },
            ) => {
                if (left_d == 0 && right_n == 0) || (right_d == 0 && left_n == 0) {
                    Self::nan()
                } else {
                    Self::constant(left_n * right_n, left_d * right_d)
                }
            }
            (Self::Recursive { var, coefficients }, constant @ Self::Constant { .. }) => {
                Self::recursive(
                    var,
                    coefficients
                        .into_iter()
                        .map(|coefficient| coefficient.mul(constant.clone()))
                        .collect(),
                )
            }
            (constant @ Self::Constant { .. }, recursive @ Self::Recursive { .. }) => {
                recursive.mul(constant)
            }
            (
                Self::Recursive {
                    var: left_var,
                    coefficients: left,
                },
                Self::Recursive {
                    var: right_var,
                    coefficients: right,
                },
            ) => match left_var.cmp(&right_var) {
                std::cmp::Ordering::Equal => {
                    let mut product = vec![Self::integer(0); left.len() + right.len() - 1];
                    for (left_power, left_coefficient) in left.into_iter().enumerate() {
                        for (right_power, right_coefficient) in right.iter().cloned().enumerate() {
                            let position = left_power + right_power;
                            product[position] = product[position]
                                .clone()
                                .add(left_coefficient.clone().mul(right_coefficient));
                        }
                    }
                    Self::recursive(left_var, product)
                }
                std::cmp::Ordering::Greater => {
                    let right = Self::Recursive {
                        var: right_var,
                        coefficients: right,
                    };
                    Self::recursive(
                        left_var,
                        left.into_iter()
                            .map(|coefficient| coefficient.mul(right.clone()))
                            .collect(),
                    )
                }
                std::cmp::Ordering::Less => {
                    let left = Self::Recursive {
                        var: left_var,
                        coefficients: left,
                    };
                    Self::recursive(
                        right_var,
                        right
                            .into_iter()
                            .map(|coefficient| coefficient.mul(left.clone()))
                            .collect(),
                    )
                }
            },
        }
    }

    fn pow(&self, mut exponent: u32) -> Self {
        let mut base = self.clone();
        let mut result = Self::integer(1);
        while exponent != 0 {
            if exponent & 1 != 0 {
                result = result.mul(base.clone());
            }
            exponent >>= 1;
            if exponent != 0 {
                base = base.clone().mul(base);
            }
        }
        result
    }

    fn involves(&self, variable: usize) -> bool {
        match self {
            Self::Constant { .. } => false,
            Self::Recursive { var, coefficients } => {
                (*var == variable && coefficients.iter().skip(1).any(|value| !value.is_zero()))
                    || coefficients.iter().any(|value| value.involves(variable))
            }
        }
    }

    fn remap_vars(&self, mapping: &[usize]) -> Self {
        match self {
            Self::Constant { .. } => self.clone(),
            Self::Recursive { var, coefficients } => {
                let variable = Self::variable(mapping[*var]);
                coefficients.iter().enumerate().fold(
                    Self::integer(0),
                    |result, (power, coefficient)| {
                        result.add(
                            coefficient
                                .remap_vars(mapping)
                                .mul(variable.pow(power as u32)),
                        )
                    },
                )
            }
        }
    }

    fn substitute(&self, variable: usize, replacement: &Self) -> Self {
        match self {
            Self::Constant { .. } => self.clone(),
            Self::Recursive { var, coefficients } if *var == variable => coefficients
                .iter()
                .rev()
                .fold(Self::integer(0), |value, coefficient| {
                    value
                        .mul(replacement.clone())
                        .add(coefficient.substitute(variable, replacement))
                }),
            Self::Recursive { var, coefficients } => Self::recursive(
                *var,
                coefficients
                    .iter()
                    .map(|coefficient| coefficient.substitute(variable, replacement))
                    .collect(),
            ),
        }
    }

    fn substitute_many(&self, first: usize, replacements: &[Self]) -> Self {
        match self {
            Self::Constant { .. } => self.clone(),
            Self::Recursive { var, coefficients } => {
                let variable = if *var >= first && *var - first < replacements.len() {
                    replacements[*var - first].clone()
                } else {
                    Self::variable(*var)
                };
                coefficients.iter().enumerate().fold(
                    Self::integer(0),
                    |result, (power, coefficient)| {
                        result.add(
                            coefficient
                                .substitute_many(first, replacements)
                                .mul(variable.clone().pow(power as u32)),
                        )
                    },
                )
            }
        }
    }

    fn evaluate(&self, values: &[Rational]) -> Self {
        match self {
            Self::Constant { .. } => self.clone(),
            Self::Recursive { var, coefficients } => {
                let value = Self::rational(values[*var].clone());
                coefficients
                    .iter()
                    .rev()
                    .fold(Self::integer(0), |result, coefficient| {
                        result.mul(value.clone()).add(coefficient.evaluate(values))
                    })
            }
        }
    }

    fn to_expr(&self, variables: &[ParsedExpr]) -> ParsedExpr {
        match self {
            Self::Constant {
                numerator,
                denominator,
            } if denominator == &0 => {
                if numerator > &0 {
                    ParsedExpr::ExactDiv(
                        Box::new(ParsedExpr::integer(1)),
                        Box::new(ParsedExpr::integer(0)),
                    )
                } else if numerator < &0 {
                    ParsedExpr::ExactDiv(
                        Box::new(ParsedExpr::integer(-1)),
                        Box::new(ParsedExpr::integer(0)),
                    )
                } else {
                    ParsedExpr::NaN
                }
            }
            Self::Constant {
                numerator,
                denominator,
            } => ParsedExpr::ExactDiv(
                Box::new(ParsedExpr::integer(numerator.clone())),
                Box::new(ParsedExpr::integer(denominator.clone())),
            )
            .simplify(),
            Self::Recursive { var, coefficients } => coefficients.iter().enumerate().fold(
                ParsedExpr::integer(0),
                |result, (power, coefficient)| {
                    let factor = (0..power).fold(ParsedExpr::integer(1), |factor, _| {
                        ParsedExpr::Mul(Box::new(factor), Box::new(variables[*var].clone()))
                            .simplify()
                    });
                    ParsedExpr::Add(
                        Box::new(result),
                        Box::new(ParsedExpr::Mul(
                            Box::new(coefficient.to_expr(variables)),
                            Box::new(factor),
                        )),
                    )
                    .simplify()
                },
            ),
        }
    }

    /// Enumerate the nonzero finite terms in the same recursive order as
    /// `isl_poly_foreach_term`.
    fn collect_terms(&self, exponents: &mut [u32], terms: &mut Vec<(Rational, Vec<u32>)>) {
        match self {
            Self::Constant {
                numerator,
                denominator,
            } => {
                assert_ne!(
                    denominator, &0,
                    "cannot enumerate terms of a NaN or infinite quasipolynomial"
                );
                if numerator != &0 {
                    terms.push((
                        Rational::from((numerator.clone(), denominator.clone())),
                        exponents.to_vec(),
                    ));
                }
            }
            Self::Recursive { var, coefficients } => {
                assert!(
                    *var < exponents.len(),
                    "quasipolynomial variable is outside its local space"
                );
                let previous = exponents[*var];
                for (power, coefficient) in coefficients.iter().enumerate() {
                    exponents[*var] =
                        u32::try_from(power).expect("quasipolynomial exponent exceeds u32");
                    coefficient.collect_terms(exponents, terms);
                }
                exponents[*var] = previous;
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct NativeQPolynomial {
    local_space: LocalSpace,
    poly: NativePoly,
}

impl NativeQPolynomial {
    fn from_aff(aff: NativeAff) -> Self {
        let denominator = aff.coefficients[0].clone();
        let mut poly = NativePoly::constant(aff.coefficients[1].clone(), denominator.clone());
        for (variable, coefficient) in aff.coefficients[2..].iter().cloned().enumerate() {
            if coefficient != 0 {
                poly = poly.add(
                    NativePoly::variable(variable)
                        .mul(NativePoly::constant(coefficient, denominator.clone())),
                );
            }
        }
        Self {
            local_space: aff.local_space,
            poly,
        }
    }

    fn as_affine(&self) -> Option<NativeAff> {
        let variable_count = self.local_space.space().total_dim() + self.local_space.n_div();
        let coefficients = self.poly.affine_coefficients(variable_count)?;
        let mut denominator = Integer::from(1);
        for coefficient in &coefficients {
            denominator.lcm_mut(coefficient.denom());
        }
        let mut native = Vec::with_capacity(2 + variable_count);
        native.push(denominator.clone());
        native.extend(coefficients.into_iter().map(|coefficient| {
            coefficient.numer().clone() * (denominator.clone() / coefficient.denom())
        }));
        Some(
            NativeAff {
                local_space: self.local_space.clone(),
                coefficients: native,
            }
            .normalize(),
        )
    }

    fn constant(local_space: LocalSpace, value: NativePoly) -> Self {
        Self {
            local_space,
            poly: value,
        }
    }

    fn align(self, other: Self) -> (LocalSpace, NativePoly, NativePoly) {
        let visible = self.local_space.space().total_dim();
        let left_divisions = self.local_space.n_div();
        let right_divisions = other.local_space.n_div();
        let (local_space, left_div_map, right_div_map) =
            self.local_space.merge_divs(other.local_space);
        let mut left_map = (0..visible).collect::<Vec<_>>();
        left_map.extend(left_div_map.into_iter().map(|position| visible + position));
        let mut right_map = (0..visible).collect::<Vec<_>>();
        right_map.extend(right_div_map.into_iter().map(|position| visible + position));
        debug_assert_eq!(left_map.len(), visible + left_divisions);
        debug_assert_eq!(right_map.len(), visible + right_divisions);
        (
            local_space,
            self.poly.remap_vars(&left_map),
            other.poly.remap_vars(&right_map),
        )
    }

    fn add(self, other: Self) -> Self {
        let (local_space, left, right) = self.align(other);
        Self {
            local_space,
            poly: left.add(right),
        }
    }

    fn sub(self, other: Self) -> Self {
        let (local_space, left, right) = self.align(other);
        Self {
            local_space,
            poly: left.sub(right),
        }
    }

    fn mul(self, other: Self) -> Self {
        let (local_space, left, right) = self.align(other);
        Self {
            local_space,
            poly: left.mul(right),
        }
    }

    fn neg(mut self) -> Self {
        self.poly = self.poly.neg();
        self
    }

    fn pow(mut self, exponent: u32) -> Self {
        self.poly = self.poly.pow(exponent);
        self
    }

    fn scale(mut self, value: NativePoly) -> Self {
        self.poly = self.poly.mul(value);
        self
    }

    fn visible_variable(&self, name: &str) -> Option<usize> {
        let parameters = self.local_space.space().dim(SpaceDim::Param);
        if let Some(position) = name
            .strip_prefix("@in")
            .and_then(|position| position.parse::<usize>().ok())
        {
            return (position < self.local_space.space().dim(SpaceDim::Set))
                .then_some(parameters + position);
        }
        (0..parameters).find(|&position| {
            self.local_space
                .space()
                .dim_id(SpaceDim::Param, position)
                .is_some_and(|id| id.name() == name)
        })
    }

    fn contains_variable(&self, name: &str) -> bool {
        self.visible_variable(name)
            .is_some_and(|variable| self.poly.involves(variable))
    }

    fn involves_visible(&self, position: usize) -> bool {
        let visible = self.local_space.space().total_dim();
        if self.poly.involves(position) {
            return true;
        }
        let mut used = (0..self.local_space.n_div())
            .map(|division| self.poly.involves(visible + division))
            .collect::<Vec<_>>();
        for division in (0..self.local_space.n_div()).rev() {
            if !used[division] {
                continue;
            }
            let row = self.local_space.div_row(division);
            if row[2 + position] != 0 {
                return true;
            }
            for prior in 0..division {
                if row[2 + visible + prior] != 0 {
                    used[prior] = true;
                }
            }
        }
        false
    }

    /// Specialization of `isl_qpolynomial_substitute_equalities_lifted`
    /// (`isl_polynomial.c:3136-3195`) for fixing one visible coordinate.
    ///
    /// The substitution is applied to both the recursive polynomial and every
    /// local-division numerator before the fixed coordinate is removed.
    fn fix_visible_integer(mut self, position: usize, value: &Integer) -> Self {
        let visible = self.local_space.space().total_dim();
        assert!(
            position < visible,
            "visible dimension position is out of bounds"
        );
        let divisions = self.local_space.n_div();
        let mut rows = (0..divisions)
            .map(|division| self.local_space.div_row(division).to_vec())
            .collect::<Vec<_>>();
        for row in &mut rows {
            let coefficient = row[2 + position].clone();
            row[1] += coefficient * value;
            row[2 + position] = Integer::from(0);
        }
        self.local_space = LocalSpace::from_divs(
            self.local_space.space().clone(),
            if rows.is_empty() {
                IntMatrix::zero(0, 2 + visible)
            } else {
                IntMatrix::from_rows(rows)
            },
        );
        self.poly = self
            .poly
            .substitute(position, &NativePoly::integer(value.clone()));
        self
    }

    /// Port of `isl_qpolynomial_substitute_equalities_lifted`
    /// (`isl_polynomial.c:3136-3195`).
    ///
    /// Equalities are expressed in the lifted domain where local divisions
    /// follow the visible dimensions. Each pivot is substituted in both the
    /// recursive polynomial and every local-division numerator.
    fn substitute_equalities_lifted(mut self, equalities: &BasicMapData) -> Self {
        let visible = self.local_space.space().total_dim();
        let divisions = self.local_space.n_div();
        let variables = visible + divisions;
        assert_eq!(
            equalities.space().total_dim(),
            variables,
            "lifted equality space does not match quasipolynomial local space"
        );
        let mut rows = (0..divisions)
            .map(|division| self.local_space.div_row(division).to_vec())
            .collect::<Vec<_>>();

        for equality in 0..equalities.equality_count() {
            let mut row = equalities.equalities().row(equality).to_vec();
            let Some(pivot) = last_non_zero(&row) else {
                continue;
            };
            if pivot == 0 {
                continue;
            }
            for definition in &mut rows {
                if definition[1 + pivot] == 0 {
                    continue;
                }
                let factor = eliminate_seq(&mut definition[1..], &row, pivot);
                definition[0] *= factor;
                normalize_division_row(definition);
            }

            if row[pivot] > 0 {
                negate_seq(&mut row);
            }
            let denominator = row[pivot].clone().abs();
            row[pivot] = Integer::from(0);
            let mut replacement = NativePoly::constant(row[0].clone(), denominator.clone());
            for (variable, coefficient) in row[1..].iter().enumerate() {
                if coefficient == &0 {
                    continue;
                }
                replacement = replacement.add(NativePoly::variable(variable).mul(
                    NativePoly::constant(coefficient.clone(), denominator.clone()),
                ));
            }
            self.poly = self.poly.substitute(pivot - 1, &replacement);
        }

        self.local_space = LocalSpace::from_divs(
            self.local_space.space().clone(),
            if rows.is_empty() {
                IntMatrix::zero(0, 2 + visible)
            } else {
                IntMatrix::from_rows(rows)
            },
        );
        self.substitute_non_divisions()
    }

    /// Port of `substitute_non_divs` in `isl_polynomial.c`.
    fn substitute_non_divisions(mut self) -> Self {
        let visible = self.local_space.space().total_dim();
        let mut rows = (0..self.local_space.n_div())
            .map(|division| self.local_space.div_row(division).to_vec())
            .collect::<Vec<_>>();

        while let Some(division) = rows.iter().position(|row| row[0] == 1) {
            let old_variables = visible + rows.len();
            let variable = visible + division;
            let row = rows[division].clone();
            assert!(
                row[2 + variable..]
                    .iter()
                    .all(|coefficient| coefficient == &0),
                "local division depends on itself or a later division"
            );
            let mut replacement = NativePoly::integer(row[1].clone());
            for (position, coefficient) in row[2..2 + variable].iter().enumerate() {
                if coefficient == &0 {
                    continue;
                }
                replacement = replacement.add(
                    NativePoly::variable(position).mul(NativePoly::integer(coefficient.clone())),
                );
            }

            for later in division + 1..rows.len() {
                let factor = rows[later][2 + variable].clone();
                if factor == 0 {
                    continue;
                }
                for position in 0..1 + variable {
                    rows[later][1 + position] += &factor * &row[1 + position];
                }
                rows[later][2 + variable] = Integer::from(0);
                normalize_division_row(&mut rows[later]);
            }
            self.poly = self.poly.substitute(variable, &replacement);
            rows.remove(division);
            for row in &mut rows {
                row.remove(2 + variable);
            }
            let mapping = (0..old_variables)
                .map(|position| {
                    if position < variable {
                        position
                    } else if position > variable {
                        position - 1
                    } else {
                        0
                    }
                })
                .collect::<Vec<_>>();
            self.poly = self.poly.remap_vars(&mapping);
        }

        self.local_space = LocalSpace::from_divs(
            self.local_space.space().clone(),
            if rows.is_empty() {
                IntMatrix::zero(0, 2 + visible)
            } else {
                IntMatrix::from_rows(rows)
            },
        );
        self.deduplicate_divisions()
    }

    /// Semantic part of `sort_divs`: merge identical local divisions and
    /// remap every polynomial and recursive-division reference.
    fn deduplicate_divisions(mut self) -> Self {
        let visible = self.local_space.space().total_dim();
        let mut rows = (0..self.local_space.n_div())
            .map(|division| self.local_space.div_row(division).to_vec())
            .collect::<Vec<_>>();
        loop {
            let duplicate = (0..rows.len()).find_map(|right| {
                (0..right)
                    .find(|&left| rows[left] == rows[right])
                    .map(|left| (left, right))
            });
            let Some((left, right)) = duplicate else {
                break;
            };
            let old_variables = visible + rows.len();
            let left_variable = visible + left;
            let right_variable = visible + right;
            self.poly = self
                .poly
                .substitute(right_variable, &NativePoly::variable(left_variable));
            rows.remove(right);
            for row in &mut rows {
                let duplicate_coefficient = row[2 + right_variable].clone();
                row[2 + left_variable] += duplicate_coefficient;
                row.remove(2 + right_variable);
            }
            let mapping = (0..old_variables)
                .map(|position| {
                    if position < right_variable {
                        position
                    } else if position > right_variable {
                        position - 1
                    } else {
                        left_variable
                    }
                })
                .collect::<Vec<_>>();
            self.poly = self.poly.remap_vars(&mapping);
        }
        self.local_space = LocalSpace::from_divs(
            self.local_space.space().clone(),
            if rows.is_empty() {
                IntMatrix::zero(0, 2 + visible)
            } else {
                IntMatrix::from_rows(rows)
            },
        );
        self
    }

    /// Port of `reduce_divs` in `isl_polynomial.c`: canonicalize every
    /// local division while applying the inverse affine basis change to the
    /// polynomial factors that refer to those divisions.
    fn reduce_divisions(mut self) -> Self {
        let visible = self.local_space.space().total_dim();
        let divisions = self.local_space.n_div();
        if divisions == 0 {
            return self;
        }
        let variables = visible + divisions;
        let mut rows = (0..divisions)
            .map(|division| self.local_space.div_row(division).to_vec())
            .collect::<Vec<_>>();
        let mut transformations = (0..divisions)
            .map(|division| {
                let mut row = vec![Integer::from(0); 1 + variables];
                row[1 + visible + division] = Integer::from(1);
                row
            })
            .collect::<Vec<_>>();

        for division in 0..divisions {
            normalize_division_row(&mut rows[division]);
            Self::reduce_division_coefficients(&mut rows, &mut transformations, visible, division);
            if Self::division_needs_inversion(&rows[division]) {
                for coefficient in &mut rows[division][1..] {
                    *coefficient = -coefficient.clone();
                }
                let denominator = rows[division][0].clone();
                rows[division][1] += denominator - 1;
                let column = 1 + visible + division;
                for transformation in &mut transformations {
                    transformation[column] = -transformation[column].clone();
                }
                for later in division + 1..divisions {
                    let column = 2 + visible + division;
                    rows[later][column] = -rows[later][column].clone();
                }
                Self::reduce_division_coefficients(
                    &mut rows,
                    &mut transformations,
                    visible,
                    division,
                );
            }
        }

        let replacements = transformations
            .into_iter()
            .map(|row| {
                row[1..].iter().enumerate().fold(
                    NativePoly::integer(row[0].clone()),
                    |replacement, (variable, coefficient)| {
                        if coefficient == &0 {
                            replacement
                        } else {
                            replacement.add(
                                NativePoly::variable(variable)
                                    .mul(NativePoly::integer(coefficient.clone())),
                            )
                        }
                    },
                )
            })
            .collect::<Vec<_>>();
        self.poly = self.poly.substitute_many(visible, &replacements);
        self.local_space =
            LocalSpace::from_divs(self.local_space.space().clone(), IntMatrix::from_rows(rows));
        let result = self.substitute_non_divisions();
        if result.local_space.n_div() < divisions {
            result.reduce_divisions()
        } else {
            result
        }
    }

    fn reduce_division_coefficients(
        rows: &mut [Vec<Integer>],
        transformations: &mut [Vec<Integer>],
        visible: usize,
        division: usize,
    ) {
        use rug::ops::DivRounding;

        let denominator = rows[division][0].clone();
        assert!(
            denominator > 0,
            "quasipolynomial local division denominator must be positive"
        );
        let division_column = 1 + visible + division;
        for position in 0..1 + visible + division {
            let coefficient = rows[division][1 + position].clone();
            if coefficient >= 0 && coefficient < denominator {
                continue;
            }
            let quotient = coefficient.clone().div_floor(denominator.clone());
            rows[division][1 + position] = coefficient - &quotient * &denominator;
            for transformation in transformations.iter_mut() {
                let factor = transformation[division_column].clone();
                transformation[position] += &quotient * factor;
            }
            for later in division + 1..rows.len() {
                let factor = rows[later][2 + visible + division].clone();
                rows[later][1 + position] += &quotient * factor;
            }
        }
    }

    fn division_needs_inversion(row: &[Integer]) -> bool {
        for (position, coefficient) in row[1..].iter().enumerate().rev() {
            if coefficient == &0 {
                continue;
            }
            match (coefficient.clone() * Integer::from(2)).cmp(&row[0]) {
                std::cmp::Ordering::Greater => return true,
                std::cmp::Ordering::Less => return false,
                std::cmp::Ordering::Equal if position == 0 => return true,
                std::cmp::Ordering::Equal => {}
            }
        }
        false
    }
    fn substitute_name(self, name: &str, replacement: Self) -> Self {
        assert_eq!(
            self.local_space.n_div(),
            0,
            "quasipolynomial substitution requires a division-free expression"
        );
        assert_eq!(
            replacement.local_space.n_div(),
            0,
            "quasipolynomial substitution requires a division-free replacement"
        );
        let variable = self
            .visible_variable(name)
            .expect("substitution variable is not in the quasipolynomial space");
        let (local_space, poly, replacement) = self.align(replacement);
        Self {
            local_space,
            poly: poly.substitute(variable, &replacement),
        }
    }

    fn remap_visible(self, space: Space, visible_map: &[usize]) -> Self {
        let source_visible = self.local_space.space().total_dim();
        let target_visible = space.total_dim();
        let divisions = self.local_space.n_div();
        let mut variable_map = visible_map.to_vec();
        variable_map.extend((0..divisions).map(|position| target_visible + position));
        debug_assert_eq!(variable_map.len(), source_visible + divisions);
        Self {
            local_space: self.local_space.remap_visible(space, visible_map),
            poly: self.poly.remap_vars(&variable_map),
        }
    }

    fn drop_visible(self, dim: SpaceDim, range: std::ops::Range<usize>, space: Space) -> Self {
        let source_visible = self.local_space.space().total_dim();
        let target_visible = space.total_dim();
        let offset = match dim {
            SpaceDim::Param => 0,
            SpaceDim::Set => self.local_space.space().dim(SpaceDim::Param),
            _ => panic!("quasipolynomial local spaces only have parameter and set dimensions"),
        };
        let absolute = offset + range.start..offset + range.end;
        assert!(
            absolute
                .clone()
                .all(|position| !self.involves_visible(position)),
            "cannot drop a dimension involved in a quasipolynomial",
        );
        let mut variable_map = Vec::with_capacity(source_visible + self.local_space.n_div());
        for position in 0..source_visible {
            let target = if position < absolute.start {
                position
            } else if position >= absolute.end {
                position - absolute.len()
            } else {
                0
            };
            variable_map.push(target);
        }
        variable_map
            .extend((0..self.local_space.n_div()).map(|position| target_visible + position));
        let local_space = self.local_space.drop_space_dims(dim, range);
        let identity = (0..target_visible).collect::<Vec<_>>();
        Self {
            local_space: local_space.remap_visible(space, &identity),
            poly: self.poly.remap_vars(&variable_map),
        }
    }
    fn evaluate_named(&self, named: &BTreeMap<String, Rational>) -> NativePoly {
        let space = self.local_space.space();
        let parameters = space.dim(SpaceDim::Param);
        let visible = space.total_dim();
        let mut values = Vec::with_capacity(visible + self.local_space.n_div());
        for position in 0..parameters {
            let name = space
                .dim_id(SpaceDim::Param, position)
                .map(|id| id.name().to_owned())
                .unwrap_or_else(|| format!("p{position}"));
            values.push(
                named
                    .get(&name)
                    .cloned()
                    .unwrap_or_else(|| Rational::from(0)),
            );
        }
        for position in parameters..visible {
            values.push(
                named
                    .get(&input_var(position - parameters))
                    .cloned()
                    .unwrap_or_else(|| Rational::from(0)),
            );
        }
        for division in 0..self.local_space.n_div() {
            let row = self.local_space.div_row(division);
            if row[0] <= 0 {
                return NativePoly::nan();
            }
            let mut numerator = Rational::from(row[1].clone());
            for (coefficient, value) in row[2..].iter().zip(&values) {
                numerator += Rational::from(coefficient.clone()) * value;
            }
            use rug::ops::DivRounding;
            let denominator = numerator.denom().clone() * row[0].clone();
            values.push(Rational::from(
                numerator.numer().clone().div_floor(denominator),
            ));
        }
        self.poly.evaluate(&values)
    }

    fn to_expr(&self) -> ParsedExpr {
        let space = self.local_space.space();
        let parameters = space.dim(SpaceDim::Param);
        let visible = space.total_dim();
        let mut variables = Vec::with_capacity(visible + self.local_space.n_div());
        for position in 0..parameters {
            let name = space
                .dim_id(SpaceDim::Param, position)
                .map(|id| id.name().to_owned())
                .unwrap_or_else(|| format!("p{position}"));
            variables.push(ParsedExpr::var(name));
        }
        for position in parameters..visible {
            variables.push(ParsedExpr::var(input_var(position - parameters)));
        }
        for division in 0..self.local_space.n_div() {
            let row = self.local_space.div_row(division);
            if row[0] <= 0 {
                return ParsedExpr::NaN;
            }
            let numerator = row[2..].iter().enumerate().fold(
                ParsedExpr::integer(row[1].clone()),
                |sum, (position, coefficient)| {
                    if coefficient == &0 {
                        sum
                    } else {
                        ParsedExpr::Add(
                            Box::new(sum),
                            Box::new(ParsedExpr::Mul(
                                Box::new(ParsedExpr::integer(coefficient.clone())),
                                Box::new(variables[position].clone()),
                            )),
                        )
                        .simplify()
                    }
                },
            );
            variables.push(ParsedExpr::FloorDiv(
                Box::new(numerator),
                Box::new(ParsedExpr::integer(row[0].clone())),
            ));
        }
        self.poly.to_expr(&variables).simplify()
    }
}

fn compile_qpolynomial_expression(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    expression: &ParsedExpr,
) -> Result<NativeQPolynomial, ParseError> {
    let local_space = LocalSpace::new(set_space(ctx, params, domain));
    let error = || ParseError::new(0, "expression is not a quasipolynomial");
    Ok(match expression {
        ParsedExpr::Const(value) => NativeQPolynomial::constant(
            local_space,
            NativePoly::rational(Rational::from(value.clone())),
        ),
        ParsedExpr::Var(_) => {
            let aff = compile_aff_expression(ctx, params, domain, expression)?;
            NativeQPolynomial::from_aff(aff)
        }
        ParsedExpr::Add(left, right) => compile_qpolynomial_expression(ctx, params, domain, left)?
            .add(compile_qpolynomial_expression(ctx, params, domain, right)?),
        ParsedExpr::Sub(left, right) => compile_qpolynomial_expression(ctx, params, domain, left)?
            .sub(compile_qpolynomial_expression(ctx, params, domain, right)?),
        ParsedExpr::Neg(value) => compile_qpolynomial_expression(ctx, params, domain, value)?.neg(),
        ParsedExpr::Mul(left, right) => compile_qpolynomial_expression(ctx, params, domain, left)?
            .mul(compile_qpolynomial_expression(ctx, params, domain, right)?),
        ParsedExpr::ExactDiv(left, right) => {
            let left = compile_qpolynomial_expression(ctx, params, domain, left)?;
            let right = compile_qpolynomial_expression(ctx, params, domain, right)?;
            let Some((numerator, denominator)) = right.poly.as_constant() else {
                return Err(error());
            };
            let scale = NativePoly::constant(denominator.clone(), numerator.clone());
            left.scale(scale)
        }
        ParsedExpr::FloorDiv(_, _) | ParsedExpr::Mod(_, _) => {
            NativeQPolynomial::from_aff(compile_aff_expression(ctx, params, domain, expression)?)
        }
        ParsedExpr::NaN => NativeQPolynomial::constant(local_space, NativePoly::nan()),
        ParsedExpr::Min(_) | ParsedExpr::Max(_) | ParsedExpr::Wildcard => return Err(error()),
    })
}

fn check_tuple_spec<S: TupleSpec>(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
) -> Result<(), ParseError> {
    let space = crate::relation::set_space(ctx, params, domain);
    if S::matches(&space, SpaceTuple::Set) {
        Ok(())
    } else {
        Err(ParseError::new(
            0,
            format!("tuple does not match {:?}", S::expectation()),
        ))
    }
}

#[must_use]
pub struct QPolynomial<S: TupleSpec = Dyn> {
    ctx: Context,
    params: Vec<String>,
    domain: TupleShape,
    expression: NativeQPolynomial,
    marker: PhantomData<S>,
}

impl<S: TupleSpec> Clone for QPolynomial<S> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            params: self.params.clone(),
            domain: self.domain.clone(),
            expression: self.expression.clone(),
            marker: PhantomData,
        }
    }
}

impl<S: TupleSpec> QPolynomial<S> {
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn domain_space(&self) -> Space {
        crate::relation::set_space(&self.ctx, &self.params, &self.domain)
    }

    pub fn space(&self) -> Space {
        self.domain_space()
    }

    pub fn dim(&self, dim: SetDim) -> usize {
        match dim {
            SetDim::Param => self.params.len(),
            SetDim::Set => self.domain.arity(),
        }
    }

    pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize> {
        match dim {
            SetDim::Param => self.params.iter().position(|parameter| parameter == name),
            SetDim::Set => self.domain_space().find_dim_by_name(SpaceDim::Set, name),
        }
    }

    pub fn erase(self) -> QPolynomial<Dyn> {
        QPolynomial {
            ctx: self.ctx,
            params: self.params,
            domain: self.domain,
            expression: self.expression,
            marker: PhantomData,
        }
    }

    pub fn assume_role<R: 'static>(self) -> QPolynomial<crate::Role<R>> {
        QPolynomial {
            ctx: self.ctx,
            params: self.params,
            domain: self.domain,
            expression: self.expression,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> QPolynomial<S::Weakened> {
        QPolynomial {
            ctx: self.ctx,
            params: self.params,
            domain: self.domain,
            expression: self.expression,
            marker: PhantomData,
        }
    }

    pub fn zero_on_domain(space: Space) -> Self {
        Self::constant_on_domain(space, 0)
    }

    pub fn one_on_domain(space: Space) -> Self {
        Self::constant_on_domain(space, 1)
    }

    pub fn constant_on_domain(space: Space, value: impl crate::IntoVal) -> Self {
        let ctx = space.ctx().clone();
        assert!(
            S::matches(&space, crate::SpaceTuple::Set),
            "quasipolynomial domain does not match {:?}",
            S::expectation()
        );
        let params = (0..space.dim(crate::SpaceDim::Param))
            .map(|index| {
                space
                    .dim_id(crate::SpaceDim::Param, index)
                    .map(|id| id.name().to_owned())
                    .unwrap_or_else(|| format!("p{index}"))
            })
            .collect();
        let domain = TupleShape::Flat {
            name: space
                .tuple_id(crate::SpaceTuple::Set)
                .map(|id| id.name().to_owned()),
            arity: space.dim(crate::SpaceDim::Set),
        };
        let expression = NativeQPolynomial::constant(
            LocalSpace::new(space.clone()),
            val_native_polynomial(value.into_val(&ctx)),
        );
        Self {
            ctx,
            params,
            domain,
            expression,
            marker: PhantomData,
        }
    }

    pub fn variable_on_domain(space: Space, position: usize) -> Self {
        let mut value = Self::zero_on_domain(space);
        assert!(
            position < value.domain.arity(),
            "dimension position is out of bounds"
        );
        value.expression = NativeQPolynomial::from_aff(
            compile_aff_expression(
                &value.ctx,
                &value.params,
                &value.domain,
                &ParsedExpr::var(input_var(position)),
            )
            .expect("set dimension is affine"),
        );
        value
    }

    pub fn nan_on_domain(space: Space) -> Self {
        let mut value = Self::zero_on_domain(space);
        value.expression.poly = NativePoly::nan();
        value
    }

    pub fn infinity_on_domain(space: Space) -> Self {
        let value = Val::infinity(space.ctx());
        Self::constant_on_domain(space, value)
    }

    pub fn neg_infinity_on_domain(space: Space) -> Self {
        let value = Val::neg_infinity(space.ctx());
        Self::constant_on_domain(space, value)
    }

    pub fn is_zero(&self) -> bool {
        self.expression.poly.is_zero()
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self.params == other.params
            && self.domain == other.domain
            && self.expression == other.expression
    }

    pub fn constant(&self) -> Option<Val> {
        let (numerator, denominator) = self.expression.poly.as_constant()?;
        Some(val_from_native_constant(&self.ctx, numerator, denominator))
    }

    pub fn signum(&self) -> Option<i8> {
        self.expression.poly.signum().map(|sign| sign as i8)
    }

    pub fn is_nan(&self) -> bool {
        self.expression.poly.is_nan()
    }

    pub fn is_infinity(&self) -> bool {
        self.expression.poly.is_infinity()
    }

    pub fn is_neg_infinity(&self) -> bool {
        self.expression.poly.is_neg_infinity()
    }

    pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
        let range = crate::relation::normalize_range(range, self.dim(dim));
        let offset = match dim {
            SetDim::Param => 0,
            SetDim::Set => self.params.len(),
        };
        range
            .into_iter()
            .any(|position| self.expression.involves_visible(offset + position))
    }

    pub fn scale(mut self, factor: impl crate::IntoVal) -> Self {
        self.expression = self
            .expression
            .scale(val_native_polynomial(factor.into_val(&self.ctx)));
        self
    }

    pub fn scale_down(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = val_native_polynomial(factor.into_val(&self.ctx));
        let Some((numerator, denominator)) = factor.as_constant() else {
            unreachable!("a Val always lowers to a constant polynomial")
        };
        self.expression = self
            .expression
            .scale(NativePoly::constant(denominator.clone(), numerator.clone()));
        self
    }

    pub fn substitute_dim(mut self, position: usize, replacement: &Self) -> Self {
        self.assert_same_space(replacement);
        assert!(
            position < self.domain.arity(),
            "dimension position is out of bounds"
        );
        self.expression = self
            .expression
            .substitute_name(&input_var(position), replacement.expression.clone());
        self
    }

    pub fn insert_params(
        mut self,
        position: usize,
        names: impl IntoIterator<Item = String>,
    ) -> Self {
        assert!(
            position <= self.params.len(),
            "parameter position is out of bounds"
        );
        let names = names.into_iter().collect::<Vec<_>>();
        let old_parameters = self.params.len();
        let domain_arity = self.domain.arity();
        self.params
            .splice(position..position, names.iter().cloned());
        let mut visible_map = (0..old_parameters)
            .map(|index| {
                if index < position {
                    index
                } else {
                    index + names.len()
                }
            })
            .collect::<Vec<_>>();
        visible_map.extend((0..domain_arity).map(|index| self.params.len() + index));
        self.expression = self.expression.remap_visible(
            set_space(&self.ctx, &self.params, &self.domain),
            &visible_map,
        );
        self
    }

    pub fn drop_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let range = crate::relation::normalize_range(range, self.params.len());
        assert!(
            self.params[range.clone()]
                .iter()
                .all(|parameter| !self.expression.contains_variable(parameter)),
            "cannot drop parameters involved in a quasipolynomial"
        );
        let dropped = range.clone();
        self.params.drain(range);
        self.expression = self.expression.drop_visible(
            SpaceDim::Param,
            dropped,
            set_space(&self.ctx, &self.params, &self.domain),
        );
        self
    }

    pub fn rename_param(mut self, position: usize, name: impl Into<String>) -> Self {
        assert!(
            position < self.params.len(),
            "parameter position is out of bounds"
        );
        let name = name.into();
        assert!(
            !self.params.iter().any(|parameter| parameter == &name),
            "parameter name is already present"
        );
        self.params[position] = name;
        let visible_map = (0..self.expression.local_space.space().total_dim()).collect::<Vec<_>>();
        self.expression = self.expression.remap_visible(
            set_space(&self.ctx, &self.params, &self.domain),
            &visible_map,
        );
        self
    }

    pub fn align_params(mut self, names: &[String]) -> Self {
        assert_eq!(
            self.params.iter().collect::<BTreeSet<_>>(),
            names.iter().collect::<BTreeSet<_>>(),
            "parameter sets do not match"
        );
        let old_params = self.params.clone();
        let domain_arity = self.domain.arity();
        let mut visible_map = old_params
            .iter()
            .map(|name| {
                names
                    .iter()
                    .position(|candidate| candidate == name)
                    .expect("aligned parameter set dropped a parameter")
            })
            .collect::<Vec<_>>();
        visible_map.extend((0..domain_arity).map(|index| names.len() + index));
        self.params = names.to_vec();
        self.expression = self.expression.remap_visible(
            set_space(&self.ctx, &self.params, &self.domain),
            &visible_map,
        );
        self
    }

    pub fn insert_domain_dims(mut self, position: usize, count: usize) -> QPolynomial<Dyn> {
        let arity = self.domain.arity();
        assert!(position <= arity, "dimension position is out of bounds");
        let parameters = self.params.len();
        let mut visible_map = (0..parameters).collect::<Vec<_>>();
        visible_map.extend((0..arity).map(|index| {
            parameters
                + if index < position {
                    index
                } else {
                    index + count
                }
        }));
        self.domain = match self.domain {
            TupleShape::Flat { name, arity } => TupleShape::Flat {
                name,
                arity: arity + count,
            },
            TupleShape::Pair(_, _) => {
                panic!("dimension surgery on a nested tuple requires explicit unwrapping")
            }
        };
        self.expression = self.expression.remap_visible(
            set_space(&self.ctx, &self.params, &self.domain),
            &visible_map,
        );
        self.erase()
    }

    pub fn drop_domain_dims(mut self, range: impl RangeBounds<usize>) -> QPolynomial<Dyn> {
        let range = crate::relation::normalize_range(range, self.domain.arity());
        assert!(
            !self.involves_dims(SetDim::Set, range.clone()),
            "cannot drop dimensions involved in a quasipolynomial"
        );
        let dropped = range.clone();
        self.domain = self.domain.remove_flat_dims(range);
        self.expression = self.expression.drop_visible(
            SpaceDim::Set,
            dropped,
            set_space(&self.ctx, &self.params, &self.domain),
        );
        self.erase()
    }

    pub fn domain_reverse(mut self) -> QPolynomial<Dyn> {
        let TupleShape::Pair(left, right) = self.domain else {
            panic!("domain reversal requires a wrapped domain")
        };
        let left_arity = left.arity();
        let right_arity = right.arity();
        let parameters = self.params.len();
        let mut visible_map = (0..parameters).collect::<Vec<_>>();
        visible_map.extend((0..left_arity).map(|index| parameters + right_arity + index));
        visible_map.extend((0..right_arity).map(|index| parameters + index));
        self.domain = TupleShape::Pair(right, left);
        self.expression = self.expression.remap_visible(
            set_space(&self.ctx, &self.params, &self.domain),
            &visible_map,
        );
        self.erase()
    }

    pub fn drop_unused_params(mut self) -> Self {
        for position in (0..self.params.len()).rev() {
            if !self.expression.involves_visible(position) {
                self = self.drop_params(position..position + 1);
            }
        }
        self
    }

    pub fn project_domain_on_params(mut self) -> QPolynomial<Dyn> {
        assert!(
            !self.involves_dims(SetDim::Set, ..),
            "cannot project a quasipolynomial that involves domain dimensions"
        );
        let dropped = 0..self.domain.arity();
        self.domain = TupleShape::Flat {
            name: None,
            arity: 0,
        };
        self.expression = self.expression.drop_visible(
            SpaceDim::Set,
            dropped,
            set_space(&self.ctx, &self.params, &self.domain),
        );
        self.erase()
    }

    pub fn pow(mut self, exponent: u32) -> Self {
        self.expression = self.expression.pow(exponent);
        self
    }

    pub fn eval(&self, point: &Point<S>) -> Val {
        self.ctx.assert_same(point.ctx());
        let values = point_values(point, &self.params);
        let value = self.expression.evaluate_named(&values);
        let (numerator, denominator) = value
            .as_constant()
            .expect("evaluation produced a non-constant polynomial");
        val_from_native_constant(&self.ctx, numerator, denominator)
    }

    pub fn terms(&self) -> impl ExactSizeIterator<Item = Term> {
        native_polynomial_terms(&self.ctx, &self.params, &self.domain, &self.expression).into_iter()
    }

    fn assert_same_space(&self, other: &Self) {
        self.ctx.assert_same(&other.ctx);
        assert!(
            self.params == other.params && self.domain == other.domain,
            "quasipolynomial domain spaces do not match"
        );
    }
}

impl QPolynomial<Dyn> {
    pub fn try_exact<T: crate::TupleSchema>(
        self,
    ) -> Result<QPolynomial<crate::Exact<T>>, crate::TupleCheckError<Self>> {
        let space = self.domain_space();
        if T::matches(&space, crate::SpaceTuple::Set) {
            Ok(QPolynomial {
                ctx: self.ctx,
                params: self.params,
                domain: self.domain,
                expression: self.expression,
                marker: PhantomData,
            })
        } else {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(std::any::type_name::<T>()),
                actual_name: space
                    .tuple_name(crate::SpaceTuple::Set)
                    .map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(crate::SpaceTuple::Set),
            })
        }
    }
}

impl<R: 'static> QPolynomial<crate::Role<R>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<QPolynomial<crate::Fixed<R, N>>, crate::TupleCheckError<Self>> {
        let space = self.domain_space();
        if space.tuple_dim(crate::SpaceTuple::Set) == N {
            Ok(QPolynomial {
                ctx: self.ctx,
                params: self.params,
                domain: self.domain,
                expression: self.expression,
                marker: PhantomData,
            })
        } else {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(N),
                actual_name: space
                    .tuple_name(crate::SpaceTuple::Set)
                    .map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(crate::SpaceTuple::Set),
            })
        }
    }
}

impl<S: TupleSpec> Parse for QPolynomial<S> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let document = parse_polynomial_document(source)?;
        if document.pieces.len() != 1 {
            return Err(ParseError::new(0, "expected one quasipolynomial piece"));
        }
        let piece = document.pieces.into_iter().next().unwrap();
        let parsed = ParsedPiece {
            domain: piece.domain,
            range: Some(result_tuple(piece.expression)),
            condition: piece.condition,
        };
        let (domain, expression, condition) = canonicalize_aff_piece(&document.params, parsed)?;
        check_tuple_spec::<S>(ctx, &document.params, &domain)?;
        if condition != ParsedFormula::True {
            return Err(ParseError::new(
                0,
                "a quasipolynomial cannot have a restricted domain; use PwQPolynomial",
            ));
        }
        let expression =
            compile_qpolynomial_expression(ctx, &document.params, &domain, &expression)?
                .reduce_divisions();
        Ok(Self {
            ctx: ctx.clone(),
            params: document.params,
            domain,
            expression,
            marker: PhantomData,
        })
    }
}

impl<S: TupleSpec> fmt::Display for QPolynomial<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let expression = self.expression.to_expr();
        formatter.write_str(&format_qpolynomial(&self.params, &self.domain, &expression))
    }
}

impl<S: TupleSpec> fmt::Debug for QPolynomial<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("QPolynomial")
            .field(&self.to_string())
            .finish()
    }
}

impl<S: TupleSpec> Add for QPolynomial<S> {
    type Output = Self;
    fn add(mut self, rhs: Self) -> Self::Output {
        self.assert_same_space(&rhs);
        self.expression = self.expression.add(rhs.expression);
        self
    }
}

impl<S: TupleSpec> Sub for QPolynomial<S> {
    type Output = Self;
    fn sub(mut self, rhs: Self) -> Self::Output {
        self.assert_same_space(&rhs);
        self.expression = self.expression.sub(rhs.expression);
        self
    }
}

impl<S: TupleSpec> Mul for QPolynomial<S> {
    type Output = Self;
    fn mul(mut self, rhs: Self) -> Self::Output {
        self.assert_same_space(&rhs);
        self.expression = self.expression.mul(rhs.expression);
        self
    }
}

impl<S: TupleSpec> Neg for QPolynomial<S> {
    type Output = Self;
    fn neg(mut self) -> Self::Output {
        self.expression = self.expression.neg();
        self
    }
}

#[derive(Clone)]
struct PwQPolynomialPiece {
    domain: SetCore,
    expression: NativeQPolynomial,
}

fn qpolynomial_from_piece(ctx: &Context, piece: &PwQPolynomialPiece) -> QPolynomial<Dyn> {
    QPolynomial {
        ctx: ctx.clone(),
        params: piece.domain.params.clone(),
        domain: piece.domain.tuple.clone(),
        expression: piece.expression.clone(),
        marker: PhantomData,
    }
}

fn align_native_qpolynomial(
    ctx: &Context,
    expression: NativeQPolynomial,
    source_params: &[String],
    domain: &TupleShape,
    target_params: &[String],
) -> NativeQPolynomial {
    let mut visible_map = source_params
        .iter()
        .map(|name| {
            target_params
                .iter()
                .position(|candidate| candidate == name)
                .expect("aligned parameter set dropped a parameter")
        })
        .collect::<Vec<_>>();
    visible_map.extend((0..domain.arity()).map(|position| target_params.len() + position));
    expression.remap_visible(set_space(ctx, target_params, domain), &visible_map)
}

fn gist_piece_expression(
    ctx: &Context,
    piece: &PwQPolynomialPiece,
    context: &SetCore,
) -> NativeQPolynomial {
    let params = align_params(&piece.domain.params, &context.params);
    let expression = align_native_qpolynomial(
        ctx,
        piece.expression.clone(),
        &piece.domain.params,
        &piece.domain.tuple,
        &params,
    );
    let context_space = set_space(ctx, &params, &context.tuple);
    let context = SetCore {
        params: params.clone(),
        tuple: context.tuple.clone(),
        relation: context.relation.clone().align_parameters(
            &context.params,
            &params,
            context_space,
        ),
    };
    let equalities = lifted_context_affine_hull(
        ctx,
        &params,
        &piece.domain.tuple,
        &expression.local_space,
        &context,
    );
    expression.substitute_equalities_lifted(&equalities)
}

#[must_use]
pub struct PwQPolynomial<S: TupleSpec = Dyn> {
    ctx: Context,
    pieces: Rc<Vec<PwQPolynomialPiece>>,
    marker: PhantomData<S>,
}

impl<S: TupleSpec> Clone for PwQPolynomial<S> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            pieces: self.pieces.clone(),
            marker: PhantomData,
        }
    }
}

impl<S: TupleSpec> PwQPolynomial<S> {
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn domain(&self) -> Set<S> {
        let first = self
            .pieces
            .first()
            .expect("piecewise quasipolynomial has no domain witness");
        let relation = self
            .pieces
            .iter()
            .map(|piece| piece.domain.relation.clone())
            .reduce(RelationData::union)
            .unwrap_or_else(|| {
                RelationData::empty(set_space(
                    &self.ctx,
                    &first.domain.params,
                    &first.domain.tuple,
                ))
            });
        Set::from_core(
            self.ctx.clone(),
            SetCore {
                params: first.domain.params.clone(),
                tuple: first.domain.tuple.clone(),
                relation,
            },
        )
    }

    pub fn domain_space(&self) -> Space {
        self.domain().space()
    }

    pub fn space(&self) -> Space {
        self.domain_space()
    }

    pub fn dim(&self, dim: SetDim) -> usize {
        self.domain().dim(dim)
    }

    pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize> {
        let space_dim = match dim {
            SetDim::Param => SpaceDim::Param,
            SetDim::Set => SpaceDim::Set,
        };
        self.domain_space().find_dim_by_name(space_dim, name)
    }

    pub fn from_qpolynomial(value: QPolynomial<S>) -> Self {
        let ctx = value.ctx.clone();
        Self {
            ctx: ctx.clone(),
            pieces: Rc::new(vec![PwQPolynomialPiece {
                domain: SetCore {
                    relation: RelationData::universe(set_space(&ctx, &value.params, &value.domain)),
                    params: value.params,
                    tuple: value.domain,
                },
                expression: value.expression,
            }]),
            marker: PhantomData,
        }
    }

    pub fn into_qpolynomial(self) -> Option<QPolynomial<S>> {
        let piece = self.pieces.first()?;
        (self.pieces.len() == 1 && piece.domain.relation.is_plain_universe()).then(|| QPolynomial {
            ctx: self.ctx,
            params: piece.domain.params.clone(),
            domain: piece.domain.tuple.clone(),
            expression: piece.expression.clone(),
            marker: PhantomData,
        })
    }

    pub fn erase(self) -> PwQPolynomial<Dyn> {
        PwQPolynomial {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }

    pub fn assume_role<R: 'static>(self) -> PwQPolynomial<crate::Role<R>> {
        PwQPolynomial {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> PwQPolynomial<S::Weakened> {
        PwQPolynomial {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<S>, QPolynomial<S>)> + '_ {
        self.pieces.iter().map(|piece| {
            (
                Set::from_core(self.ctx.clone(), piece.domain.clone()),
                QPolynomial {
                    ctx: self.ctx.clone(),
                    params: piece.domain.params.clone(),
                    domain: piece.domain.tuple.clone(),
                    expression: piece.expression.clone(),
                    marker: PhantomData,
                },
            )
        })
    }

    pub fn n_pieces(&self) -> usize {
        self.pieces.len()
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self.pieces.len() == other.pieces.len()
            && self.pieces.iter().all(|left| {
                other.pieces.iter().any(|right| {
                    left.domain.params == right.domain.params
                        && left.domain.tuple == right.domain.tuple
                        && left.domain.relation.is_equal(&right.domain.relation)
                        && left.expression == right.expression
                })
            })
    }

    pub fn eval(&self, point: &Point<S>) -> Val {
        self.ctx.assert_same(point.ctx());
        for (domain, polynomial) in self.pieces() {
            if point_in_set(point, &domain) {
                return polynomial.eval(point);
            }
        }
        Val::nan(&self.ctx)
    }

    pub fn fix(self, dim: SetDim, position: usize, value: impl crate::IntoVal) -> Self {
        let domain = self.domain().fix(dim, position, value);
        self.intersect_domain(domain)
    }
    pub fn constant_on_domain(domain: Set<S>, value: impl crate::IntoVal) -> Self {
        let ctx = domain.ctx().clone();
        let expression = NativeQPolynomial::constant(
            LocalSpace::new(domain.space()),
            val_native_polynomial(value.into_val(&ctx)),
        );
        Self {
            ctx,
            pieces: Rc::new(vec![PwQPolynomialPiece {
                domain: (*domain.core).clone(),
                expression,
            }]),
            marker: PhantomData,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.pieces
            .iter()
            .all(|piece| piece.expression.poly.is_zero())
    }

    pub fn involves_nan(&self) -> bool {
        self.pieces
            .iter()
            .any(|piece| piece.expression.poly.is_nan())
    }
    pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool {
        let range = crate::relation::normalize_range(range, self.dim(dim));
        self.pieces()
            .any(|(_, polynomial)| polynomial.involves_dims(dim, range.clone()))
    }

    pub fn insert_params(
        mut self,
        position: usize,
        names: impl IntoIterator<Item = String>,
    ) -> Self {
        let names = names.into_iter().collect::<Vec<_>>();
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = qpolynomial_from_piece(&self.ctx, piece)
                .insert_params(position, names.iter().cloned())
                .expression;
            assert!(
                position <= piece.domain.params.len(),
                "parameter position is out of bounds"
            );
            piece.domain.relation =
                piece
                    .domain
                    .relation
                    .clone()
                    .insert_dims(SpaceDim::Param, position, names.len());
            piece
                .domain
                .params
                .splice(position..position, names.iter().cloned());
            piece.domain.relation = piece.domain.relation.clone().reset_space(set_space(
                &self.ctx,
                &piece.domain.params,
                &piece.domain.tuple,
            ));
            piece.expression = expression;
        }
        self
    }

    pub fn drop_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let range = crate::relation::normalize_range(range, self.dim(SetDim::Param));
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = qpolynomial_from_piece(&self.ctx, piece)
                .drop_params(range.clone())
                .expression;
            let domain = Set::<Dyn>::from_core(self.ctx.clone(), piece.domain.clone())
                .project_out_params(range.clone());
            piece.domain = (*domain.core).clone();
            piece.expression = expression;
        }
        self
    }

    pub fn rename_param(mut self, position: usize, name: impl Into<String>) -> Self {
        let name = name.into();
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = qpolynomial_from_piece(&self.ctx, piece)
                .rename_param(position, name.clone())
                .expression;
            assert!(
                position < piece.domain.params.len(),
                "parameter position is out of bounds"
            );
            piece.domain.params[position] = name.clone();
            piece.domain.relation = piece.domain.relation.clone().reset_space(set_space(
                &self.ctx,
                &piece.domain.params,
                &piece.domain.tuple,
            ));
            piece.expression = expression;
        }
        self
    }

    pub fn align_params(mut self, names: &[String]) -> Self {
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = qpolynomial_from_piece(&self.ctx, piece)
                .align_params(names)
                .expression;
            assert_eq!(
                piece.domain.params.iter().collect::<BTreeSet<_>>(),
                names.iter().collect::<BTreeSet<_>>(),
                "parameter sets do not match"
            );
            let space = set_space(&self.ctx, names, &piece.domain.tuple);
            piece.domain.relation =
                piece
                    .domain
                    .relation
                    .clone()
                    .align_parameters(&piece.domain.params, names, space);
            piece.domain.params = names.to_vec();
            piece.expression = expression;
        }
        self
    }

    pub fn insert_domain_dims(mut self, position: usize, count: usize) -> PwQPolynomial<Dyn> {
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = qpolynomial_from_piece(&self.ctx, piece)
                .insert_domain_dims(position, count)
                .expression;
            let domain = Set::<Dyn>::from_core(self.ctx.clone(), piece.domain.clone())
                .insert_set_dims(position, count);
            piece.domain = domain.core.as_ref().clone();
            piece.expression = expression;
        }
        self.erase()
    }

    pub fn drop_domain_dims(mut self, range: impl RangeBounds<usize>) -> PwQPolynomial<Dyn> {
        let range = crate::relation::normalize_range(range, self.dim(SetDim::Set));
        assert!(
            !self.involves_dims(SetDim::Set, range.clone()),
            "cannot drop dimensions involved in a quasipolynomial"
        );
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = qpolynomial_from_piece(&self.ctx, piece)
                .drop_domain_dims(range.clone())
                .expression;
            let domain = Set::<Dyn>::from_core(self.ctx.clone(), piece.domain.clone())
                .project_out_set(range.clone());
            piece.domain = domain.core.as_ref().clone();
            piece.expression = expression;
        }
        self.erase()
    }

    pub fn project_domain_on_params(mut self) -> PwQPolynomial<Dyn> {
        assert!(
            !self.involves_dims(SetDim::Set, ..),
            "cannot project a quasipolynomial that involves domain dimensions"
        );
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = qpolynomial_from_piece(&self.ctx, piece)
                .project_domain_on_params()
                .expression;
            let domain =
                Set::<Dyn>::from_core(self.ctx.clone(), piece.domain.clone()).project_out_set(..);
            piece.domain = domain.core.as_ref().clone();
            piece.expression = expression;
        }
        self.erase()
    }

    pub fn domain_reverse(mut self) -> PwQPolynomial<Dyn> {
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = qpolynomial_from_piece(&self.ctx, piece)
                .domain_reverse()
                .expression;
            let TupleShape::Pair(left, right) = piece.domain.tuple.clone() else {
                panic!("domain reversal requires a wrapped domain")
            };
            let left_arity = left.arity();
            let right_arity = right.arity();
            let tuple = TupleShape::Pair(right, left);
            let space = set_space(&self.ctx, &piece.domain.params, &tuple);
            let parameters = piece.domain.params.len();
            let mut visible_map = (0..parameters).collect::<Vec<_>>();
            visible_map.extend((0..left_arity).map(|index| parameters + right_arity + index));
            visible_map.extend((0..right_arity).map(|index| parameters + index));
            piece.domain.relation = piece
                .domain
                .relation
                .clone()
                .remap_visible(space, &visible_map);
            piece.domain.tuple = tuple;
            piece.expression = expression;
        }
        self.erase()
    }

    pub fn drop_unused_params(mut self) -> Self {
        for piece in Rc::make_mut(&mut self.pieces) {
            for position in (0..piece.domain.params.len()).rev() {
                if piece.expression.involves_visible(position)
                    || piece.domain.relation.involves_dims(position, 1)
                {
                    continue;
                }
                let expression = qpolynomial_from_piece(&self.ctx, piece)
                    .drop_params(position..position + 1)
                    .expression;
                let domain = Set::<Dyn>::from_core(self.ctx.clone(), piece.domain.clone())
                    .project_out_params(position..=position);
                piece.domain = domain.core.as_ref().clone();
                piece.expression = expression;
            }
        }
        self
    }

    pub fn scale(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = val_native_polynomial(factor.into_val(&self.ctx));
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().scale(factor.clone());
        }
        self
    }

    pub fn scale_down(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = val_native_polynomial(factor.into_val(&self.ctx));
        let Some((numerator, denominator)) = factor.as_constant() else {
            unreachable!("a Val always lowers to a constant polynomial")
        };
        assert!(
            numerator != &0,
            "cannot scale a quasipolynomial down by zero"
        );
        let reciprocal = NativePoly::constant(denominator.clone(), numerator.clone());
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().scale(reciprocal.clone());
        }
        self
    }

    pub fn add_disjoint(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        for left in self.pieces.iter() {
            let left = Set::<S>::from_core(self.ctx.clone(), left.domain.clone());
            for right in other.pieces.iter() {
                let right = Set::<S>::from_core(self.ctx.clone(), right.domain.clone());
                assert!(left.is_disjoint(&right), "piece domains overlap");
            }
        }
        Rc::make_mut(&mut self.pieces).extend(other.pieces.iter().cloned());
        self
    }

    pub fn coalesce(mut self) -> Self {
        let mut pieces = Vec::<PwQPolynomialPiece>::new();
        for piece in self.pieces.iter().cloned() {
            if let Some(existing) = pieces.iter_mut().find(|existing| {
                existing.domain.tuple == piece.domain.tuple
                    && existing.expression == piece.expression
            }) {
                let domain = Set::<S>::from_core(self.ctx.clone(), existing.domain.clone())
                    .union(Set::<S>::from_core(self.ctx.clone(), piece.domain));
                existing.domain = domain.core.as_ref().clone();
            } else {
                pieces.push(piece);
            }
        }
        self.pieces = Rc::new(pieces);
        self
    }

    pub fn intersect_domain(mut self, domain: Set<S>) -> Self {
        self.ctx.assert_same(domain.ctx());
        let pieces = self
            .pieces
            .iter()
            .cloned()
            .map(|mut piece| {
                assert!(
                    piece.domain.tuple == domain.core.tuple,
                    "domain spaces do not match"
                );
                let intersection = Set::<S>::from_core(self.ctx.clone(), piece.domain.clone())
                    .intersect(domain.clone());
                piece.domain = intersection.core.as_ref().clone();
                piece
            })
            .collect();
        self.pieces = Rc::new(pieces);
        self
    }

    pub fn subtract_domain(mut self, domain: Set<S>) -> Self {
        self.ctx.assert_same(domain.ctx());
        for piece in Rc::make_mut(&mut self.pieces) {
            assert!(
                piece.domain.tuple == domain.core.tuple,
                "domain spaces do not match"
            );
            let difference = Set::<S>::from_core(self.ctx.clone(), piece.domain.clone())
                .subtract(domain.clone());
            piece.domain = difference.core.as_ref().clone();
        }
        self
    }

    pub fn gist(mut self, context: &Set<S>) -> Self {
        self.ctx.assert_same(context.ctx());
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = gist_piece_expression(&self.ctx, piece, context.core.as_ref());
            let domain = Set::<S>::from_core(self.ctx.clone(), piece.domain.clone()).gist(context);
            piece.domain = domain.core.as_ref().clone();
            piece.expression = expression;
        }
        self
    }

    pub fn intersect_params(mut self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        for piece in Rc::make_mut(&mut self.pieces) {
            let domain = Set::<S>::from_core(self.ctx.clone(), piece.domain.clone())
                .intersect_params(params.clone());
            piece.domain = (*domain.core).clone();
        }
        self
    }

    pub fn gist_params(mut self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        for piece in Rc::make_mut(&mut self.pieces) {
            let expression = gist_piece_expression(&self.ctx, piece, params.core.as_ref());
            let domain = Set::<S>::from_core(self.ctx.clone(), piece.domain.clone())
                .gist_params(params.clone());
            piece.domain = (*domain.core).clone();
            piece.expression = expression;
        }
        self
    }

    pub fn pow(mut self, exponent: u32) -> Self {
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().pow(exponent);
        }
        self
    }

    pub fn min(&self) -> Val {
        self.extreme(true)
    }

    pub fn max(&self) -> Val {
        self.extreme(false)
    }
    pub fn bound(&self, fold_type: FoldType) -> PwQPolynomialFold<Dyn> {
        if let Some(bound) = self.affine_bound(fold_type) {
            return bound;
        }
        assert_eq!(
            self.dim(SetDim::Param),
            0,
            "non-affine parametric quasipolynomial bounds are not available"
        );
        let value = match fold_type {
            FoldType::Min => self.min(),
            FoldType::Max => self.max(),
        };
        let domain = self.domain().params();
        PwQPolynomialFold::from_pw_qpolynomial(
            fold_type,
            PwQPolynomial::constant_on_domain(domain, value),
        )
    }

    fn affine_bound(&self, fold_type: FoldType) -> Option<PwQPolynomialFold<Dyn>> {
        let mut values = Vec::new();
        for piece in self.pieces.iter() {
            let expression = piece.expression.as_affine()?;
            if piece.domain.params.is_empty() {
                let optimum = crate::aff::optimize_native_affine(
                    &piece.domain.relation,
                    &expression,
                    fold_type == FoldType::Min,
                );
                let value = match optimum {
                    crate::native_relation::AffineOptimum::Empty => continue,
                    crate::native_relation::AffineOptimum::Unbounded => {
                        if fold_type == FoldType::Min {
                            Val::neg_infinity(&self.ctx)
                        } else {
                            Val::infinity(&self.ctx)
                        }
                    }
                    crate::native_relation::AffineOptimum::Optimal(value) => {
                        Val::from_rational(&self.ctx, value)
                    }
                };
                let domain = Set::<S>::from_core(self.ctx.clone(), piece.domain.clone()).params();
                values.push(PwQPolynomial::constant_on_domain(domain, value));
                continue;
            }
            let denominator = expression.coefficients[0].clone();
            if let Some(domain) = crate::aff::parametric_affine_unbounded_domain(
                &self.ctx,
                &piece.domain,
                &expression,
                fold_type == FoldType::Min,
            ) {
                let value = if fold_type == FoldType::Min {
                    Val::neg_infinity(&self.ctx)
                } else {
                    Val::infinity(&self.ctx)
                };
                values.push(PwQPolynomial::constant_on_domain(
                    Set::<Dyn>::from_core(self.ctx.clone(), domain),
                    value,
                ));
            }
            let bound = crate::aff::parametric_affine_optimum(
                &self.ctx,
                &piece.domain,
                &expression,
                fold_type == FoldType::Min,
            );
            let Some(bound) = bound else {
                continue;
            };
            for (domain, expression) in bound.into_native_pieces() {
                let expression =
                    expression.scale(Rational::from((Integer::from(1), denominator.clone())));
                values.push(PwQPolynomial {
                    ctx: self.ctx.clone(),
                    pieces: Rc::new(vec![PwQPolynomialPiece {
                        domain,
                        expression: NativeQPolynomial::from_aff(expression),
                    }]),
                    marker: PhantomData,
                });
            }
        }
        (!values.is_empty()).then(|| PwQPolynomialFold {
            fold_type,
            values: Rc::new(values),
        })
    }
    pub fn min_at_params(&self, parameters: &[Val]) -> Val {
        self.extreme_at_params(parameters, true)
    }

    pub fn max_at_params(&self, parameters: &[Val]) -> Val {
        self.extreme_at_params(parameters, false)
    }

    fn extreme_at_params(&self, parameters: &[Val], minimum: bool) -> Val {
        let mut selected: Option<Rational> = None;
        for piece in self.pieces.iter() {
            if piece.domain.params.len() != parameters.len() {
                return Val::nan(&self.ctx);
            }
            let mut polynomial = qpolynomial_from_piece(&self.ctx, piece);
            for (position, value) in parameters.iter().enumerate().rev() {
                let Some(value) = value.as_integer() else {
                    return Val::nan(&self.ctx);
                };
                polynomial.expression = polynomial.expression.fix_visible_integer(position, &value);
                polynomial = polynomial.drop_params(position..position + 1);
            }
            let mut domain: Set<S> = Set::from_core(self.ctx.clone(), piece.domain.clone());
            for (position, value) in parameters.iter().enumerate().rev() {
                domain = domain
                    .fix(SetDim::Param, position, value.clone())
                    .project_out_params(position..=position);
            }
            if domain.simple_fixed_box_hull().is_none() {
                return if minimum {
                    Val::neg_infinity(&self.ctx)
                } else {
                    Val::infinity(&self.ctx)
                };
            }
            let polynomial: QPolynomial<S> = QPolynomial {
                ctx: self.ctx.clone(),
                params: polynomial.params,
                domain: polynomial.domain,
                expression: polynomial.expression,
                marker: PhantomData,
            };
            let values = self
                .ctx
                .with_max_operations(u64::MAX, |scope| {
                    domain
                        .points(scope)
                        .map(|point| polynomial.eval(&point))
                        .collect::<Vec<_>>()
                })
                .unwrap_or_else(|_| unreachable!("unlimited operation scope cancelled"));
            for value in values {
                let Some((numerator, denominator)) = value.as_fraction() else {
                    continue;
                };
                let value = Rational::from((numerator, denominator));
                if selected.as_ref().is_none_or(|current| {
                    (minimum && value < *current) || (!minimum && value > *current)
                }) {
                    selected = Some(value);
                }
            }
        }
        selected.map_or_else(
            || Val::nan(&self.ctx),
            |value| Val::from_rational(&self.ctx, value),
        )
    }

    fn extreme(&self, minimum: bool) -> Val {
        let mut selected: Option<Rational> = None;
        let mut has_points = false;
        for (domain, polynomial) in self.pieces() {
            let values = self
                .ctx
                .with_max_operations(u64::MAX, |scope| {
                    domain
                        .points(scope)
                        .map(|point| polynomial.eval(&point))
                        .collect::<Vec<_>>()
                })
                .unwrap_or_else(|_| unreachable!("unlimited operation scope cancelled"));
            for value in values {
                has_points = true;
                let Some((numerator, denominator)) = value.as_fraction() else {
                    return Val::nan(&self.ctx);
                };
                let value = Rational::from((numerator, denominator));
                if selected.as_ref().is_none_or(|current| {
                    (minimum && value < *current) || (!minimum && value > *current)
                }) {
                    selected = Some(value);
                }
            }
        }
        if !has_points {
            return Val::zero(&self.ctx);
        }
        selected.map_or_else(
            || Val::nan(&self.ctx),
            |value| Val::from_rational(&self.ctx, value),
        )
    }

    /// Port of `isl_pw_qpolynomial_union_add_` from `isl_pw_templ.c`:
    /// add on intersections and retain the defined expression on each
    /// side of the symmetric difference.
    fn union_add(mut self, rhs: Self) -> Self {
        self.ctx.assert_same(&rhs.ctx);
        let mut pieces = Vec::new();
        for left in self.pieces.iter() {
            let mut remainder = Set::<S>::from_core(self.ctx.clone(), left.domain.clone());
            for right in rhs.pieces.iter() {
                assert!(
                    left.domain.tuple == right.domain.tuple,
                    "domain spaces do not match"
                );
                let right_domain = Set::<S>::from_core(self.ctx.clone(), right.domain.clone());
                let common = Set::<S>::from_core(self.ctx.clone(), left.domain.clone())
                    .intersect(right_domain.clone());
                if !common.is_empty() {
                    pieces.push(PwQPolynomialPiece {
                        domain: common.core.as_ref().clone(),
                        expression: left.expression.clone().add(right.expression.clone()),
                    });
                }
                remainder = remainder.subtract(right_domain);
            }
            if !remainder.is_empty() {
                pieces.push(PwQPolynomialPiece {
                    domain: remainder.core.as_ref().clone(),
                    expression: left.expression.clone(),
                });
            }
        }
        for right in rhs.pieces.iter() {
            let mut remainder = Set::<S>::from_core(self.ctx.clone(), right.domain.clone());
            for left in self.pieces.iter() {
                remainder =
                    remainder.subtract(Set::<S>::from_core(self.ctx.clone(), left.domain.clone()));
            }
            if !remainder.is_empty() {
                pieces.push(PwQPolynomialPiece {
                    domain: remainder.core.as_ref().clone(),
                    expression: right.expression.clone(),
                });
            }
        }
        self.pieces = Rc::new(pieces);
        self.coalesce()
    }

    fn combine(
        mut self,
        rhs: Self,
        operation: fn(NativeQPolynomial, NativeQPolynomial) -> NativeQPolynomial,
    ) -> Self {
        self.ctx.assert_same(&rhs.ctx);
        let mut pieces = Vec::new();
        for left in self.pieces.iter() {
            for right in rhs.pieces.iter() {
                assert!(
                    left.domain.tuple == right.domain.tuple,
                    "domain spaces do not match"
                );
                let domain = Set::<S>::from_core(self.ctx.clone(), left.domain.clone())
                    .intersect(Set::<S>::from_core(self.ctx.clone(), right.domain.clone()));
                if domain.is_empty() {
                    continue;
                }
                pieces.push(PwQPolynomialPiece {
                    domain: domain.core.as_ref().clone(),
                    expression: operation(left.expression.clone(), right.expression.clone()),
                });
            }
        }
        self.pieces = Rc::new(pieces);
        self.coalesce()
    }
}

impl<S: TupleSpec> Parse for PwQPolynomial<S> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let document = parse_polynomial_document(source)?;
        let mut pieces = Vec::new();
        for piece in document.pieces {
            let parsed = ParsedPiece {
                domain: piece.domain,
                range: Some(result_tuple(piece.expression)),
                condition: piece.condition,
            };
            let (domain, expression, formula) = canonicalize_aff_piece(&document.params, parsed)?;
            check_tuple_spec::<S>(ctx, &document.params, &domain)?;
            let arity = domain.arity();
            let expression =
                compile_qpolynomial_expression(ctx, &document.params, &domain, &expression)?
                    .reduce_divisions();
            pieces.push(PwQPolynomialPiece {
                domain: crate::aff::compile_set_core(
                    ctx,
                    &document.params,
                    &domain,
                    &input_formula_to_set(&formula, arity),
                )?,
                expression,
            });
        }
        Ok(Self {
            ctx: ctx.clone(),
            pieces: Rc::new(pieces),
            marker: PhantomData,
        })
    }
}

impl<S: TupleSpec> fmt::Display for PwQPolynomial<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let params = self
            .pieces
            .first()
            .map_or(&[][..], |piece| piece.domain.params.as_slice());
        let prefix = if params.is_empty() {
            String::new()
        } else {
            format!("[{}] -> ", params.join(", "))
        };
        let pieces = self
            .pieces
            .iter()
            .map(|piece| {
                let expression = piece.expression.to_expr();
                format_polynomial_piece(&piece.domain, &expression)
            })
            .collect::<Vec<_>>()
            .join("; ");
        write!(formatter, "{prefix}{{ {pieces} }}")
    }
}

impl<S: TupleSpec> fmt::Debug for PwQPolynomial<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("PwQPolynomial")
            .field(&self.to_string())
            .finish()
    }
}

impl<S: TupleSpec> Add for PwQPolynomial<S> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        self.union_add(rhs)
    }
}

impl<S: TupleSpec> Sub for PwQPolynomial<S> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        self.union_add(-rhs)
    }
}

impl<S: TupleSpec> Mul for PwQPolynomial<S> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self::Output {
        self.combine(rhs, NativeQPolynomial::mul)
    }
}

impl<S: TupleSpec> Neg for PwQPolynomial<S> {
    type Output = Self;
    fn neg(mut self) -> Self::Output {
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().neg();
        }
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FoldType {
    Min,
    Max,
}

#[derive(Clone, Debug)]
struct TermLocalSpace {
    ctx: Context,
    params: Vec<String>,
    domain: TupleShape,
    local_space: LocalSpace,
}

#[derive(Clone, Debug)]
pub struct Term {
    pub coefficient: Val,
    /// Exponents of the parameter and set dimensions, in that order.
    pub exponents: Vec<u32>,
    division_exponents: Vec<u32>,
    parameter_count: usize,
    local: Rc<TermLocalSpace>,
}

impl Term {
    pub fn ctx(&self) -> &Context {
        &self.local.ctx
    }

    pub fn dim(&self, dim: SetDim) -> usize {
        match dim {
            SetDim::Param => self.parameter_count,
            SetDim::Set => self.exponents.len() - self.parameter_count,
        }
    }

    pub fn coefficient(&self) -> Val {
        self.coefficient.clone()
    }

    pub fn exponent(&self, dim: SetDim, position: usize) -> Option<u32> {
        let offset = match dim {
            SetDim::Param => 0,
            SetDim::Set => self.parameter_count,
        };
        (position < self.dim(dim)).then(|| self.exponents[offset + position])
    }

    /// Return the number of local divisions carried by this term.
    pub fn division_count(&self) -> usize {
        self.division_exponents.len()
    }

    /// Return the exponent of local division `position`.
    pub fn division_exponent(&self, position: usize) -> Option<u32> {
        self.division_exponents.get(position).copied()
    }

    /// Return the exact affine definition of local division `position`.
    pub fn division(&self, position: usize) -> Option<crate::Aff<Dyn>> {
        if position >= self.division_count() {
            return None;
        }
        let expression = NativeAff {
            local_space: self.local.local_space.clone(),
            coefficients: self.local.local_space.div_row(position).to_vec(),
        }
        .normalize();
        Some(aff_from_native(
            self.local.ctx.clone(),
            self.local.params.clone(),
            self.local.domain.clone(),
            expression,
        ))
    }
}

fn native_polynomial_terms(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    expression: &NativeQPolynomial,
) -> Vec<Term> {
    let visible_count = expression.local_space.space().total_dim();
    let division_count = expression.local_space.n_div();
    assert_eq!(
        visible_count,
        params.len() + domain.arity(),
        "quasipolynomial local space does not match its domain"
    );
    let local = Rc::new(TermLocalSpace {
        ctx: ctx.clone(),
        params: params.to_vec(),
        domain: domain.clone(),
        local_space: expression.local_space.clone(),
    });
    let mut native_terms = Vec::new();
    expression.poly.collect_terms(
        &mut vec![0; visible_count + division_count],
        &mut native_terms,
    );
    native_terms
        .into_iter()
        .map(|(coefficient, exponents)| Term {
            coefficient: Val::from_rational(ctx, coefficient),
            division_exponents: exponents[visible_count..].to_vec(),
            exponents: exponents[..visible_count].to_vec(),
            parameter_count: params.len(),
            local: local.clone(),
        })
        .collect()
}

fn val_native_polynomial(value: Val) -> NativePoly {
    if value.is_pos_infinity() {
        NativePoly::infinity(false)
    } else if value.is_neg_infinity() {
        NativePoly::infinity(true)
    } else if let Some((numerator, denominator)) = value.as_fraction() {
        NativePoly::constant(numerator, denominator)
    } else {
        NativePoly::nan()
    }
}

fn val_from_native_constant(ctx: &Context, numerator: &Integer, denominator: &Integer) -> Val {
    if denominator != &0 {
        Val::from_rational(
            ctx,
            Rational::from((numerator.clone(), denominator.clone())),
        )
    } else if numerator > &0 {
        Val::infinity(ctx)
    } else if numerator < &0 {
        Val::neg_infinity(ctx)
    } else {
        Val::nan(ctx)
    }
}

fn result_tuple(expression: ParsedExpr) -> ParsedTuple {
    ParsedTuple {
        name: None,
        elements: vec![ParsedTupleElement {
            binding: None,
            expression,
        }],
        nested: None,
    }
}

fn point_values<S: TupleSpec>(point: &Point<S>, params: &[String]) -> BTreeMap<String, Rational> {
    params
        .iter()
        .cloned()
        .zip(point.parameters().map(val_rational))
        .chain(
            point
                .coordinates()
                .enumerate()
                .map(|(index, value)| (input_var(index), val_rational(value))),
        )
        .collect()
}

fn val_rational(value: &Val) -> Rational {
    let (numerator, denominator) = value
        .as_fraction()
        .expect("polynomial evaluation requires finite point coordinates");
    Rational::from((numerator, denominator))
}

fn point_in_set<S: TupleSpec>(point: &Point<S>, set: &Set<S>) -> bool {
    let values = point
        .parameters()
        .chain(point.coordinates())
        .map(|value| {
            value
                .as_integer()
                .expect("set membership requires integer coordinates")
        })
        .collect::<Vec<_>>();
    set.core.relation.contains_visible(&values)
}

fn format_qpolynomial(params: &[String], domain: &TupleShape, expression: &ParsedExpr) -> String {
    let prefix = if params.is_empty() {
        String::new()
    } else {
        format!("[{}] -> ", params.join(", "))
    };
    let mut offset = 0;
    let expression = display_expression(expression, "i", domain.arity());
    format!(
        "{prefix}{{ {} -> {expression} }}",
        domain.format("i", &mut offset)
    )
}

fn format_polynomial_piece(domain: &SetCore, expression: &ParsedExpr) -> String {
    let set = format_set(domain);
    let body = set[set.find('{').unwrap() + 1..set.rfind('}').unwrap()].trim();
    let (tuple, condition) = body
        .split_once(" : ")
        .map_or((body, None), |(tuple, condition)| (tuple, Some(condition)));
    let expression = display_expression(expression, "s", domain.tuple.arity());
    match condition {
        Some(condition) => format!("{tuple} -> {expression} : {condition}"),
        None => format!("{tuple} -> {expression}"),
    }
}

fn format_polynomial_fold_piece(
    domain: &SetCore,
    expressions: &[NativeQPolynomial],
    operation: &str,
) -> String {
    let set = format_set(domain);
    let body = set[set.find('{').unwrap() + 1..set.rfind('}').unwrap()].trim();
    let (tuple, condition) = body
        .split_once(" : ")
        .map_or((body, None), |(tuple, condition)| (tuple, Some(condition)));
    let expressions = expressions
        .iter()
        .map(|expression| {
            display_expression(&expression.to_expr(), "s", domain.tuple.arity()).to_string()
        })
        .collect::<Vec<_>>()
        .join(", ");
    let value = format!("{operation}({expressions})");
    match (domain.tuple.arity(), condition) {
        (0, Some(condition)) => format!("{value} : {condition}"),
        (0, None) => value,
        (_, Some(condition)) => format!("{tuple} -> {value} : {condition}"),
        (_, None) => format!("{tuple} -> {value}"),
    }
}

fn disjoint_fold_cells<S: TupleSpec>(
    fold: &PwQPolynomialFold<S>,
) -> Vec<(SetCore, Vec<NativeQPolynomial>)> {
    let mut cells: Vec<(SetCore, Vec<NativeQPolynomial>)> = Vec::new();
    for piece in fold.values.iter().flat_map(|value| value.pieces.iter()) {
        let mut pending = piece.domain.clone();
        let mut next = Vec::new();
        for (cell, expressions) in cells {
            let intersection = cell
                .relation
                .clone()
                .intersect(piece.domain.relation.clone());
            let cell_only = cell
                .relation
                .clone()
                .subtract(piece.domain.relation.clone());
            pending.relation = pending.relation.clone().subtract(cell.relation.clone());

            if !cell_only.is_empty() {
                let mut domain = cell.clone();
                domain.relation = cell_only;
                next.push((domain, expressions.clone()));
            }
            if !intersection.is_empty() {
                let mut domain = cell;
                domain.relation = intersection;
                let mut overlap_expressions = expressions;
                overlap_expressions.push(piece.expression.clone());
                next.push((domain, overlap_expressions));
            }
        }
        if !pending.relation.is_empty() {
            next.push((pending, vec![piece.expression.clone()]));
        }
        cells = next;
    }
    cells
}

fn display_expression(expression: &ParsedExpr, prefix: &str, arity: usize) -> ParsedExpr {
    let replacements = (0..arity)
        .map(|index| {
            (
                input_var(index),
                ParsedExpr::var(format!("{prefix}{index}")),
            )
        })
        .collect();
    expression.substitute(&replacements)
}

#[must_use]
pub struct QPolynomialFold<S: TupleSpec = Dyn> {
    fold_type: FoldType,
    values: Rc<Vec<QPolynomial<S>>>,
}

impl<S: TupleSpec> Clone for QPolynomialFold<S> {
    fn clone(&self) -> Self {
        Self {
            fold_type: self.fold_type,
            values: self.values.clone(),
        }
    }
}

impl<S: TupleSpec> QPolynomialFold<S> {
    pub fn new(fold_type: FoldType, value: QPolynomial<S>) -> Self {
        Self {
            fold_type,
            values: Rc::new(vec![value]),
        }
    }

    pub fn ctx(&self) -> &Context {
        self.values
            .first()
            .expect("empty quasipolynomial fold has no context")
            .ctx()
    }

    pub fn domain_space(&self) -> Space {
        self.values
            .first()
            .expect("empty quasipolynomial fold has no domain witness")
            .domain_space()
    }

    pub fn space(&self) -> Space {
        self.domain_space()
    }

    pub fn dim(&self, dim: SetDim) -> usize {
        self.values
            .first()
            .expect("empty quasipolynomial fold has no domain witness")
            .dim(dim)
    }

    pub fn fold_type(&self) -> FoldType {
        self.fold_type
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn is_nan(&self) -> bool {
        !self.values.is_empty() && self.values.iter().all(QPolynomial::is_nan)
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.fold_type == other.fold_type
            && self.values.len() == other.values.len()
            && self
                .values
                .iter()
                .all(|left| other.values.iter().any(|right| left.plain_is_equal(right)))
    }

    pub fn fold(mut self, other: Self) -> Self {
        assert_eq!(self.fold_type, other.fold_type, "fold types do not match");
        if let (Some(left), Some(right)) = (self.values.first(), other.values.first()) {
            left.assert_same_space(right);
        }
        Rc::make_mut(&mut self.values).extend(other.values.iter().cloned());
        self
    }

    pub fn scale(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = factor.into_val(self.ctx());
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().scale(factor.clone());
        }
        self
    }

    pub fn scale_down(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = factor.into_val(self.ctx());
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().scale_down(factor.clone());
        }
        self
    }

    pub fn substitute_dim(mut self, position: usize, replacement: &QPolynomial<S>) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().substitute_dim(position, replacement);
        }
        self
    }

    pub fn eval(&self, point: &Point<S>) -> Val {
        select_values(
            self.fold_type,
            self.values.iter().map(|value| value.eval(point)),
            point.ctx(),
        )
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = &QPolynomial<S>> {
        self.values.iter()
    }
}

impl<S: TupleSpec> fmt::Display for QPolynomialFold<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let operation = match self.fold_type {
            FoldType::Min => "min",
            FoldType::Max => "max",
        };
        write!(
            formatter,
            "{operation}({})",
            self.values
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

impl<S: TupleSpec> fmt::Debug for QPolynomialFold<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("QPolynomialFold")
            .field(&self.to_string())
            .finish()
    }
}

#[must_use]
pub struct PwQPolynomialFold<S: TupleSpec = Dyn> {
    fold_type: FoldType,
    values: Rc<Vec<PwQPolynomial<S>>>,
}

impl<S: TupleSpec> Clone for PwQPolynomialFold<S> {
    fn clone(&self) -> Self {
        Self {
            fold_type: self.fold_type,
            values: self.values.clone(),
        }
    }
}

impl<S: TupleSpec> PwQPolynomialFold<S> {
    pub fn from_pw_qpolynomial(fold_type: FoldType, value: PwQPolynomial<S>) -> Self {
        Self {
            fold_type,
            values: Rc::new(vec![value]),
        }
    }

    pub fn from_qpolynomial_fold(value: QPolynomialFold<S>) -> Self {
        let fold_type = value.fold_type;
        let values = value
            .values
            .iter()
            .cloned()
            .map(PwQPolynomial::from_qpolynomial)
            .collect();
        Self {
            fold_type,
            values: Rc::new(values),
        }
    }

    pub fn into_qpolynomial_fold(self) -> Option<QPolynomialFold<S>> {
        let values = self
            .values
            .iter()
            .cloned()
            .map(PwQPolynomial::into_qpolynomial)
            .collect::<Option<Vec<_>>>()?;
        Some(QPolynomialFold {
            fold_type: self.fold_type,
            values: Rc::new(values),
        })
    }

    pub fn ctx(&self) -> &Context {
        self.values
            .first()
            .expect("empty piecewise fold has no context")
            .ctx()
    }

    pub fn domain_space(&self) -> Space {
        self.domain().space()
    }

    pub fn space(&self) -> Space {
        self.domain_space()
    }

    pub fn dim(&self, dim: SetDim) -> usize {
        self.domain().dim(dim)
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = &PwQPolynomial<S>> {
        self.values.iter()
    }

    pub fn size(&self) -> usize {
        self.values.len()
    }

    pub fn is_zero(&self) -> bool {
        !self.values.is_empty() && self.values.iter().all(PwQPolynomial::is_zero)
    }

    pub fn involves_nan(&self) -> bool {
        self.values.iter().any(PwQPolynomial::involves_nan)
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.fold_type == other.fold_type
            && self.values.len() == other.values.len()
            && self
                .values
                .iter()
                .all(|left| other.values.iter().any(|right| left.plain_is_equal(right)))
    }

    pub fn fold_type(&self) -> FoldType {
        self.fold_type
    }

    pub fn fold(mut self, other: Self) -> Self {
        assert_eq!(self.fold_type, other.fold_type, "fold types do not match");
        Rc::make_mut(&mut self.values).extend(other.values.iter().cloned());
        self
    }

    pub fn add(self, other: Self) -> Self {
        assert_eq!(self.fold_type, other.fold_type, "fold types do not match");
        let values = self
            .values
            .iter()
            .flat_map(|left| {
                other
                    .values
                    .iter()
                    .map(move |right| left.clone() + right.clone())
            })
            .collect();
        Self {
            fold_type: self.fold_type,
            values: Rc::new(values),
        }
    }

    pub fn add_disjoint(mut self, other: Self) -> Self {
        assert_eq!(self.fold_type, other.fold_type, "fold types do not match");
        Rc::make_mut(&mut self.values).extend(other.values.iter().cloned());
        self
    }

    pub fn coalesce(mut self) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().coalesce();
        }
        self
    }

    pub fn intersect_domain(mut self, domain: Set<S>) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().intersect_domain(domain.clone());
        }
        self
    }

    pub fn subtract_domain(mut self, domain: Set<S>) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().subtract_domain(domain.clone());
        }
        self
    }

    pub fn gist(mut self, context: &Set<S>) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().gist(context);
        }
        self
    }

    pub fn intersect_params(mut self, params: Set<Dyn>) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().intersect_params(params.clone());
        }
        self
    }

    pub fn gist_params(mut self, params: Set<Dyn>) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().gist_params(params.clone());
        }
        self
    }

    pub fn drop_unused_params(mut self) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().drop_unused_params();
        }
        self
    }

    pub fn scale(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = factor.into_val(self.ctx());
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().scale(factor.clone());
        }
        self
    }

    pub fn scale_down(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = factor.into_val(self.ctx());
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().scale_down(factor.clone());
        }
        self
    }

    pub fn domain(&self) -> Set<S> {
        let mut values = self.values.iter();
        let first = values
            .next()
            .expect("empty piecewise fold has no domain")
            .domain();
        values.fold(first, |domain, value| domain.union(value.domain()))
    }

    pub fn eval(&self, point: &Point<S>) -> Val {
        select_values(
            self.fold_type,
            self.values
                .iter()
                .map(|value| value.eval(point))
                .filter(|value| !value.is_nan()),
            point.ctx(),
        )
    }

    pub fn min(&self) -> Val {
        select_values(
            FoldType::Min,
            self.values.iter().map(PwQPolynomial::min),
            self.values
                .first()
                .expect("empty fold has no context")
                .ctx(),
        )
    }

    pub fn max(&self) -> Val {
        select_values(
            FoldType::Max,
            self.values.iter().map(PwQPolynomial::max),
            self.values
                .first()
                .expect("empty fold has no context")
                .ctx(),
        )
    }

    pub fn n_pieces(&self) -> usize {
        self.values.iter().map(PwQPolynomial::n_pieces).sum()
    }
}

impl<S: TupleSpec> fmt::Display for PwQPolynomialFold<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let operation = match self.fold_type {
            FoldType::Min => "min",
            FoldType::Max => "max",
        };
        let cells = disjoint_fold_cells(self);
        let params = cells
            .first()
            .map_or(&[][..], |(domain, _)| domain.params.as_slice());
        let prefix = if params.is_empty() {
            String::new()
        } else {
            format!("[{}] -> ", params.join(", "))
        };
        let pieces = cells
            .iter()
            .map(|(domain, expressions)| {
                format_polynomial_fold_piece(domain, expressions, operation)
            })
            .collect::<Vec<_>>()
            .join("; ");
        write!(formatter, "{prefix}{{ {pieces} }}")
    }
}

impl<S: TupleSpec> fmt::Debug for PwQPolynomialFold<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("PwQPolynomialFold")
            .field(&self.to_string())
            .finish()
    }
}

#[must_use]
pub struct UnionPwQPolynomial<S: TupleSpec = Dyn> {
    ctx: Context,
    values: Rc<Vec<PwQPolynomial<S>>>,
}

impl<S: TupleSpec> Clone for UnionPwQPolynomial<S> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            values: self.values.clone(),
        }
    }
}

impl<S: TupleSpec> UnionPwQPolynomial<S> {
    pub fn empty_in(ctx: &Context) -> Self {
        Self {
            ctx: ctx.clone(),
            values: Rc::new(Vec::new()),
        }
    }

    pub fn from_pw_qpolynomial(value: PwQPolynomial<S>) -> Self {
        Self {
            ctx: value.ctx().clone(),
            values: Rc::new(vec![value]),
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn space(&self) -> Space {
        self.values
            .first()
            .map_or_else(|| Space::params(&self.ctx, 0), PwQPolynomial::domain_space)
    }

    pub fn dim(&self, dim: SetDim) -> usize {
        self.values.first().map_or(0, |value| value.dim(dim))
    }

    pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize> {
        self.values
            .first()
            .and_then(|value| value.find_dim_by_name(dim, name))
    }

    pub fn domain(&self) -> UnionSet<S> {
        self.values
            .iter()
            .fold(UnionSet::empty_in(&self.ctx), |domain, value| {
                domain.union(value.domain().into_union())
            })
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = &PwQPolynomial<S>> {
        self.values.iter()
    }

    pub fn n_pw_qpolynomials(&self) -> usize {
        self.values.len()
    }

    pub fn extract(&self, space: &Space) -> Option<PwQPolynomial<S>> {
        self.ctx.assert_same(space.ctx());
        self.values
            .iter()
            .find(|value| value.domain_space() == *space)
            .cloned()
    }

    pub fn eval(&self, point: &Point<S>) -> Val {
        self.ctx.assert_same(point.ctx());
        let space = point.space();
        self.values
            .iter()
            .find(|value| value.domain_space() == space)
            .map_or_else(|| Val::nan(&self.ctx), |value| value.eval(point))
    }

    pub fn into_pw_qpolynomial(self) -> Option<PwQPolynomial<S>> {
        (self.values.len() == 1).then(|| self.values[0].clone())
    }

    pub fn add_pw_qpolynomial(mut self, value: PwQPolynomial<S>) -> Self {
        self.ctx.assert_same(value.ctx());
        if let Some(existing) = Rc::make_mut(&mut self.values)
            .iter_mut()
            .find(|existing| existing.domain_space() == value.domain_space())
        {
            *existing = existing.clone() + value;
        } else {
            Rc::make_mut(&mut self.values).push(value);
        }
        self
    }

    pub fn coalesce(mut self) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().coalesce();
        }
        self
    }

    pub fn drop_unused_params(mut self) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().drop_unused_params();
        }
        self
    }

    pub fn align_params(mut self, names: &[String]) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().align_params(names);
        }
        self
    }

    pub fn intersect_params(mut self, params: Set<Dyn>) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().intersect_params(params.clone());
        }
        self
    }

    pub fn gist_params(mut self, params: Set<Dyn>) -> Self {
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().gist_params(params.clone());
        }
        self
    }

    pub fn bound(&self, fold_type: FoldType) -> UnionPwQPolynomialFold<S> {
        UnionPwQPolynomialFold::from_union_pw_qpolynomial(fold_type, self.clone())
    }

    pub fn involves_nan(&self) -> bool {
        self.values.iter().any(PwQPolynomial::involves_nan)
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        self.values.len() == other.values.len()
            && self
                .values
                .iter()
                .all(|left| other.values.iter().any(|right| left.plain_is_equal(right)))
    }

    pub fn intersect_domain(mut self, domain: &UnionSet<S>) -> Self {
        self.ctx.assert_same(domain.ctx());
        let mut values = Vec::new();
        for value in self.values.iter() {
            if let Some(context) = domain
                .sets()
                .find(|set| set.space() == value.domain_space())
            {
                values.push(value.clone().intersect_domain(context));
            }
        }
        self.values = Rc::new(values);
        self
    }

    pub fn subtract_domain(mut self, domain: &UnionSet<S>) -> Self {
        self.ctx.assert_same(domain.ctx());
        let values = Rc::make_mut(&mut self.values);
        for value in values {
            if let Some(context) = domain
                .sets()
                .find(|set| set.space() == value.domain_space())
            {
                *value = value.clone().subtract_domain(context);
            }
        }
        self
    }

    pub fn scale(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = factor.into_val(&self.ctx);
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().scale(factor.clone());
        }
        self
    }

    pub fn scale_down(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = factor.into_val(&self.ctx);
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().scale_down(factor.clone());
        }
        self
    }

    pub fn erase(self) -> UnionPwQPolynomial<Dyn> {
        UnionPwQPolynomial {
            ctx: self.ctx,
            values: Rc::new(
                self.values
                    .iter()
                    .cloned()
                    .map(PwQPolynomial::erase)
                    .collect(),
            ),
        }
    }

    pub fn assume_role<R: 'static>(self) -> UnionPwQPolynomial<crate::Role<R>> {
        UnionPwQPolynomial {
            ctx: self.ctx,
            values: Rc::new(
                self.values
                    .iter()
                    .cloned()
                    .map(PwQPolynomial::assume_role)
                    .collect(),
            ),
        }
    }

    pub fn widen_roles(self) -> UnionPwQPolynomial<S::Weakened> {
        UnionPwQPolynomial {
            ctx: self.ctx,
            values: Rc::new(
                self.values
                    .iter()
                    .cloned()
                    .map(PwQPolynomial::widen_roles)
                    .collect(),
            ),
        }
    }

    fn combine(
        self,
        other: Self,
        operation: impl Fn(PwQPolynomial<S>, PwQPolynomial<S>) -> PwQPolynomial<S>,
    ) -> Self {
        self.ctx.assert_same(&other.ctx);
        let mut values = Vec::new();
        for left in self.values.iter() {
            if let Some(right) = other
                .values
                .iter()
                .find(|right| right.domain_space() == left.domain_space())
            {
                values.push(operation(left.clone(), right.clone()));
            }
        }
        Self {
            ctx: self.ctx,
            values: Rc::new(values),
        }
    }
}

impl<S: TupleSpec> Parse for UnionPwQPolynomial<S> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let parsed: PwQPolynomial<S> = PwQPolynomial::parse(ctx, source)?;
        let mut values: Vec<PwQPolynomial<S>> = Vec::new();
        for piece in parsed.pieces.iter().cloned() {
            if let Some(value) = values.iter_mut().find(|value| {
                value.pieces.first().is_some_and(|first| {
                    first.domain.params == piece.domain.params
                        && first.domain.tuple == piece.domain.tuple
                })
            }) {
                Rc::make_mut(&mut value.pieces).push(piece);
            } else {
                values.push(PwQPolynomial {
                    ctx: ctx.clone(),
                    pieces: Rc::new(vec![piece]),
                    marker: PhantomData,
                });
            }
        }
        Ok(Self {
            ctx: ctx.clone(),
            values: Rc::new(values),
        })
    }
}

impl<S: TupleSpec> Add for UnionPwQPolynomial<S> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        self.combine(rhs, Add::add)
    }
}

impl<S: TupleSpec> Sub for UnionPwQPolynomial<S> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        self.combine(rhs, Sub::sub)
    }
}

impl<S: TupleSpec> Mul for UnionPwQPolynomial<S> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self::Output {
        self.combine(rhs, Mul::mul)
    }
}

impl<S: TupleSpec> Neg for UnionPwQPolynomial<S> {
    type Output = Self;
    fn neg(mut self) -> Self::Output {
        for value in Rc::make_mut(&mut self.values) {
            *value = -value.clone();
        }
        self
    }
}

impl<S: TupleSpec> fmt::Display for UnionPwQPolynomial<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let pieces = self
            .values
            .iter()
            .flat_map(|value| value.pieces.iter())
            .map(|piece| {
                let expression = piece.expression.to_expr();
                format_polynomial_piece(&piece.domain, &expression)
            })
            .collect::<Vec<_>>()
            .join("; ");
        write!(formatter, "{{ {pieces} }}")
    }
}

impl<S: TupleSpec> fmt::Debug for UnionPwQPolynomial<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("UnionPwQPolynomial")
            .field(&self.to_string())
            .finish()
    }
}

#[must_use]
pub struct UnionPwQPolynomialFold<S: TupleSpec = Dyn> {
    ctx: Context,
    fold_type: FoldType,
    values: Rc<Vec<PwQPolynomialFold<S>>>,
}

impl<S: TupleSpec> Clone for UnionPwQPolynomialFold<S> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            fold_type: self.fold_type,
            values: self.values.clone(),
        }
    }
}

impl<S: TupleSpec> UnionPwQPolynomialFold<S> {
    pub fn from_union_pw_qpolynomial(fold_type: FoldType, value: UnionPwQPolynomial<S>) -> Self {
        let values = value
            .values
            .iter()
            .cloned()
            .map(|value| PwQPolynomialFold::from_pw_qpolynomial(fold_type, value))
            .collect();
        Self {
            ctx: value.ctx,
            fold_type,
            values: Rc::new(values),
        }
    }

    pub fn from_pw_qpolynomial_fold(value: PwQPolynomialFold<S>) -> Self {
        Self {
            ctx: value.ctx().clone(),
            fold_type: value.fold_type(),
            values: Rc::new(vec![value]),
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn fold_type(&self) -> FoldType {
        self.fold_type
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = &PwQPolynomialFold<S>> {
        self.values.iter()
    }

    pub fn n_pw_qpolynomial_folds(&self) -> usize {
        self.values.len()
    }

    pub fn domain(&self) -> UnionSet<S> {
        self.values
            .iter()
            .fold(UnionSet::empty_in(&self.ctx), |domain, value| {
                domain.union(value.domain().into_union())
            })
    }

    pub fn fold(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert_eq!(self.fold_type, other.fold_type, "fold types do not match");
        for incoming in other.values.iter() {
            if let Some(existing) = Rc::make_mut(&mut self.values)
                .iter_mut()
                .find(|existing| existing.domain_space() == incoming.domain_space())
            {
                *existing = existing.clone().fold(incoming.clone());
            } else {
                Rc::make_mut(&mut self.values).push(incoming.clone());
            }
        }
        self
    }

    pub fn eval(&self, point: &Point<S>) -> Val {
        self.ctx.assert_same(point.ctx());
        let space = point.space();
        self.values
            .iter()
            .find(|value| value.domain_space() == space)
            .map_or_else(|| Val::nan(&self.ctx), |value| value.eval(point))
    }

    pub fn involves_nan(&self) -> bool {
        self.values.iter().any(PwQPolynomialFold::involves_nan)
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.fold_type == other.fold_type
            && self.values.len() == other.values.len()
            && self
                .values
                .iter()
                .all(|left| other.values.iter().any(|right| left.plain_is_equal(right)))
    }

    pub fn intersect_domain(mut self, domain: &UnionSet<S>) -> Self {
        self.ctx.assert_same(domain.ctx());
        let mut values = Vec::new();
        for value in self.values.iter() {
            if let Some(context) = domain
                .sets()
                .find(|set| set.space() == value.domain_space())
            {
                values.push(value.clone().intersect_domain(context));
            }
        }
        self.values = Rc::new(values);
        self
    }

    pub fn subtract_domain(mut self, domain: &UnionSet<S>) -> Self {
        self.ctx.assert_same(domain.ctx());
        for value in Rc::make_mut(&mut self.values) {
            if let Some(context) = domain
                .sets()
                .find(|set| set.space() == value.domain_space())
            {
                *value = value.clone().subtract_domain(context);
            }
        }
        self
    }

    pub fn scale(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = factor.into_val(&self.ctx);
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().scale(factor.clone());
        }
        self
    }

    pub fn scale_down(mut self, factor: impl crate::IntoVal) -> Self {
        let factor = factor.into_val(&self.ctx);
        for value in Rc::make_mut(&mut self.values) {
            *value = value.clone().scale_down(factor.clone());
        }
        self
    }
}

impl<S: TupleSpec> fmt::Display for UnionPwQPolynomialFold<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let operation = match self.fold_type {
            FoldType::Min => "min",
            FoldType::Max => "max",
        };
        write!(
            formatter,
            "{operation}({})",
            self.values
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

impl<S: TupleSpec> fmt::Debug for UnionPwQPolynomialFold<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("UnionPwQPolynomialFold")
            .field(&self.to_string())
            .finish()
    }
}

fn select_values(fold_type: FoldType, values: impl IntoIterator<Item = Val>, ctx: &Context) -> Val {
    values
        .into_iter()
        .filter(|value| !value.is_nan())
        .reduce(|left, right| {
            let ordering = left.partial_cmp(&right);
            if matches!(
                (fold_type, ordering),
                (FoldType::Min, Some(std::cmp::Ordering::Greater))
                    | (FoldType::Max, Some(std::cmp::Ordering::Less))
            ) {
                right
            } else {
                left
            }
        })
        .unwrap_or_else(|| Val::nan(ctx))
}
