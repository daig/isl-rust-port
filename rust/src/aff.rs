use crate::basic_map::BasicMapData;
use crate::ctx::{Context, Parse, ParseError};
use crate::formula::{CompareOp, ParsedDocument, ParsedExpr, ParsedFormula, ParsedPiece};
use crate::int::{IntMatrix, IntVec, eliminate_seq, last_non_zero, normalize_division_row};
use crate::native_relation::{AffineOptimum, RelationData};
use crate::relation::{
    MapCore, SetCore, TupleShape, align_params, flatten_elements, input_var, set_var,
    shape_from_parsed,
};
use crate::sample::{IntegerLpResult, maximize_integer, minimize_integer};
use crate::tuple::{Dyn, TupleSpec};
use crate::{
    AffCoeffDim, Id, IntoVal, LocalSpace, Set, Space, SpaceDim, SpaceTuple, UnionMap, Val,
};
use rug::{Integer, Rational};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NativeAff {
    pub(crate) local_space: LocalSpace,
    pub(crate) coefficients: Vec<Integer>,
}

impl NativeAff {
    fn zero(local_space: LocalSpace) -> Self {
        let mut coefficients =
            vec![Integer::from(0); 2 + local_space.space().total_dim() + local_space.n_div()];
        coefficients[0] = Integer::from(1);
        Self {
            local_space,
            coefficients,
        }
    }

    fn nan(local_space: LocalSpace) -> Self {
        Self {
            coefficients: vec![
                Integer::from(0);
                2 + local_space.space().total_dim() + local_space.n_div()
            ],
            local_space,
        }
    }

    fn from_rational(local_space: LocalSpace, value: Rational) -> Self {
        let mut result = Self::zero(local_space);
        result.coefficients[0] = value.denom().clone();
        result.coefficients[1] = value.numer().clone();
        result
    }

    fn is_nan(&self) -> bool {
        self.coefficients[0] == 0
    }

    pub(crate) fn normalize(mut self) -> Self {
        if self.is_nan() {
            self.coefficients.fill(Integer::from(0));
            return self;
        }
        let mut gcd = Integer::from(0);
        for coefficient in &self.coefficients {
            gcd.gcd_mut(coefficient);
        }
        if gcd > 1 {
            for coefficient in &mut self.coefficients {
                *coefficient /= &gcd;
            }
        }
        if self.coefficients[0] < 0 {
            for coefficient in &mut self.coefficients {
                *coefficient = -coefficient.clone();
            }
        }
        self
    }

    /// Port of `isl_aff_substitute_equalities_lifted`.
    ///
    /// `equalities` uses each local division as an additional visible
    /// dimension after the affine domain dimensions.
    fn substitute_equalities_lifted(mut self, equalities: &BasicMapData) -> Self {
        if self.is_nan() {
            return self;
        }
        let visible = self.visible_count();
        let divisions = self.local_space.n_div();
        assert_eq!(
            equalities.space().total_dim(),
            visible + divisions,
            "lifted equality space does not match affine local space"
        );
        let mut div_rows = (0..divisions)
            .map(|position| self.local_space.div_row(position).to_vec())
            .collect::<Vec<_>>();
        for equality in 0..equalities.equality_count() {
            let row = equalities.equalities().row(equality);
            let Some(pivot) = last_non_zero(row) else {
                continue;
            };
            if pivot == 0 {
                continue;
            }
            let factor = eliminate_seq(&mut self.coefficients[1..], row, pivot);
            self.coefficients[0] *= factor;
            for definition in &mut div_rows {
                if definition[1 + pivot] == 0 {
                    continue;
                }
                let factor = eliminate_seq(&mut definition[1..], row, pivot);
                definition[0] *= factor;
                normalize_division_row(definition);
            }
        }
        self.local_space = LocalSpace::from_divs(
            self.local_space.space().clone(),
            if div_rows.is_empty() {
                IntMatrix::zero(0, 2 + visible)
            } else {
                IntMatrix::from_rows(div_rows)
            },
        );
        self.normalize()
    }

    fn visible_count(&self) -> usize {
        self.local_space.space().total_dim()
    }

    fn is_constant(&self) -> bool {
        !self.is_nan()
            && self.coefficients[2..]
                .iter()
                .all(|coefficient| coefficient == &0)
    }

    fn constant(&self) -> Option<Rational> {
        self.is_constant()
            .then(|| Rational::from((self.coefficients[1].clone(), self.coefficients[0].clone())))
    }

    fn coefficient_offset(&self, dim: AffCoeffDim, position: usize) -> usize {
        let parameters = self.local_space.dim(AffCoeffDim::Param);
        let inputs = self.local_space.dim(AffCoeffDim::In);
        match dim {
            AffCoeffDim::Param => {
                assert!(position < parameters, "parameter position out of bounds");
                2 + position
            }
            AffCoeffDim::In => {
                assert!(position < inputs, "input position out of bounds");
                2 + parameters + position
            }
            AffCoeffDim::Div => {
                assert!(
                    position < self.local_space.n_div(),
                    "division position out of bounds"
                );
                2 + parameters + inputs + position
            }
        }
    }

    fn set_coefficient(mut self, dim: AffCoeffDim, position: usize, value: Rational) -> Self {
        if self.is_nan() {
            return self;
        }
        let offset = self.coefficient_offset(dim, position);
        if self.coefficients[0] == *value.denom() {
            self.coefficients[offset] = value.numer().clone();
        } else {
            let denominator = self.coefficients[0].clone();
            for coefficient in &mut self.coefficients[1..] {
                *coefficient *= value.denom();
            }
            self.coefficients[offset] = value.numer().clone() * denominator;
            self.coefficients[0] *= value.denom();
        }
        self.normalize()
    }

    fn expand_divs(&self, local_space: LocalSpace, expansion: &[usize]) -> Self {
        let visible = self.visible_count();
        let mut coefficients = vec![Integer::from(0); 2 + visible + local_space.n_div()];
        coefficients[..2 + visible].clone_from_slice(&self.coefficients[..2 + visible]);
        for (source, &target) in expansion.iter().enumerate() {
            coefficients[2 + visible + target] += self.coefficients[2 + visible + source].clone();
        }
        Self {
            local_space,
            coefficients,
        }
    }

    fn merge(self, other: Self) -> (Self, Self) {
        assert_eq!(
            self.local_space.space(),
            other.local_space.space(),
            "affine spaces do not match"
        );
        let (local_space, left, right) = self
            .local_space
            .clone()
            .merge_divs(other.local_space.clone());
        (
            self.expand_divs(local_space.clone(), &left),
            other.expand_divs(local_space, &right),
        )
    }

    fn add(self, other: Self) -> Self {
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        let (mut left, right) = self.merge(other);
        let left_denominator = left.coefficients[0].clone();
        let right_denominator = right.coefficients[0].clone();
        for position in 1..left.coefficients.len() {
            left.coefficients[position] = left.coefficients[position].clone() * &right_denominator
                + right.coefficients[position].clone() * &left_denominator;
        }
        left.coefficients[0] *= right_denominator;
        left.normalize()
    }

    fn sub(self, other: Self) -> Self {
        self.add(other.neg())
    }

    fn neg(mut self) -> Self {
        if !self.is_nan() {
            for coefficient in &mut self.coefficients[1..] {
                *coefficient = -coefficient.clone();
            }
        }
        self
    }

    pub(crate) fn scale(mut self, factor: Rational) -> Self {
        if self.is_nan() {
            return self;
        }
        if factor == 0 {
            self.coefficients[0] = Integer::from(1);
            self.coefficients[1..].fill(Integer::from(0));
            return self;
        }
        for coefficient in &mut self.coefficients[1..] {
            *coefficient *= factor.numer();
        }
        self.coefficients[0] *= factor.denom();
        self.normalize()
    }

    fn floor(mut self) -> Self {
        use rug::ops::DivRounding;
        if self.is_nan() || self.coefficients[0] == 1 {
            return self;
        }
        if self.is_constant() {
            self.coefficients[1] = self.coefficients[1]
                .clone()
                .div_floor(self.coefficients[0].clone());
            self.coefficients[0] = Integer::from(1);
            return self;
        }
        let denominator = self.coefficients[0].clone();
        let half = denominator.clone().div_floor(Integer::from(2));
        let mut definition = self.coefficients.clone();
        let mut quotient = Vec::with_capacity(self.coefficients.len() + 1);
        quotient.push(Integer::from(1));
        for position in 1..self.coefficients.len() {
            let mut remainder = self.coefficients[position].clone() % &denominator;
            if remainder < 0 {
                remainder += &denominator;
            }
            let mut value = self.coefficients[position]
                .clone()
                .div_floor(denominator.clone());
            if remainder > half {
                remainder -= &denominator;
                value += 1;
            }
            definition[position] = remainder;
            quotient.push(value);
        }
        self.local_space = self
            .local_space
            .add_div(crate::int::IntVec::from_values(definition));
        quotient.push(Integer::from(1));
        self.coefficients = quotient;
        self.normalize()
    }

    fn modulo(self, modulus: Integer) -> Self {
        assert!(modulus > 0, "modulus must be positive");
        let quotient = self
            .clone()
            .scale(Rational::from((1, modulus.clone())))
            .floor();
        self.sub(quotient.scale(Rational::from(modulus)))
    }

    fn remap_visible(self, space: Space, visible_map: &[usize]) -> Self {
        let divisions = self.local_space.n_div();
        let mut coefficients = vec![Integer::from(0); 2 + space.total_dim() + divisions];
        coefficients[0] = self.coefficients[0].clone();
        coefficients[1] = self.coefficients[1].clone();
        for (source, &target) in visible_map.iter().enumerate() {
            coefficients[2 + target] += self.coefficients[2 + source].clone();
        }
        for division in 0..divisions {
            coefficients[2 + space.total_dim() + division] =
                self.coefficients[2 + self.visible_count() + division].clone();
        }
        Self {
            local_space: self.local_space.remap_visible(space, visible_map),
            coefficients,
        }
    }

    fn depends_on_parameter(&self, position: usize) -> bool {
        let parameters = self.local_space.dim(AffCoeffDim::Param);
        assert!(position < parameters, "parameter position out of bounds");
        if self.coefficients[2 + position] != 0 {
            return true;
        }
        let divisions = self.local_space.n_div();
        let visible = self.visible_count();
        let mut used = (0..divisions)
            .map(|division| self.coefficients[2 + visible + division] != 0)
            .collect::<Vec<_>>();
        for division in (0..divisions).rev() {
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

    fn drop_parameter(mut self, position: usize) -> Self {
        assert!(
            !self.depends_on_parameter(position),
            "cannot drop a parameter used by an affine expression"
        );
        self.coefficients.remove(2 + position);
        self.local_space = self
            .local_space
            .drop_dims(AffCoeffDim::Param, position..position + 1);
        self
    }

    fn evaluate(&self, visible: &[Rational]) -> Option<Rational> {
        if self.is_nan() || visible.len() != self.visible_count() {
            return None;
        }
        let mut values = visible.to_vec();
        for division in 0..self.local_space.n_div() {
            let row = self.local_space.div_row(division);
            if row[0] <= 0 {
                return None;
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
        let mut numerator = Rational::from(self.coefficients[1].clone());
        for (coefficient, value) in self.coefficients[2..].iter().zip(values) {
            numerator += Rational::from(coefficient.clone()) * value;
        }
        Some(numerator / Rational::from(self.coefficients[0].clone()))
    }
}

#[derive(Clone)]
struct AffCore {
    params: Vec<String>,
    domain: TupleShape,
    expression: NativeAff,
}

pub(crate) fn aff_from_native(
    ctx: Context,
    params: Vec<String>,
    domain: TupleShape,
    expression: NativeAff,
) -> Aff<Dyn> {
    Aff::from_core(
        ctx,
        AffCore {
            params,
            domain,
            expression,
        },
    )
}

fn native_aff_from_val(local_space: LocalSpace, value: Val) -> NativeAff {
    let (numerator, denominator) = value
        .as_fraction()
        .unwrap_or_else(|| panic!("affine coefficients must be finite"));
    NativeAff::from_rational(local_space, Rational::from((numerator, denominator)))
}

fn checked_affine_scalar(value: Val, positive: bool, integer: bool) -> Rational {
    let (numerator, denominator) = value
        .as_fraction()
        .unwrap_or_else(|| panic!("affine coefficients must be finite"));
    if positive {
        assert!(
            numerator > 0,
            "affine scale-down factors and moduli must be positive"
        );
    }
    if integer {
        assert_eq!(denominator, 1, "affine modulo requires an integer modulus");
    }
    Rational::from((numerator, denominator))
}

fn align_native_aff(
    ctx: &Context,
    expression: NativeAff,
    source_params: &[String],
    domain: &TupleShape,
    target_params: &[String],
) -> NativeAff {
    if source_params == target_params {
        return expression;
    }
    let space = crate::relation::set_space(ctx, target_params, domain);
    let mut visible_map = Vec::with_capacity(source_params.len() + domain.arity());
    for parameter in source_params {
        visible_map.push(
            target_params
                .iter()
                .position(|candidate| candidate == parameter)
                .unwrap_or_else(|| panic!("aligned parameter set dropped {parameter}")),
        );
    }
    visible_map.extend((0..domain.arity()).map(|position| target_params.len() + position));
    expression.remap_visible(space, &visible_map)
}

fn native_aff_comparison(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    left: NativeAff,
    right: NativeAff,
    op: CompareOp,
) -> RelationData {
    let difference = left.sub(right);
    if difference.is_nan() {
        return RelationData::empty(crate::relation::set_space(ctx, params, domain));
    }
    let mut row = difference.coefficients[1..].to_vec();
    let mut base = BasicMapData::from_local_space(difference.local_space.clone());
    match op {
        CompareOp::Eq => {
            base.add_equality(crate::int::IntVec::from_values(row));
            RelationData::from_basic(base)
        }
        CompareOp::Ne => {
            let mut positive = row.clone();
            positive[0] -= 1;
            let mut negative = row;
            for value in &mut negative {
                *value = -value.clone();
            }
            negative[0] -= 1;
            let mut positive_part = base.clone();
            positive_part.add_inequality(crate::int::IntVec::from_values(positive));
            base.add_inequality(crate::int::IntVec::from_values(negative));
            RelationData::from_basic(positive_part).union(RelationData::from_basic(base))
        }
        CompareOp::Ge | CompareOp::Gt => {
            if op == CompareOp::Gt {
                row[0] -= 1;
            }
            base.add_inequality(crate::int::IntVec::from_values(row));
            RelationData::from_basic(base)
        }
        CompareOp::Le | CompareOp::Lt => {
            for value in &mut row {
                *value = -value.clone();
            }
            if op == CompareOp::Lt {
                row[0] -= 1;
            }
            base.add_inequality(crate::int::IntVec::from_values(row));
            RelationData::from_basic(base)
        }
    }
}

pub(crate) fn optimize_native_affine(
    relation: &RelationData,
    expression: &NativeAff,
    minimum: bool,
) -> AffineOptimum {
    if expression.is_nan() {
        return AffineOptimum::Empty;
    }
    assert_eq!(
        relation.space(),
        expression.local_space.space(),
        "affine domain space does not match expression space"
    );
    let mut selected: Option<Rational> = None;
    for part in relation.parts() {
        let mut domain_part = part.clone();
        domain_part.order_divisions();
        let mut affine_part = BasicMapData::from_local_space(expression.local_space.clone());
        affine_part.order_divisions();
        let (divisions, _, affine_expansion) =
            crate::int::merge_div_matrices(domain_part.divisions(), affine_part.divisions());
        let combined = domain_part.intersect(affine_part);
        let visible = relation.space().total_dim();
        let mut objective = vec![Integer::from(0); 1 + visible + divisions.rows()];
        objective[..1 + visible].clone_from_slice(&expression.coefficients[1..2 + visible]);
        for (source, &target) in affine_expansion.iter().enumerate() {
            objective[1 + visible + target] +=
                expression.coefficients[2 + visible + source].clone();
        }
        let optimum = if minimum {
            minimize_integer(&combined, &objective)
        } else {
            maximize_integer(&combined, &objective)
        };
        match optimum {
            IntegerLpResult::Empty => {}
            IntegerLpResult::Unbounded => return AffineOptimum::Unbounded,
            IntegerLpResult::Optimal { value, .. } => {
                let value = Rational::from((value, expression.coefficients[0].clone()));
                if selected.as_ref().is_none_or(|current| {
                    (minimum && value < *current) || (!minimum && value > *current)
                }) {
                    selected = Some(value);
                }
            }
        }
    }
    selected.map_or(AffineOptimum::Empty, AffineOptimum::Optimal)
}

pub(crate) fn parametric_affine_unbounded_domain(
    ctx: &Context,
    domain: &SetCore,
    expression: &NativeAff,
    minimum: bool,
) -> Option<SetCore> {
    let parameters = domain.params.len();
    let variables = domain.tuple.arity();
    let mut unbounded = Vec::new();
    for part in domain.relation.parts() {
        let mut domain_part = part.clone();
        domain_part.order_divisions();
        let mut affine_part = BasicMapData::from_local_space(expression.local_space.clone());
        affine_part.order_divisions();
        let (divisions, _, affine_expansion) =
            crate::int::merge_div_matrices(domain_part.divisions(), affine_part.divisions());
        let combined = domain_part.intersect(affine_part);
        let visible = domain.relation.space().total_dim();
        let mut objective = vec![Integer::from(0); 1 + visible + divisions.rows()];
        objective[1..1 + visible].clone_from_slice(&expression.coefficients[2..2 + visible]);
        for (source, &target) in affine_expansion.iter().enumerate() {
            objective[1 + visible + target] += &expression.coefficients[2 + visible + source];
        }
        let cone = combined.recession_cone(parameters);
        let optimum = if minimum {
            minimize_integer(&cone, &objective)
        } else {
            maximize_integer(&cone, &objective)
        };
        if optimum != IntegerLpResult::Unbounded {
            continue;
        }
        unbounded.push(
            RelationData::from_basic(part.clone())
                .project_out(SpaceDim::Set, 0, variables)
                .compute_divisions()
                .reset_space(crate::relation::set_space(
                    ctx,
                    &domain.params,
                    &TupleShape::Flat {
                        name: None,
                        arity: 0,
                    },
                )),
        );
    }
    let relation = unbounded.into_iter().reduce(RelationData::union)?;
    Some(SetCore {
        params: domain.params.clone(),
        tuple: TupleShape::Flat {
            name: None,
            arity: 0,
        },
        relation,
    })
}

/// Affine specialization of `isl_pw_qpolynomial_bound`
/// (`isl_bound.c:486-493`).  The graph is projected onto the parameter
/// fiber and `RelationData::lex_extreme` computes the exact integer optimum.
pub(crate) fn parametric_affine_optimum(
    ctx: &Context,
    domain: &SetCore,
    expression: &NativeAff,
    minimum: bool,
) -> Option<PwAff<Dyn>> {
    let parameters = domain.params.len();
    let variables = domain.tuple.arity();
    let original_visible = parameters + variables;
    let expanded_space = domain.relation.space().clone().add_dims(SpaceDim::Set, 1);
    let visible_map = (0..original_visible).collect::<Vec<_>>();
    let expanded_domain = domain
        .relation
        .clone()
        .remap_visible(expanded_space.clone(), &visible_map);
    let expanded_expression = expression
        .clone()
        .remap_visible(expanded_space, &visible_map);
    let mut graph_parts = Vec::with_capacity(expanded_domain.parts().len());
    for part in expanded_domain.parts() {
        let mut domain_part = part.clone();
        domain_part.order_divisions();
        let mut affine_part =
            BasicMapData::from_local_space(expanded_expression.local_space.clone());
        affine_part.order_divisions();
        let (divisions, _, affine_expansion) =
            crate::int::merge_div_matrices(domain_part.divisions(), affine_part.divisions());
        let mut combined = domain_part.intersect(affine_part);
        let mut equality = vec![Integer::from(0); 1 + original_visible + 1 + divisions.rows()];
        equality[0] = expanded_expression.coefficients[1].clone();
        equality[1..1 + original_visible]
            .clone_from_slice(&expanded_expression.coefficients[2..2 + original_visible]);
        equality[1 + original_visible] = Integer::from(-1);
        for (source, &target) in affine_expansion.iter().enumerate() {
            equality[1 + original_visible + 1 + target] +=
                &expanded_expression.coefficients[2 + original_visible + 1 + source];
        }
        combined.add_equality(IntVec::from_values(equality));
        graph_parts.push(combined);
    }
    let graph_space = domain.relation.space().clone().add_dims(SpaceDim::Set, 1);
    let relation = graph_parts
        .into_iter()
        .map(RelationData::from_basic)
        .reduce(RelationData::union)
        .unwrap_or_else(|| RelationData::empty(graph_space))
        .project_out(SpaceDim::Set, 0, variables)
        .lex_extreme(&[parameters], parameters, minimum)
        .reset_space(crate::relation::map_space(
            ctx,
            &domain.params,
            &TupleShape::Flat {
                name: None,
                arity: 0,
            },
            &TupleShape::Flat {
                name: None,
                arity: 1,
            },
        ));
    let map = crate::Map::<Dyn, Dyn>::from_core(
        ctx.clone(),
        MapCore {
            params: domain.params.clone(),
            domain: TupleShape::Flat {
                name: None,
                arity: 0,
            },
            range: TupleShape::Flat {
                name: None,
                arity: 1,
            },
            relation,
        },
    );
    PwMultiAff::from_map_graph(map).map(|multi| multi.at(0))
}

fn native_aff_variable(local_space: LocalSpace, dim: AffCoeffDim, position: usize) -> NativeAff {
    NativeAff::zero(local_space).set_coefficient(dim, position, Rational::from(1))
}

fn compose_native_aff(
    ctx: &Context,
    outer: &NativeAff,
    outer_params: &[String],
    pullbacks: &[NativeAff],
    pullback_params: &[String],
    target_domain: &TupleShape,
) -> (Vec<String>, NativeAff) {
    let params = align_params(outer_params, pullback_params);
    let target_space = crate::relation::set_space(ctx, &params, target_domain);
    let target_local_space = LocalSpace::new(target_space);
    let pullbacks = pullbacks
        .iter()
        .cloned()
        .map(|expression| {
            align_native_aff(ctx, expression, pullback_params, target_domain, &params)
        })
        .collect::<Vec<_>>();
    assert_eq!(
        pullbacks.len(),
        outer.local_space.dim(AffCoeffDim::In),
        "pullback component count does not match affine domain"
    );

    let add_linear_terms = |coefficients: &[Integer], prior_divisions: &[NativeAff]| -> NativeAff {
        let mut result = NativeAff::from_rational(
            target_local_space.clone(),
            Rational::from(coefficients[0].clone()),
        );
        let outer_parameter_count = outer_params.len();
        for (position, coefficient) in coefficients[1..1 + outer_parameter_count]
            .iter()
            .enumerate()
        {
            if coefficient == &0 {
                continue;
            }
            let target = params
                .iter()
                .position(|candidate| candidate == &outer_params[position])
                .expect("aligned parameter set dropped an outer parameter");
            result = result.add(
                native_aff_variable(target_local_space.clone(), AffCoeffDim::Param, target)
                    .scale(Rational::from(coefficient.clone())),
            );
        }
        let input_base = 1 + outer_parameter_count;
        for (position, coefficient) in coefficients[input_base..input_base + pullbacks.len()]
            .iter()
            .enumerate()
        {
            if coefficient != &0 {
                result = result.add(
                    pullbacks[position]
                        .clone()
                        .scale(Rational::from(coefficient.clone())),
                );
            }
        }
        let division_base = input_base + pullbacks.len();
        for (position, coefficient) in coefficients[division_base..]
            .iter()
            .take(prior_divisions.len())
            .enumerate()
        {
            if coefficient != &0 {
                result = result.add(
                    prior_divisions[position]
                        .clone()
                        .scale(Rational::from(coefficient.clone())),
                );
            }
        }
        result
    };

    let mut divisions = Vec::with_capacity(outer.local_space.n_div());
    for position in 0..outer.local_space.n_div() {
        let row = outer.local_space.div_row(position);
        assert!(row[0] > 0, "cannot pull back an unknown local division");
        let division = add_linear_terms(&row[1..], &divisions)
            .scale(Rational::from((Integer::from(1), row[0].clone())))
            .floor();
        divisions.push(division);
    }
    let expression = add_linear_terms(&outer.coefficients[1..], &divisions).scale(Rational::from(
        (Integer::from(1), outer.coefficients[0].clone()),
    ));
    (params, expression)
}

pub(crate) fn compile_aff_expression(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    expression: &ParsedExpr,
) -> Result<NativeAff, ParseError> {
    fn compile(
        expression: &ParsedExpr,
        params: &[String],
        domain: &TupleShape,
        local_space: &LocalSpace,
    ) -> Result<NativeAff, ParseError> {
        let error = || ParseError::new(0, "expression is not affine");
        Ok(match expression {
            ParsedExpr::Const(value) => {
                NativeAff::from_rational(local_space.clone(), Rational::from(value.clone()))
            }
            ParsedExpr::Var(name) => {
                if let Some(position) = params.iter().position(|parameter| parameter == name) {
                    native_aff_variable(local_space.clone(), AffCoeffDim::Param, position)
                } else if let Some(position) = name
                    .strip_prefix("@in")
                    .and_then(|value| value.parse::<usize>().ok())
                {
                    if position >= domain.arity() {
                        return Err(error());
                    }
                    native_aff_variable(local_space.clone(), AffCoeffDim::In, position)
                } else {
                    return Err(error());
                }
            }
            ParsedExpr::Add(left, right) => compile(left, params, domain, local_space)?
                .add(compile(right, params, domain, local_space)?),
            ParsedExpr::Sub(left, right) => compile(left, params, domain, local_space)?
                .sub(compile(right, params, domain, local_space)?),
            ParsedExpr::Neg(value) => compile(value, params, domain, local_space)?.neg(),
            ParsedExpr::Mul(left, right) => {
                let left = compile(left, params, domain, local_space)?;
                let right = compile(right, params, domain, local_space)?;
                if let Some(value) = left.constant() {
                    right.scale(value)
                } else if let Some(value) = right.constant() {
                    left.scale(value)
                } else {
                    return Err(error());
                }
            }
            ParsedExpr::ExactDiv(left, right) => {
                let left = compile(left, params, domain, local_space)?;
                let divisor = compile(right, params, domain, local_space)?
                    .constant()
                    .filter(|value| value != &0)
                    .ok_or_else(error)?;
                left.scale(divisor.recip())
            }
            ParsedExpr::FloorDiv(left, right) => {
                let left = compile(left, params, domain, local_space)?;
                let divisor = compile(right, params, domain, local_space)?
                    .constant()
                    .filter(|value| value != &0)
                    .ok_or_else(error)?;
                left.scale(divisor.recip()).floor()
            }
            ParsedExpr::Mod(left, right) => {
                let left = compile(left, params, domain, local_space)?;
                let modulus = compile(right, params, domain, local_space)?
                    .constant()
                    .filter(|value| value > &0 && value.denom() == &1)
                    .ok_or_else(error)?;
                left.modulo(modulus.numer().clone())
            }
            ParsedExpr::NaN => NativeAff::nan(local_space.clone()),
            ParsedExpr::Min(_) | ParsedExpr::Max(_) | ParsedExpr::Wildcard => return Err(error()),
        })
    }

    compile(
        expression,
        params,
        domain,
        &LocalSpace::new(crate::relation::set_space(ctx, params, domain)),
    )
}

/// Port of `isl_local_space_lift_set`: lift a context through every local
/// division and return the affine hull used by affine and quasipolynomial
/// equality substitution.
pub(crate) fn lifted_context_affine_hull(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    local_space: &LocalSpace,
    context: &SetCore,
) -> BasicMapData {
    let visible = params.len() + domain.arity();
    let divisions = local_space.n_div();
    let lifted_space = Space::set(ctx, params.len(), domain.arity() + divisions);
    let mut visible_map = context
        .params
        .iter()
        .map(|name| {
            params
                .iter()
                .position(|candidate| candidate == name)
                .expect("affine context contains an unaligned parameter")
        })
        .collect::<Vec<_>>();
    assert!(
        context.tuple.arity() == 0 || context.tuple.arity() == domain.arity(),
        "affine gist context has an incompatible domain"
    );
    visible_map.extend((0..context.tuple.arity()).map(|position| params.len() + position));
    let mut lifted = context
        .relation
        .clone()
        .remap_visible(lifted_space.clone(), &visible_map);

    if divisions != 0 {
        let mut division_domain = BasicMapData::universe(lifted_space);
        for division in 0..divisions {
            let definition = local_space.div_row(division);
            if definition[0] <= 0 {
                continue;
            }
            let mut lower = vec![Integer::from(0); 1 + visible + divisions];
            lower[0] = definition[1].clone();
            lower[1..1 + visible].clone_from_slice(&definition[2..2 + visible]);
            lower[1 + visible..1 + visible + division]
                .clone_from_slice(&definition[2 + visible..2 + visible + division]);
            lower[1 + visible + division] = -definition[0].clone();

            let mut upper = lower.iter().map(|value| -value.clone()).collect::<Vec<_>>();
            upper[0] += &definition[0];
            upper[0] -= 1;
            division_domain.add_inequality(IntVec::from_values(lower));
            division_domain.add_inequality(IntVec::from_values(upper));
        }
        lifted = lifted.intersect(RelationData::from_basic(division_domain));
    }
    lifted.affine_hull()
}

/// Port of `isl_aff_gist` and `isl_aff_gist_params` through
/// `isl_local_space_lift_set`, `isl_set_affine_hull` and
/// `isl_aff_substitute_equalities_lifted`.
fn gist_native_aff(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    expression: NativeAff,
    context: &SetCore,
) -> NativeAff {
    let equalities =
        lifted_context_affine_hull(ctx, params, domain, &expression.local_space, context);
    expression.substitute_equalities_lifted(&equalities)
}

fn check_set_spec<S: TupleSpec>(
    ctx: &Context,
    params: &[String],
    tuple: &TupleShape,
) -> Result<(), ParseError> {
    let space = crate::relation::set_space(ctx, params, tuple);
    if S::matches(&space, SpaceTuple::Set) {
        Ok(())
    } else {
        Err(ParseError::new(
            0,
            format!("tuple does not match {:?}", S::expectation()),
        ))
    }
}

fn check_map_specs<D: TupleSpec, R: TupleSpec>(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    range: &TupleShape,
) -> Result<(), ParseError> {
    let space = crate::relation::map_space(ctx, params, domain, range);
    if D::matches(&space, SpaceTuple::In) && R::matches(&space, SpaceTuple::Out) {
        Ok(())
    } else {
        Err(ParseError::new(
            0,
            format!(
                "tuples do not match domain {:?} and range {:?}",
                D::expectation(),
                R::expectation()
            ),
        ))
    }
}

#[must_use]
pub struct Aff<D: TupleSpec = Dyn> {
    ctx: Context,
    core: Rc<AffCore>,
    marker: PhantomData<D>,
}

impl<D: TupleSpec> Clone for Aff<D> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            core: self.core.clone(),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec> Aff<D> {
    fn from_core(ctx: Context, core: AffCore) -> Self {
        Self {
            ctx,
            core: Rc::new(core),
            marker: PhantomData,
        }
    }

    pub fn zero_on_domain(local_space: LocalSpace) -> Self {
        Self::constant_on_domain(local_space, 0)
    }

    pub fn constant_on_domain(local_space: LocalSpace, value: impl IntoVal) -> Self {
        assert!(
            local_space.space().is_set(),
            "affine local spaces require a set space"
        );
        let ctx = local_space.space().ctx().clone();
        let (params, domain) = domain_from_space(local_space.space());
        let expression = native_aff_from_val(local_space, value.into_val(&ctx));
        Self::from_core(
            ctx,
            AffCore {
                params,
                domain,
                expression,
            },
        )
    }
    pub fn zero_on_domain_space(space: Space) -> Self {
        Self::zero_on_domain(LocalSpace::new(space))
    }

    pub fn var_on_domain(local_space: LocalSpace, dim: AffCoeffDim, position: usize) -> Self {
        assert!(
            local_space.space().is_set(),
            "affine local spaces require a set space"
        );
        let ctx = local_space.space().ctx().clone();
        let (params, domain) = domain_from_space(local_space.space());
        let expression = native_aff_variable(local_space, dim, position);
        Self::from_core(
            ctx,
            AffCore {
                params,
                domain,
                expression,
            },
        )
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn domain_space(&self) -> Space {
        crate::relation::set_space(&self.ctx, &self.core.params, &self.core.domain)
    }

    pub fn dim(&self, dim: AffCoeffDim) -> usize {
        match dim {
            AffCoeffDim::Param => self.core.params.len(),
            AffCoeffDim::In => self.core.domain.arity(),
            AffCoeffDim::Div => self.core.expression.local_space.n_div(),
        }
    }

    pub fn erase(self) -> Aff<Dyn> {
        Aff {
            ctx: self.ctx,
            core: self.core,
            marker: PhantomData,
        }
    }

    pub fn assume_role<R: 'static>(self) -> Aff<crate::Role<R>> {
        Aff {
            ctx: self.ctx,
            core: self.core,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> Aff<D::Weakened> {
        Aff {
            ctx: self.ctx,
            core: self.core,
            marker: PhantomData,
        }
    }

    pub fn add(mut self, other: Self) -> Self {
        self.assert_compatible(&other);
        let params = align_params(&self.core.params, &other.core.params);
        let left = align_native_aff(
            &self.ctx,
            self.core.expression.clone(),
            &self.core.params,
            &self.core.domain,
            &params,
        );
        let right = align_native_aff(
            &self.ctx,
            other.core.expression.clone(),
            &other.core.params,
            &other.core.domain,
            &params,
        );
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.expression = left.add(right);
        self
    }

    pub fn sub(mut self, other: Self) -> Self {
        self.assert_compatible(&other);
        let params = align_params(&self.core.params, &other.core.params);
        let left = align_native_aff(
            &self.ctx,
            self.core.expression.clone(),
            &self.core.params,
            &self.core.domain,
            &params,
        );
        let right = align_native_aff(
            &self.ctx,
            other.core.expression.clone(),
            &other.core.params,
            &other.core.domain,
            &params,
        );
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.expression = left.sub(right);
        self
    }

    pub fn neg(mut self) -> Self {
        Rc::make_mut(&mut self.core).expression = self.core.expression.clone().neg();
        self
    }

    pub fn scale(mut self, value: impl IntoVal) -> Self {
        let scalar = checked_affine_scalar(value.into_val(&self.ctx), false, false);
        Rc::make_mut(&mut self.core).expression = self.core.expression.clone().scale(scalar);
        self
    }

    pub fn scale_down(mut self, value: impl IntoVal) -> Self {
        let scalar = checked_affine_scalar(value.into_val(&self.ctx), true, false);
        Rc::make_mut(&mut self.core).expression =
            self.core.expression.clone().scale(scalar.recip());
        self
    }
    pub fn add_constant(mut self, value: impl IntoVal) -> Self {
        let constant = checked_affine_scalar(value.into_val(&self.ctx), false, false);
        let local_space = self.core.expression.local_space.clone();
        Rc::make_mut(&mut self.core).expression = self
            .core
            .expression
            .clone()
            .add(NativeAff::from_rational(local_space, constant));
        self
    }

    pub fn modulo(mut self, value: impl IntoVal) -> Self {
        let modulus = checked_affine_scalar(value.into_val(&self.ctx), true, true);
        Rc::make_mut(&mut self.core).expression =
            self.core.expression.clone().modulo(modulus.numer().clone());
        self
    }

    pub fn mul(self, other: Self) -> Self {
        self.assert_compatible(&other);
        if let Some(value) = self.core.expression.constant() {
            return other.scale(Val::from_rational(&self.ctx, value));
        }
        let value = other
            .core
            .expression
            .constant()
            .unwrap_or_else(|| panic!("affine multiplication requires a constant operand"));
        let ctx = self.ctx.clone();
        self.scale(Val::from_rational(&ctx, value))
    }

    pub fn div(mut self, other: Self) -> Self {
        self.assert_compatible(&other);
        let params = align_params(&self.core.params, &other.core.params);
        let expression = align_native_aff(
            &self.ctx,
            self.core.expression.clone(),
            &self.core.params,
            &self.core.domain,
            &params,
        );
        let divisor = other
            .core
            .expression
            .constant()
            .unwrap_or_else(|| panic!("affine division requires a constant divisor"));
        let expression = if divisor == 0 {
            NativeAff::nan(expression.local_space.clone())
        } else {
            expression.scale(divisor.recip())
        };
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.expression = expression;
        self
    }

    pub fn domain_reverse(mut self) -> Aff<Dyn> {
        let (domain, input_replacements, _) = reversed_domain(&self.core.domain);
        let space = crate::relation::set_space(&self.ctx, &self.core.params, &domain);
        let mut visible_map = (0..self.core.params.len()).collect::<Vec<_>>();
        visible_map.extend((0..self.core.domain.arity()).map(|position| {
            let target = input_replacements
                .get(&input_var(position))
                .expect("domain reversal dropped an input dimension");
            self.core.params.len()
                + target
                    .strip_prefix("@in")
                    .and_then(|value| value.parse::<usize>().ok())
                    .expect("domain reversal produced an invalid input dimension")
        }));
        let expression = self
            .core
            .expression
            .clone()
            .remap_visible(space, &visible_map);
        let core = Rc::make_mut(&mut self.core);
        core.domain = domain;
        core.expression = expression;
        Aff {
            ctx: self.ctx,
            core: self.core,
            marker: PhantomData,
        }
    }

    pub fn bind_id(self, id: Id) -> Set<Dyn> {
        self.ctx.assert_same(id.ctx());
        bind_affine_piece(
            &self.ctx,
            PwAffPiece {
                domain: SetCore {
                    params: self.core.params.clone(),
                    tuple: self.core.domain.clone(),
                    relation: RelationData::universe(crate::relation::set_space(
                        &self.ctx,
                        &self.core.params,
                        &self.core.domain,
                    )),
                },
                expression: self.core.expression.clone(),
            },
            &id,
        )
    }

    pub fn gist(mut self, context: &Set<D>) -> Self {
        self.ctx.assert_same(context.ctx());
        assert!(
            self.core.domain == context.core.tuple,
            "affine domains do not match"
        );
        let params = align_params(&self.core.params, &context.core.params);
        let expression = align_native_aff(
            &self.ctx,
            self.core.expression.clone(),
            &self.core.params,
            &self.core.domain,
            &params,
        );
        let context_tuple = context.core.tuple.clone();
        let context_relation = context.core.relation.clone().align_parameters(
            &context.core.params,
            &params,
            crate::relation::set_space(&self.ctx, &params, &context.core.tuple),
        );
        let context_core = SetCore {
            params: params.clone(),
            tuple: context_tuple,
            relation: context_relation,
        };
        let expression = gist_native_aff(
            &self.ctx,
            &params,
            &self.core.domain,
            expression,
            &context_core,
        );
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.expression = expression;
        self
    }

    pub fn gist_params(mut self, context: &Set<Dyn>) -> Self {
        self.ctx.assert_same(context.ctx());
        assert_eq!(
            context.core.tuple.arity(),
            0,
            "parameter context must be zero-dimensional"
        );
        let params = align_params(&self.core.params, &context.core.params);
        let expression = align_native_aff(
            &self.ctx,
            self.core.expression.clone(),
            &self.core.params,
            &self.core.domain,
            &params,
        );
        let expression = gist_native_aff(
            &self.ctx,
            &params,
            &self.core.domain,
            expression,
            context.core.as_ref(),
        );
        let core = Rc::make_mut(&mut self.core);
        core.params = params;
        core.expression = expression;
        self
    }

    pub fn pullback_multi_aff<T: TupleSpec>(self, pullback: MultiAff<T, D>) -> Aff<T> {
        self.ctx.assert_same(&pullback.ctx);
        assert!(
            self.core.domain == pullback.range,
            "pullback range does not match affine domain"
        );
        let (params, expression) = compose_native_aff(
            &self.ctx,
            &self.core.expression,
            &self.core.params,
            pullback.expressions.as_ref(),
            &pullback.params,
            &pullback.domain,
        );
        Aff::from_core(
            self.ctx,
            AffCore {
                params,
                domain: pullback.domain,
                expression,
            },
        )
    }

    pub fn floor(mut self) -> Self {
        Rc::make_mut(&mut self.core).expression = self.core.expression.clone().floor();
        self
    }
    pub fn ceil(self) -> Self {
        self.neg().floor().neg()
    }

    pub fn constant(&self) -> Option<Val> {
        self.core
            .expression
            .constant()
            .map(|value| Val::from_rational(&self.ctx, value))
    }

    pub fn is_constant(&self) -> bool {
        self.core.expression.is_constant()
    }

    pub fn involves_nan(&self) -> bool {
        self.core.expression.is_nan()
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.assert_compatible(other);
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        let params = align_params(&self.core.params, &other.core.params);
        let left = align_native_aff(
            &self.ctx,
            self.core.expression.clone(),
            &self.core.params,
            &self.core.domain,
            &params,
        );
        let right = align_native_aff(
            &self.ctx,
            other.core.expression.clone(),
            &other.core.params,
            &other.core.domain,
            &params,
        );
        left.sub(right).coefficients[1..]
            .iter()
            .all(|coefficient| coefficient == &0)
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        !self.involves_nan()
            && !other.involves_nan()
            && self.ctx.same(&other.ctx)
            && self.core.params == other.core.params
            && self.core.domain == other.core.domain
            && self.core.expression == other.core.expression
    }

    pub fn le_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Le)
    }

    pub fn lt_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Lt)
    }

    pub fn ge_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Ge)
    }

    pub fn gt_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Gt)
    }

    pub fn eq_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Eq)
    }

    pub fn ne_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Ne)
    }

    fn compare_set(self, other: Self, op: CompareOp) -> Set<D> {
        self.assert_compatible(&other);
        let params = align_params(&self.core.params, &other.core.params);
        let left = align_native_aff(
            &self.ctx,
            self.core.expression.clone(),
            &self.core.params,
            &self.core.domain,
            &params,
        );
        let right = align_native_aff(
            &self.ctx,
            other.core.expression.clone(),
            &other.core.params,
            &other.core.domain,
            &params,
        );
        let relation =
            native_aff_comparison(&self.ctx, &params, &self.core.domain, left, right, op);
        Set::from_core(
            self.ctx,
            SetCore {
                params,
                tuple: self.core.domain.clone(),
                relation,
            },
        )
    }

    pub fn to_pw_aff(self) -> PwAff<D> {
        PwAff {
            ctx: self.ctx.clone(),
            pieces: Rc::new(vec![PwAffPiece {
                domain: SetCore {
                    params: self.core.params.clone(),
                    tuple: self.core.domain.clone(),
                    relation: RelationData::universe(crate::relation::set_space(
                        &self.ctx,
                        &self.core.params,
                        &self.core.domain,
                    )),
                },
                expression: self.core.expression.clone(),
            }]),
            marker: PhantomData,
        }
    }

    pub fn eval(&self, point: &crate::Point<D>) -> Val {
        self.ctx.assert_same(point.ctx());
        assert_eq!(
            self.domain_space(),
            point.space(),
            "affine and point spaces do not match"
        );
        let bindings = aff_point_values(point, &self.core.params);
        let visible = self
            .core
            .params
            .iter()
            .map(|name| bindings.get(name))
            .chain((0..self.core.domain.arity()).map(|position| bindings.get(&input_var(position))))
            .collect::<Option<Vec<_>>>()
            .expect("affine and point parameter names do not match")
            .into_iter()
            .cloned()
            .collect::<Vec<_>>();
        self.core.expression.evaluate(&visible).map_or_else(
            || Val::nan(&self.ctx),
            |value| Val::from_rational(&self.ctx, value),
        )
    }

    fn assert_compatible(&self, other: &Self) {
        self.ctx.assert_same(&other.ctx);
        assert!(
            self.core.domain == other.core.domain,
            "affine domains do not match"
        );
    }
}

impl Aff<Dyn> {
    pub fn try_exact<T: crate::TupleSchema>(
        self,
    ) -> Result<Aff<crate::Exact<T>>, crate::TupleCheckError<Self>> {
        let space = self.domain_space();
        if T::matches(&space, SpaceTuple::Set) {
            Ok(Aff {
                ctx: self.ctx,
                core: self.core,
                marker: PhantomData,
            })
        } else {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(std::any::type_name::<T>()),
                actual_name: space.tuple_name(SpaceTuple::Set).map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(SpaceTuple::Set),
            })
        }
    }
}

impl<R: 'static> Aff<crate::Role<R>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<Aff<crate::Fixed<R, N>>, crate::TupleCheckError<Self>> {
        let space = self.domain_space();
        if space.tuple_dim(SpaceTuple::Set) == N {
            Ok(Aff {
                ctx: self.ctx,
                core: self.core,
                marker: PhantomData,
            })
        } else {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(N),
                actual_name: space.tuple_name(SpaceTuple::Set).map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(SpaceTuple::Set),
            })
        }
    }
}

impl<D: TupleSpec> Parse for Aff<D> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let ParsedDocument { params, mut pieces } = crate::formula::parse_document(source)?;

        if pieces.len() != 1 {
            return Err(ParseError::new(0, "expected one affine expression"));
        }
        let (domain, expression, condition) = canonicalize_aff_piece(&params, pieces.remove(0))?;
        check_set_spec::<D>(ctx, &params, &domain)?;
        if condition != ParsedFormula::True {
            return Err(ParseError::new(
                0,
                "an Aff cannot have a piece condition; use PwAff",
            ));
        }
        let expression = compile_aff_expression(ctx, &params, &domain, &expression)?;
        Ok(Self::from_core(
            ctx.clone(),
            AffCore {
                params,
                domain,
                expression,
            },
        ))
    }
}

impl<D: TupleSpec> fmt::Display for Aff<D> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_aff_core(&self.core))
    }
}

impl<D: TupleSpec> fmt::Debug for Aff<D> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

impl<D: TupleSpec> Add for Aff<D> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        Aff::add(self, rhs)
    }
}

impl<D: TupleSpec> Sub for Aff<D> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        Aff::sub(self, rhs)
    }
}

impl<D: TupleSpec> Mul for Aff<D> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self::Output {
        Aff::mul(self, rhs)
    }
}

impl<D: TupleSpec> Div for Aff<D> {
    type Output = Self;
    fn div(self, rhs: Self) -> Self::Output {
        Aff::div(self, rhs)
    }
}

impl<D: TupleSpec> Neg for Aff<D> {
    type Output = Self;
    fn neg(self) -> Self::Output {
        Aff::neg(self)
    }
}

#[derive(Clone)]
struct PwAffPiece {
    domain: SetCore,
    expression: NativeAff,
}

#[must_use]
pub struct PwAff<D: TupleSpec = Dyn> {
    ctx: Context,
    pieces: Rc<Vec<PwAffPiece>>,
    marker: PhantomData<D>,
}

impl<D: TupleSpec> Clone for PwAff<D> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            pieces: self.pieces.clone(),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec> PwAff<D> {
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn erase(self) -> PwAff<Dyn> {
        PwAff {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }

    pub fn assume_role<R: 'static>(self) -> PwAff<crate::Role<R>> {
        PwAff {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> PwAff<D::Weakened> {
        PwAff {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }
    pub fn from_aff(value: Aff<D>) -> Self {
        value.to_pw_aff()
    }
    pub fn gist_params(mut self, context: &Set<Dyn>) -> Self {
        self.ctx.assert_same(context.ctx());
        assert_eq!(
            context.core.tuple.arity(),
            0,
            "parameter context must be zero-dimensional"
        );
        for piece in Rc::make_mut(&mut self.pieces) {
            let domain = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                .gist_params(context.clone());
            let params = domain.core.params.clone();
            piece.expression = align_native_aff(
                &self.ctx,
                piece.expression.clone(),
                &piece.domain.params,
                &piece.domain.tuple,
                &params,
            );
            piece.domain = domain.core.as_ref().clone();
        }
        self
    }

    pub fn as_aff(&self) -> Option<Aff<D>> {
        let piece = self.pieces.first()?;
        if self.pieces.len() != 1 || !piece.domain.relation.is_plain_universe() {
            return None;
        }
        Some(Aff::from_core(
            self.ctx.clone(),
            AffCore {
                params: piece.domain.params.clone(),
                domain: piece.domain.tuple.clone(),
                expression: piece.expression.clone(),
            },
        ))
    }

    pub fn space(&self) -> Space {
        self.domain().space()
    }

    pub fn domain(&self) -> Set<D> {
        let mut pieces = self.pieces.iter();
        let first = pieces
            .next()
            .expect("piecewise affine expression has no pieces");
        pieces.fold(
            Set::from_core(self.ctx.clone(), first.domain.clone()),
            |domain, piece| domain.union(Set::from_core(self.ctx.clone(), piece.domain.clone())),
        )
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<D>, Aff<D>)> + '_ {
        self.pieces.iter().map(|piece| {
            (
                Set::from_core(self.ctx.clone(), piece.domain.clone()),
                Aff::from_core(
                    self.ctx.clone(),
                    AffCore {
                        params: piece.domain.params.clone(),
                        domain: piece.domain.tuple.clone(),
                        expression: piece.expression.clone(),
                    },
                ),
            )
        })
    }

    pub(crate) fn into_native_pieces(self) -> Vec<(SetCore, NativeAff)> {
        self.pieces
            .iter()
            .map(|piece| (piece.domain.clone(), piece.expression.clone()))
            .collect()
    }
    pub fn involves_nan(&self) -> bool {
        self.pieces.iter().any(|piece| piece.expression.is_nan())
    }

    pub fn add(mut self, other: Self) -> Self {
        self.combine(other, NativeAff::add);
        self
    }

    pub fn sub(mut self, other: Self) -> Self {
        self.combine(other, NativeAff::sub);
        self
    }

    pub fn mul(mut self, other: Self) -> Self {
        self.combine(other, |left, right| {
            if let Some(value) = left.constant() {
                right.scale(value)
            } else if let Some(value) = right.constant() {
                left.scale(value)
            } else {
                panic!("piecewise affine multiplication requires a constant operand")
            }
        });
        self
    }

    pub fn div(mut self, other: Self) -> Self {
        self.combine(other, |left, right| {
            let divisor = right
                .constant()
                .unwrap_or_else(|| panic!("piecewise affine division requires a constant divisor"));
            if divisor == 0 {
                NativeAff::nan(left.local_space.clone())
            } else {
                left.scale(divisor.recip())
            }
        });
        self
    }

    pub fn trunc_div(self, other: Self) -> Self {
        self.trunc_division(other, false)
    }

    pub fn trunc_rem(self, other: Self) -> Self {
        self.trunc_division(other, true)
    }

    fn trunc_division(self, other: Self, remainder: bool) -> Self {
        assert!(
            other
                .pieces
                .iter()
                .all(|piece| piece.expression.is_constant()),
            "second argument should be a piecewise constant"
        );
        let quotient_source = self.clone().div(other.clone());
        let zero = quotient_source.clone().scale(0);
        let nonnegative = quotient_source.clone().ge_set(zero);
        let quotient = nonnegative
            .indicator_function()
            .cond(quotient_source.clone().floor(), quotient_source.ceil());
        if remainder {
            self.sub(other.mul(quotient))
        } else {
            quotient
        }
    }

    pub fn cond(self, when_true: Self, when_false: Self) -> Self {
        self.ctx.assert_same(&when_true.ctx);
        self.ctx.assert_same(&when_false.ctx);
        let mut pieces = Vec::new();
        for condition in self.pieces.iter() {
            let condition_aff: Aff<D> = Aff::from_core(
                self.ctx.clone(),
                AffCore {
                    params: condition.domain.params.clone(),
                    domain: condition.domain.tuple.clone(),
                    expression: condition.expression.clone(),
                },
            );
            let zero: Aff<D> = Aff::from_core(
                self.ctx.clone(),
                AffCore {
                    params: condition.domain.params.clone(),
                    domain: condition.domain.tuple.clone(),
                    expression: NativeAff::zero(condition.expression.local_space.clone()),
                },
            );
            let selections = [
                condition_aff.clone().ne_set(zero.clone()),
                condition_aff.clone().eq_set(zero),
            ];
            for (branches, selection) in [
                (when_true.pieces.as_ref(), &selections[0]),
                (when_false.pieces.as_ref(), &selections[1]),
            ] {
                for branch in branches {
                    assert!(
                        condition.domain.tuple == branch.domain.tuple,
                        "affine domains do not match"
                    );
                    let domain = Set::<D>::from_core(self.ctx.clone(), condition.domain.clone())
                        .intersect(Set::from_core(self.ctx.clone(), branch.domain.clone()))
                        .intersect(selection.clone());
                    if domain.is_empty() {
                        continue;
                    }
                    let expression = align_native_aff(
                        &self.ctx,
                        branch.expression.clone(),
                        &branch.domain.params,
                        &branch.domain.tuple,
                        &domain.core.params,
                    );
                    pieces.push(PwAffPiece {
                        domain: domain.core.as_ref().clone(),
                        expression,
                    });
                }
            }
        }
        Self {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
            marker: PhantomData,
        }
        .coalesce()
    }

    pub fn union_add(self, other: Self) -> Self {
        self.to_union_pw_aff()
            .union_add(other.to_union_pw_aff())
            .as_pw_aff()
            .expect("piecewise union addition changed the domain tuple")
    }

    pub fn min(mut self, other: Self) -> Self {
        self.combine_extreme(other, true);
        self
    }

    pub fn max(mut self, other: Self) -> Self {
        self.combine_extreme(other, false);
        self
    }

    pub fn neg(mut self) -> Self {
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().neg();
        }
        self
    }

    pub fn scale(mut self, value: impl IntoVal) -> Self {
        let scalar = checked_affine_scalar(value.into_val(&self.ctx), false, false);
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().scale(scalar.clone());
        }
        self
    }
    pub fn scale_down(mut self, value: impl IntoVal) -> Self {
        let scalar = checked_affine_scalar(value.into_val(&self.ctx), true, false).recip();
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().scale(scalar.clone());
        }
        self
    }

    pub fn add_constant(mut self, value: impl IntoVal) -> Self {
        let constant = checked_affine_scalar(value.into_val(&self.ctx), false, false);
        for piece in Rc::make_mut(&mut self.pieces) {
            let value =
                NativeAff::from_rational(piece.expression.local_space.clone(), constant.clone());
            piece.expression = piece.expression.clone().add(value);
        }
        self
    }

    pub fn modulo(mut self, value: impl IntoVal) -> Self {
        let modulus = checked_affine_scalar(value.into_val(&self.ctx), true, true)
            .numer()
            .clone();
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().modulo(modulus.clone());
        }
        self
    }

    pub fn floor(mut self) -> Self {
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().floor();
        }
        self
    }

    pub fn ceil(self) -> Self {
        self.neg().floor().neg()
    }

    pub fn drop_unused_params(mut self) -> Self {
        let Some(first) = self.pieces.first() else {
            return self;
        };
        let params = first.domain.params.clone();
        let unused = params
            .iter()
            .enumerate()
            .filter_map(|(position, name)| {
                let used = self.pieces.iter().any(|piece| {
                    let piece_position = piece
                        .domain
                        .params
                        .iter()
                        .position(|candidate| candidate == name)
                        .expect("piece parameter spaces are not aligned");
                    piece.domain.relation.involves_dims(piece_position, 1)
                        || piece.expression.depends_on_parameter(piece_position)
                });
                (!used).then_some(position)
            })
            .collect::<Vec<_>>();
        for position in unused.into_iter().rev() {
            for piece in Rc::make_mut(&mut self.pieces) {
                piece.domain.params.remove(position);
                piece.domain.relation =
                    piece
                        .domain
                        .relation
                        .clone()
                        .project_out(SpaceDim::Param, position, 1);
                piece.expression = piece.expression.clone().drop_parameter(position);
            }
        }
        self
    }

    pub fn domain_reverse(mut self) -> PwAff<Dyn> {
        for piece in Rc::make_mut(&mut self.pieces) {
            let old_tuple = piece.domain.tuple.clone();
            let (domain, input_replacements, set_replacements) = reversed_domain(&old_tuple);
            let space = crate::relation::set_space(&self.ctx, &piece.domain.params, &domain);
            let mut set_map = (0..piece.domain.params.len()).collect::<Vec<_>>();
            set_map.extend((0..old_tuple.arity()).map(|position| {
                let target = set_replacements
                    .get(&set_var(position))
                    .expect("domain reversal dropped a set dimension");
                piece.domain.params.len()
                    + target
                        .strip_prefix("$s")
                        .and_then(|value| value.parse::<usize>().ok())
                        .expect("domain reversal produced an invalid set dimension")
            }));
            let mut input_map = (0..piece.domain.params.len()).collect::<Vec<_>>();
            input_map.extend((0..old_tuple.arity()).map(|position| {
                let target = input_replacements
                    .get(&input_var(position))
                    .expect("domain reversal dropped an input dimension");
                piece.domain.params.len()
                    + target
                        .strip_prefix("$i")
                        .and_then(|value| value.parse::<usize>().ok())
                        .expect("domain reversal produced an invalid input dimension")
            }));
            piece.domain.relation = piece
                .domain
                .relation
                .clone()
                .remap_visible(space.clone(), &set_map);
            piece.expression = piece.expression.clone().remap_visible(space, &input_map);
            piece.domain.tuple = domain;
        }
        PwAff {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }

    pub fn bind_id(self, id: Id) -> Set<Dyn> {
        self.ctx.assert_same(id.ctx());
        self.pieces
            .iter()
            .cloned()
            .map(|piece| bind_affine_piece(&self.ctx, piece, &id))
            .reduce(Set::union)
            .unwrap_or_else(|| panic!("empty piecewise affine expression has no domain space"))
    }

    pub fn gist(mut self, context: &Set<D>) -> Self {
        self.ctx.assert_same(context.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|piece| {
                    assert!(
                        piece.domain.tuple == context.core.tuple,
                        "affine domains do not match"
                    );
                    let domain =
                        Set::<D>::from_core(self.ctx.clone(), piece.domain.clone()).gist(context);
                    if domain.is_empty() {
                        return None;
                    }
                    let expression = Aff::<D>::from_core(
                        self.ctx.clone(),
                        AffCore {
                            params: piece.domain.params.clone(),
                            domain: piece.domain.tuple.clone(),
                            expression: piece.expression,
                        },
                    )
                    .gist(context)
                    .core
                    .expression
                    .clone();
                    Some(PwAffPiece {
                        domain: domain.core.as_ref().clone(),
                        expression,
                    })
                })
                .collect(),
        );
        self
    }

    pub fn intersect_domain(mut self, domain: Set<D>) -> Self {
        self.ctx.assert_same(domain.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|piece| {
                    assert!(
                        piece.domain.tuple == domain.core.tuple,
                        "domain spaces do not match"
                    );
                    let restricted = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                        .intersect(domain.clone());
                    if restricted.is_empty() {
                        return None;
                    }
                    let affine = Aff::from_core(
                        self.ctx.clone(),
                        AffCore {
                            params: piece.domain.params,
                            domain: piece.domain.tuple,
                            expression: piece.expression,
                        },
                    )
                    .gist(&restricted);
                    Some(PwAffPiece {
                        domain: restricted.core.as_ref().clone(),
                        expression: affine.core.expression.clone(),
                    })
                })
                .collect(),
        );
        self
    }
    pub fn intersect_params(mut self, context: Set<Dyn>) -> Self {
        self.ctx.assert_same(context.ctx());
        assert_eq!(
            context.core.tuple.arity(),
            0,
            "parameter context must be zero-dimensional"
        );
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|piece| {
                    let restricted = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                        .intersect_params(context.clone());
                    if restricted.is_empty() {
                        return None;
                    }
                    let affine: Aff<D> = Aff::from_core(
                        self.ctx.clone(),
                        AffCore {
                            params: piece.domain.params,
                            domain: piece.domain.tuple,
                            expression: piece.expression,
                        },
                    )
                    .gist_params(&context);
                    Some(PwAffPiece {
                        domain: restricted.core.as_ref().clone(),
                        expression: affine.core.expression.clone(),
                    })
                })
                .collect(),
        );
        self
    }

    pub fn subtract_domain(mut self, domain: Set<D>) -> Self {
        self.ctx.assert_same(domain.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|piece| {
                    assert!(
                        piece.domain.tuple == domain.core.tuple,
                        "domain spaces do not match"
                    );
                    let restricted = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                        .subtract(domain.clone());
                    (!restricted.is_empty()).then(|| PwAffPiece {
                        domain: restricted.core.as_ref().clone(),
                        expression: piece.expression,
                    })
                })
                .collect(),
        );
        self
    }

    pub fn params(&self) -> Set<D::Weakened> {
        let domain = self.domain();
        let dimensions = domain.dim(crate::SetDim::Set);
        domain.project_out_set(0..dimensions)
    }

    pub fn eval(&self, point: &crate::Point<D>) -> Val {
        self.ctx.assert_same(point.ctx());
        for (domain, affine) in self.pieces() {
            if point_in_aff_domain(point, &domain) {
                return affine.eval(point);
            }
        }
        Val::nan(&self.ctx)
    }

    pub fn min_val(&self) -> Val {
        self.extreme_val(true)
    }

    pub fn max_val(&self) -> Val {
        self.extreme_val(false)
    }

    fn extreme_val(&self, minimum: bool) -> Val {
        let mut selected: Option<Rational> = None;
        for (domain, affine) in self.pieces() {
            if affine.involves_nan() {
                if !domain.is_empty() {
                    return Val::nan(&self.ctx);
                }
                continue;
            }
            match optimize_native_affine(&domain.core.relation, &affine.core.expression, minimum) {
                AffineOptimum::Empty => {}
                AffineOptimum::Unbounded => {
                    return if minimum {
                        Val::neg_infinity(&self.ctx)
                    } else {
                        Val::infinity(&self.ctx)
                    };
                }
                AffineOptimum::Optimal(value) => {
                    if selected.as_ref().is_none_or(|current| {
                        (minimum && value < *current) || (!minimum && value > *current)
                    }) {
                        selected = Some(value);
                    }
                }
            }
        }
        selected.map_or_else(
            || Val::nan(&self.ctx),
            |value| Val::from_rational(&self.ctx, value),
        )
    }

    pub fn coalesce(mut self) -> Self {
        let mut grouped: Vec<PwAffPiece> = Vec::new();
        'pieces: for piece in self.pieces.iter().cloned() {
            if piece.domain.relation.is_empty() {
                continue;
            }
            for existing in &mut grouped {
                if existing.domain.tuple != piece.domain.tuple {
                    continue;
                }
                let params = align_params(&existing.domain.params, &piece.domain.params);
                let left = align_native_aff(
                    &self.ctx,
                    existing.expression.clone(),
                    &existing.domain.params,
                    &existing.domain.tuple,
                    &params,
                );
                let right = align_native_aff(
                    &self.ctx,
                    piece.expression.clone(),
                    &piece.domain.params,
                    &piece.domain.tuple,
                    &params,
                );
                if left != right {
                    continue;
                }
                let domain = Set::<D>::from_core(self.ctx.clone(), existing.domain.clone())
                    .union(Set::from_core(self.ctx.clone(), piece.domain))
                    .coalesce();
                existing.domain = domain.core.as_ref().clone();
                existing.expression = left;
                continue 'pieces;
            }
            grouped.push(piece);
        }
        self.pieces = Rc::new(grouped);
        self
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.ctx.assert_same(&other.ctx);
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if !self.domain().is_equal(&other.domain()) {
            return false;
        }
        for left in self.pieces.iter() {
            for right in other.pieces.iter() {
                if left.domain.tuple != right.domain.tuple {
                    return false;
                }
                let left_aff: Aff<D> = Aff::from_core(
                    self.ctx.clone(),
                    AffCore {
                        params: left.domain.params.clone(),
                        domain: left.domain.tuple.clone(),
                        expression: left.expression.clone(),
                    },
                );
                let right_aff: Aff<D> = Aff::from_core(
                    self.ctx.clone(),
                    AffCore {
                        params: right.domain.params.clone(),
                        domain: right.domain.tuple.clone(),
                        expression: right.expression.clone(),
                    },
                );
                let unequal = left_aff.ne_set(right_aff);
                let overlap = Set::<D>::from_core(self.ctx.clone(), left.domain.clone())
                    .intersect(Set::from_core(self.ctx.clone(), right.domain.clone()))
                    .intersect(unequal);
                if !overlap.is_empty() {
                    return false;
                }
            }
        }
        true
    }
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        !self.involves_nan()
            && !other.involves_nan()
            && self.ctx.same(&other.ctx)
            && self.pieces.len() == other.pieces.len()
            && self
                .pieces
                .iter()
                .zip(other.pieces.iter())
                .all(|(left, right)| {
                    left.domain.params == right.domain.params
                        && left.domain.tuple == right.domain.tuple
                        && left.domain.relation.is_equal(&right.domain.relation)
                        && left.expression == right.expression
                })
    }

    pub fn as_map(&self) -> crate::Map<D, Dyn> {
        let first = self
            .pieces
            .first()
            .expect("empty piecewise affine expression has no map space");
        let params = self
            .pieces
            .iter()
            .fold(first.domain.params.clone(), |params, piece| {
                align_params(&params, &piece.domain.params)
            });
        let range = TupleShape::Flat {
            name: None,
            arity: 1,
        };
        let space = crate::relation::map_space(&self.ctx, &params, &first.domain.tuple, &range);
        let mut relation = RelationData::empty(space.clone());
        for piece in self.pieces.iter() {
            assert!(
                piece.domain.tuple == first.domain.tuple,
                "affine domains do not match"
            );
            let visible_map = (0..params.len() + first.domain.tuple.arity()).collect::<Vec<_>>();
            let domain = piece
                .domain
                .relation
                .clone()
                .align_parameters(
                    &piece.domain.params,
                    &params,
                    crate::relation::set_space(&self.ctx, &params, &piece.domain.tuple),
                )
                .remap_visible(space.clone(), &visible_map);
            let expression = align_native_aff(
                &self.ctx,
                piece.expression.clone(),
                &piece.domain.params,
                &piece.domain.tuple,
                &params,
            )
            .remap_visible(space.clone(), &visible_map);
            let mut graph = BasicMapData::from_local_space(expression.local_space.clone());
            let mut equality = expression.coefficients[1..].to_vec();
            for value in &mut equality {
                *value = -value.clone();
            }
            equality[1 + params.len() + first.domain.tuple.arity()] +=
                expression.coefficients[0].clone();
            graph.add_equality(crate::int::IntVec::from_values(equality));
            relation = relation.union(domain.intersect(RelationData::from_basic(graph)));
        }
        crate::Map::from_core(
            self.ctx.clone(),
            MapCore {
                params,
                domain: first.domain.tuple.clone(),
                range,
                relation,
            },
        )
    }

    pub fn to_union_pw_aff(self) -> UnionPwAff<D> {
        UnionPwAff {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }

    pub fn le_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Le)
    }

    pub fn lt_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Lt)
    }

    pub fn eq_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Eq)
    }
    pub fn ge_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Ge)
    }

    pub fn gt_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Gt)
    }

    pub fn ne_set(self, other: Self) -> Set<D> {
        self.compare_set(other, CompareOp::Ne)
    }

    fn compare_set(self, other: Self, op: CompareOp) -> Set<D> {
        self.ctx.assert_same(&other.ctx);
        let first = self
            .pieces
            .first()
            .or_else(|| other.pieces.first())
            .expect("cannot compare two empty piecewise affine expressions");
        let mut result: Option<Set<D>> = None;
        for left in self.pieces.iter() {
            for right in other.pieces.iter() {
                assert!(
                    left.domain.tuple == right.domain.tuple,
                    "affine domains do not match"
                );
                let left_aff: Aff<D> = Aff::from_core(
                    self.ctx.clone(),
                    AffCore {
                        params: left.domain.params.clone(),
                        domain: left.domain.tuple.clone(),
                        expression: left.expression.clone(),
                    },
                );
                let right_aff: Aff<D> = Aff::from_core(
                    self.ctx.clone(),
                    AffCore {
                        params: right.domain.params.clone(),
                        domain: right.domain.tuple.clone(),
                        expression: right.expression.clone(),
                    },
                );
                let comparison = left_aff.compare_set(right_aff, op);
                let domain = Set::<D>::from_core(self.ctx.clone(), left.domain.clone())
                    .intersect(Set::from_core(self.ctx.clone(), right.domain.clone()))
                    .intersect(comparison);
                if domain.is_empty() {
                    continue;
                }
                result = Some(result.map_or(domain.clone(), |value| value.union(domain)));
            }
        }
        result.unwrap_or_else(|| {
            Set::from_core(
                self.ctx,
                SetCore {
                    params: align_params(
                        self.pieces
                            .first()
                            .map_or(&[], |piece| piece.domain.params.as_slice()),
                        other
                            .pieces
                            .first()
                            .map_or(&[], |piece| piece.domain.params.as_slice()),
                    ),
                    tuple: first.domain.tuple.clone(),
                    relation: RelationData::empty(crate::relation::set_space(
                        first.domain.relation.space().ctx(),
                        &first.domain.params,
                        &first.domain.tuple,
                    )),
                },
            )
        })
    }

    fn combine_extreme(&mut self, other: Self, minimum: bool) {
        self.ctx.assert_same(&other.ctx);
        let mut pieces = Vec::new();
        for left in self.pieces.iter() {
            for right in other.pieces.iter() {
                assert!(
                    left.domain.tuple == right.domain.tuple,
                    "affine domains do not match"
                );
                let common = Set::<D>::from_core(self.ctx.clone(), left.domain.clone())
                    .intersect(Set::from_core(self.ctx.clone(), right.domain.clone()));
                if common.is_empty() {
                    continue;
                }
                let params = common.core.params.clone();
                let left_expression = align_native_aff(
                    &self.ctx,
                    left.expression.clone(),
                    &left.domain.params,
                    &left.domain.tuple,
                    &params,
                );
                let right_expression = align_native_aff(
                    &self.ctx,
                    right.expression.clone(),
                    &right.domain.params,
                    &right.domain.tuple,
                    &params,
                );
                if left_expression.is_nan() || right_expression.is_nan() {
                    pieces.push(PwAffPiece {
                        domain: common.core.as_ref().clone(),
                        expression: NativeAff::nan(left_expression.local_space.clone()),
                    });
                    continue;
                }
                let left_aff: Aff<D> = Aff::from_core(
                    self.ctx.clone(),
                    AffCore {
                        params: params.clone(),
                        domain: left.domain.tuple.clone(),
                        expression: left_expression.clone(),
                    },
                );
                let right_aff: Aff<D> = Aff::from_core(
                    self.ctx.clone(),
                    AffCore {
                        params: params.clone(),
                        domain: right.domain.tuple.clone(),
                        expression: right_expression.clone(),
                    },
                );
                let choose_left = if minimum {
                    left_aff.le_set(right_aff)
                } else {
                    left_aff.ge_set(right_aff)
                };
                let left_domain = common.clone().intersect(choose_left.clone());
                if !left_domain.is_empty() {
                    pieces.push(PwAffPiece {
                        domain: left_domain.core.as_ref().clone(),
                        expression: left_expression,
                    });
                }
                let right_domain = common.subtract(choose_left);
                if !right_domain.is_empty() {
                    pieces.push(PwAffPiece {
                        domain: right_domain.core.as_ref().clone(),
                        expression: right_expression,
                    });
                }
            }
        }
        self.pieces = Rc::new(pieces);
    }

    pub fn pullback_multi_aff<T: TupleSpec>(self, pullback: MultiAff<T, D>) -> PwAff<T> {
        self.ctx.assert_same(&pullback.ctx);
        let mut pieces = Vec::new();
        for piece in self.pieces.iter() {
            assert!(
                piece.domain.tuple == pullback.range,
                "pullback range does not match affine domain"
            );
            let domain = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                .preimage_multi_aff(pullback.clone());
            if domain.is_empty() {
                continue;
            }
            let (params, expression) = compose_native_aff(
                &self.ctx,
                &piece.expression,
                &piece.domain.params,
                pullback.expressions.as_ref(),
                &pullback.params,
                &pullback.domain,
            );
            debug_assert_eq!(params, domain.core.params);
            pieces.push(PwAffPiece {
                domain: domain.core.as_ref().clone(),
                expression,
            });
        }
        PwAff {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
            marker: PhantomData,
        }
    }

    pub fn pullback_pw_multi_aff<T: TupleSpec>(self, pullback: PwMultiAff<T, D>) -> PwAff<T> {
        self.ctx.assert_same(&pullback.ctx);
        let mut pieces = Vec::new();
        for piece in self.pieces.iter() {
            for (pullback_domain, multi) in pullback.pieces.iter() {
                assert!(
                    piece.domain.tuple == multi.range,
                    "pullback range does not match affine domain"
                );
                let domain = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                    .preimage_multi_aff(multi.clone())
                    .intersect(pullback_domain.clone());
                if domain.is_empty() {
                    continue;
                }
                let (_, expression) = compose_native_aff(
                    &self.ctx,
                    &piece.expression,
                    &piece.domain.params,
                    multi.expressions.as_ref(),
                    &multi.params,
                    &multi.domain,
                );
                pieces.push(PwAffPiece {
                    domain: domain.core.as_ref().clone(),
                    expression,
                });
            }
        }
        PwAff {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
            marker: PhantomData,
        }
        .coalesce()
    }

    pub fn pullback_multi_pw_aff<T: TupleSpec>(self, pullback: MultiPwAff<T, D>) -> PwAff<T> {
        self.pullback_pw_multi_aff(pullback.to_pw_multi_aff())
    }

    fn combine(&mut self, other: Self, operation: impl Fn(NativeAff, NativeAff) -> NativeAff) {
        self.ctx.assert_same(&other.ctx);
        let mut pieces = Vec::new();
        for left in self.pieces.iter() {
            for right in other.pieces.iter() {
                assert!(
                    left.domain.tuple == right.domain.tuple,
                    "affine domains do not match"
                );
                let domain = Set::<D>::from_core(self.ctx.clone(), left.domain.clone())
                    .intersect(Set::from_core(self.ctx.clone(), right.domain.clone()));
                if domain.is_empty() {
                    continue;
                }
                let left_expression = align_native_aff(
                    &self.ctx,
                    left.expression.clone(),
                    &left.domain.params,
                    &left.domain.tuple,
                    &domain.core.params,
                );
                let right_expression = align_native_aff(
                    &self.ctx,
                    right.expression.clone(),
                    &right.domain.params,
                    &right.domain.tuple,
                    &domain.core.params,
                );
                pieces.push(PwAffPiece {
                    domain: domain.core.as_ref().clone(),
                    expression: operation(left_expression, right_expression),
                });
            }
        }
        self.pieces = Rc::new(pieces);
    }
}

impl PwAff<Dyn> {
    pub fn try_exact<T: crate::TupleSchema>(
        self,
    ) -> Result<PwAff<crate::Exact<T>>, crate::TupleCheckError<Self>> {
        let mismatch = self.pieces.iter().find_map(|piece| {
            let space =
                crate::relation::set_space(&self.ctx, &piece.domain.params, &piece.domain.tuple);
            (!T::matches(&space, SpaceTuple::Set)).then(|| {
                (
                    space.tuple_name(SpaceTuple::Set).map(ToOwned::to_owned),
                    space.tuple_dim(SpaceTuple::Set),
                )
            })
        });
        if let Some((actual_name, actual_arity)) = mismatch {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(std::any::type_name::<T>()),
                actual_name,
                actual_arity,
            })
        } else {
            Ok(PwAff {
                ctx: self.ctx,
                pieces: self.pieces,
                marker: PhantomData,
            })
        }
    }
}

impl<R: 'static> PwAff<crate::Role<R>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<PwAff<crate::Fixed<R, N>>, crate::TupleCheckError<Self>> {
        let mismatch = self.pieces.iter().find_map(|piece| {
            let space =
                crate::relation::set_space(&self.ctx, &piece.domain.params, &piece.domain.tuple);
            (space.tuple_dim(SpaceTuple::Set) != N).then(|| {
                (
                    space.tuple_name(SpaceTuple::Set).map(ToOwned::to_owned),
                    space.tuple_dim(SpaceTuple::Set),
                )
            })
        });
        if let Some((actual_name, actual_arity)) = mismatch {
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(N),
                actual_name,
                actual_arity,
            })
        } else {
            Ok(PwAff {
                ctx: self.ctx,
                pieces: self.pieces,
                marker: PhantomData,
            })
        }
    }
}

impl<D: TupleSpec> Parse for PwAff<D> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let ParsedDocument { params, pieces } = crate::formula::parse_document(source)?;
        let pieces = pieces
            .into_iter()
            .map(|piece| {
                let (tuple, expression, condition) = canonicalize_aff_piece(&params, piece)?;
                check_set_spec::<D>(ctx, &params, &tuple)?;
                let expression = compile_aff_expression(ctx, &params, &tuple, &expression)?;
                let space = crate::relation::set_space(ctx, &params, &tuple);
                let names = params
                    .iter()
                    .cloned()
                    .chain((0..tuple.arity()).map(set_var))
                    .collect::<Vec<_>>();
                let relation = RelationData::compile_parsed(
                    space,
                    &names,
                    &input_formula_to_set(&condition, tuple.arity()),
                )
                .ok_or_else(|| {
                    ParseError::new(0, "piece condition is outside Presburger arithmetic")
                })?;
                Ok(PwAffPiece {
                    domain: SetCore {
                        params: params.clone(),
                        tuple,
                        relation,
                    },
                    expression,
                })
            })
            .collect::<Result<Vec<_>, ParseError>>()?;
        Ok(Self {
            ctx: ctx.clone(),
            pieces: Rc::new(pieces),
            marker: PhantomData,
        })
    }
}

impl<D: TupleSpec> fmt::Display for PwAff<D> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.pieces.is_empty() {
            return formatter.write_str("{ }");
        }
        let params = &self.pieces[0].domain.params;
        let prefix = if params.is_empty() {
            String::new()
        } else {
            format!("[{}] -> ", params.join(", "))
        };
        let text = self
            .pieces
            .iter()
            .map(format_pw_aff_piece)
            .collect::<Vec<_>>()
            .join("; ");
        write!(formatter, "{prefix}{{ {text} }}")
    }
}

impl<D: TupleSpec> fmt::Debug for PwAff<D> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

impl<D: TupleSpec> Add for PwAff<D> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        PwAff::add(self, rhs)
    }
}

impl<D: TupleSpec> Sub for PwAff<D> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self::Output {
        PwAff::sub(self, rhs)
    }
}

impl<D: TupleSpec> Mul for PwAff<D> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self::Output {
        PwAff::mul(self, rhs)
    }
}

#[must_use]
pub struct MultiAff<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    ctx: Context,
    params: Vec<String>,
    domain: TupleShape,
    range: TupleShape,
    expressions: Rc<Vec<NativeAff>>,
    marker: PhantomData<(D, R)>,
}

impl<D: TupleSpec, R: TupleSpec> Clone for MultiAff<D, R> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            params: self.params.clone(),
            domain: self.domain.clone(),
            range: self.range.clone(),
            expressions: self.expressions.clone(),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> MultiAff<D, R> {
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }
    pub fn from_aff(value: Aff<D>) -> Self {
        let range = TupleShape::Flat {
            name: None,
            arity: 1,
        };
        let range_space = crate::relation::set_space(value.ctx(), &value.core.params, &range);
        assert!(
            R::matches(&range_space, SpaceTuple::Set),
            "result tuple does not match {:?}",
            R::expectation()
        );
        Self {
            ctx: value.ctx.clone(),
            params: value.core.params.clone(),
            domain: value.core.domain.clone(),
            range,
            expressions: Rc::new(vec![value.core.expression.clone()]),
            marker: PhantomData,
        }
    }
    pub fn from_aff_list(values: Vec<Aff<D>>) -> Self {
        let first = values
            .first()
            .expect("a multi-affine expression needs a context witness");
        let ctx = first.ctx.clone();
        let params = values.iter().fold(Vec::new(), |params, value| {
            align_params(&params, &value.core.params)
        });
        let domain = first.core.domain.clone();
        for value in values.iter().skip(1) {
            ctx.assert_same(&value.ctx);
            assert!(value.core.domain == domain, "affine domains do not match");
        }
        let range = TupleShape::Flat {
            name: None,
            arity: values.len(),
        };
        let range_space = crate::relation::set_space(&ctx, &params, &range);
        assert!(
            R::matches(&range_space, SpaceTuple::Set),
            "result tuple does not match {:?}",
            R::expectation()
        );
        let expressions = values
            .into_iter()
            .map(|value| {
                align_native_aff(
                    &ctx,
                    value.core.expression.clone(),
                    &value.core.params,
                    &domain,
                    &params,
                )
            })
            .collect();
        Self {
            ctx,
            params,
            domain,
            range,
            expressions: Rc::new(expressions),
            marker: PhantomData,
        }
    }
    pub fn zero(space: crate::MapSpace<D, R>) -> Self {
        let raw = space.as_space();
        let ctx = raw.ctx().clone();
        let params = (0..space.dim(crate::MapDim::Param))
            .map(|position| format!("p{position}"))
            .collect::<Vec<_>>();
        let domain = TupleShape::Flat {
            name: raw.tuple_name(SpaceTuple::In).map(ToOwned::to_owned),
            arity: space.dim(crate::MapDim::In),
        };
        let range = TupleShape::Flat {
            name: raw.tuple_name(SpaceTuple::Out).map(ToOwned::to_owned),
            arity: space.dim(crate::MapDim::Out),
        };
        let local_space = LocalSpace::new(crate::relation::set_space(&ctx, &params, &domain));
        Self {
            ctx,
            params,
            domain,
            expressions: Rc::new(
                (0..range.arity())
                    .map(|_| NativeAff::zero(local_space.clone()))
                    .collect(),
            ),
            range,
            marker: PhantomData,
        }
    }

    pub fn identity_on_domain_space(space: crate::SetSpace<D>) -> Self {
        let raw = space.as_space();
        let ctx = raw.ctx().clone();
        let arity = space.dim(crate::SetDim::Set);
        let params = (0..space.dim(crate::SetDim::Param))
            .map(|position| format!("p{position}"))
            .collect::<Vec<_>>();
        let domain = TupleShape::Flat {
            name: raw.tuple_name(SpaceTuple::Set).map(ToOwned::to_owned),
            arity,
        };
        let range = domain.clone();
        let local_space = LocalSpace::new(crate::relation::set_space(&ctx, &params, &domain));
        Self {
            ctx,
            params,
            domain,
            range,
            expressions: Rc::new(
                (0..arity)
                    .map(|position| {
                        native_aff_variable(local_space.clone(), AffCoeffDim::In, position)
                    })
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn len(&self) -> usize {
        self.expressions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.expressions.is_empty()
    }

    pub fn at(&self, position: usize) -> Aff<D> {
        Aff::from_core(
            self.ctx.clone(),
            AffCore {
                params: self.params.clone(),
                domain: self.domain.clone(),
                expression: self.expressions[position].clone(),
            },
        )
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Aff<D>> + '_ {
        (0..self.len()).map(|position| self.at(position))
    }

    pub fn range_space(&self) -> Space {
        crate::relation::set_space(&self.ctx, &self.params, &self.range)
    }
    pub fn space(&self) -> Space {
        crate::relation::map_space(&self.ctx, &self.params, &self.domain, &self.range)
    }

    pub fn set(mut self, position: usize, value: Aff<D>) -> Self {
        self.ctx.assert_same(value.ctx());
        assert!(
            self.domain == value.core.domain,
            "affine domains do not match"
        );
        assert!(
            position < self.expressions.len(),
            "multi-affine position out of bounds"
        );
        let params = align_params(&self.params, &value.core.params);
        let expressions = Rc::make_mut(&mut self.expressions);
        for expression in expressions.iter_mut() {
            *expression = align_native_aff(
                &self.ctx,
                expression.clone(),
                &self.params,
                &self.domain,
                &params,
            );
        }
        expressions[position] = align_native_aff(
            &self.ctx,
            value.core.expression.clone(),
            &value.core.params,
            &self.domain,
            &params,
        );
        self.params = params;
        self
    }

    pub fn add(mut self, other: Self) -> Self {
        self.combine(other, NativeAff::add);
        self
    }

    pub fn sub(mut self, other: Self) -> Self {
        self.combine(other, NativeAff::sub);
        self
    }

    pub fn neg(mut self) -> Self {
        for expression in Rc::make_mut(&mut self.expressions) {
            *expression = expression.clone().neg();
        }
        self
    }

    pub fn floor(mut self) -> Self {
        for expression in Rc::make_mut(&mut self.expressions) {
            *expression = expression.clone().floor();
        }
        self
    }

    pub fn scale(mut self, value: impl IntoVal) -> Self {
        let scalar = checked_affine_scalar(value.into_val(&self.ctx), false, false);
        for expression in Rc::make_mut(&mut self.expressions) {
            *expression = expression.clone().scale(scalar.clone());
        }
        self
    }

    pub fn scale_down(mut self, value: impl IntoVal) -> Self {
        let scalar = checked_affine_scalar(value.into_val(&self.ctx), true, false).recip();
        for expression in Rc::make_mut(&mut self.expressions) {
            *expression = expression.clone().scale(scalar.clone());
        }
        self
    }

    pub fn add_constant(mut self, value: impl IntoVal) -> Self {
        let constant = checked_affine_scalar(value.into_val(&self.ctx), false, false);
        for expression in Rc::make_mut(&mut self.expressions) {
            let value = NativeAff::from_rational(expression.local_space.clone(), constant.clone());
            *expression = expression.clone().add(value);
        }
        self
    }

    pub fn add_constant_multi(mut self, values: MultiVal<R>) -> Self {
        self.ctx.assert_same(values.ctx());
        assert_eq!(
            self.len(),
            values.len(),
            "multi-value length does not match range"
        );
        for (expression, value) in Rc::make_mut(&mut self.expressions)
            .iter_mut()
            .zip(values.iter())
        {
            let value = native_aff_from_val(expression.local_space.clone(), value.clone());
            *expression = expression.clone().add(value);
        }
        self
    }
    pub fn scale_multi(mut self, values: MultiVal<R>) -> Self {
        self.ctx.assert_same(values.ctx());
        assert_eq!(
            self.len(),
            values.len(),
            "multi-value length does not match range"
        );
        for (expression, value) in Rc::make_mut(&mut self.expressions)
            .iter_mut()
            .zip(values.iter())
        {
            let scalar = checked_affine_scalar(value.clone(), false, false);
            *expression = expression.clone().scale(scalar);
        }
        self
    }

    pub fn scale_down_multi(mut self, values: MultiVal<R>) -> Self {
        self.ctx.assert_same(values.ctx());
        assert_eq!(
            self.len(),
            values.len(),
            "multi-value length does not match range"
        );
        for (expression, value) in Rc::make_mut(&mut self.expressions)
            .iter_mut()
            .zip(values.iter())
        {
            let scalar = checked_affine_scalar(value.clone(), true, false);
            *expression = expression.clone().scale(scalar.recip());
        }
        self
    }

    pub fn drop_unused_params(mut self) -> Self {
        for position in (0..self.params.len()).rev() {
            if self
                .expressions
                .iter()
                .any(|expression| expression.depends_on_parameter(position))
            {
                continue;
            }
            self.params.remove(position);
            for expression in Rc::make_mut(&mut self.expressions) {
                *expression = expression.clone().drop_parameter(position);
            }
        }
        self
    }

    pub fn domain_reverse(mut self) -> MultiAff<Dyn, R> {
        let old_domain = self.domain.clone();
        let (domain, input_replacements, _) = reversed_domain(&old_domain);
        let space = crate::relation::set_space(&self.ctx, &self.params, &domain);
        let mut visible_map = (0..self.params.len()).collect::<Vec<_>>();
        visible_map.extend((0..old_domain.arity()).map(|position| {
            let target = input_replacements
                .get(&input_var(position))
                .expect("domain reversal dropped an input dimension");
            self.params.len()
                + target
                    .strip_prefix("$i")
                    .and_then(|value| value.parse::<usize>().ok())
                    .expect("domain reversal produced an invalid input dimension")
        }));
        for expression in Rc::make_mut(&mut self.expressions) {
            *expression = expression
                .clone()
                .remap_visible(space.clone(), &visible_map);
        }
        self.domain = domain;
        MultiAff {
            ctx: self.ctx,
            params: self.params,
            domain: self.domain,
            range: self.range,
            expressions: self.expressions,
            marker: PhantomData,
        }
    }

    pub fn gist(mut self, context: &Set<D>) -> Self {
        self.ctx.assert_same(context.ctx());
        assert!(
            self.domain == context.core.tuple,
            "affine domains do not match"
        );
        let params = align_params(&self.params, &context.core.params);
        for expression in Rc::make_mut(&mut self.expressions) {
            *expression = align_native_aff(
                &self.ctx,
                expression.clone(),
                &self.params,
                &self.domain,
                &params,
            );
        }
        self.params = params;
        self
    }

    pub fn gist_params(mut self, context: &Set<Dyn>) -> Self {
        self.ctx.assert_same(context.ctx());
        assert_eq!(
            context.core.tuple.arity(),
            0,
            "parameter context must be zero-dimensional"
        );
        let params = align_params(&self.params, &context.core.params);
        for expression in Rc::make_mut(&mut self.expressions) {
            *expression = align_native_aff(
                &self.ctx,
                expression.clone(),
                &self.params,
                &self.domain,
                &params,
            );
        }
        self.params = params;
        self
    }

    pub fn lex_le_set(self, other: Self) -> Set<D> {
        self.lex_compare_set(other, false, false)
    }

    pub fn lex_lt_set(self, other: Self) -> Set<D> {
        self.lex_compare_set(other, true, false)
    }

    pub fn lex_ge_set(self, other: Self) -> Set<D> {
        self.lex_compare_set(other, false, true)
    }

    pub fn lex_gt_set(self, other: Self) -> Set<D> {
        self.lex_compare_set(other, true, true)
    }

    fn lex_compare_set(self, other: Self, strict: bool, greater: bool) -> Set<D> {
        self.assert_compatible(&other);
        let params = align_params(&self.params, &other.params);
        let space = crate::relation::set_space(&self.ctx, &params, &self.domain);
        let mut equal_prefix = Set::from_core(
            self.ctx.clone(),
            SetCore {
                params: params.clone(),
                tuple: self.domain.clone(),
                relation: RelationData::universe(space.clone()),
            },
        );
        let mut result = Set::from_core(
            self.ctx.clone(),
            SetCore {
                params: params.clone(),
                tuple: self.domain.clone(),
                relation: RelationData::empty(space),
            },
        );
        for (left, right) in self.expressions.iter().zip(other.expressions.iter()) {
            let left: Aff<D> = Aff::from_core(
                self.ctx.clone(),
                AffCore {
                    params: self.params.clone(),
                    domain: self.domain.clone(),
                    expression: left.clone(),
                },
            );
            let right: Aff<D> = Aff::from_core(
                self.ctx.clone(),
                AffCore {
                    params: other.params.clone(),
                    domain: other.domain.clone(),
                    expression: right.clone(),
                },
            );
            let unequal = if greater {
                left.clone().gt_set(right.clone())
            } else {
                left.clone().lt_set(right.clone())
            };
            result = result.union(equal_prefix.clone().intersect(unequal));
            equal_prefix = equal_prefix.intersect(left.eq_set(right));
        }
        if strict {
            result
        } else {
            result.union(equal_prefix)
        }
    }

    fn assert_compatible(&self, other: &Self) {
        self.ctx.assert_same(&other.ctx);
        assert!(
            self.domain == other.domain && self.range == other.range,
            "multi-affine spaces do not match"
        );
        assert_eq!(
            self.expressions.len(),
            other.expressions.len(),
            "multi-affine range arities do not match"
        );
    }

    pub fn constant_multi_val(&self) -> Option<MultiVal<R>> {
        self.expressions
            .iter()
            .map(|expression| {
                expression
                    .constant()
                    .map(|value| Val::from_rational(&self.ctx, value))
            })
            .collect::<Option<Vec<_>>>()
            .map(|values| MultiVal {
                ctx: self.ctx.clone(),
                values: Rc::new(values),
                marker: PhantomData,
            })
    }

    pub fn involves_nan(&self) -> bool {
        self.expressions.iter().any(NativeAff::is_nan)
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx.same(&other.ctx)
            && self.params == other.params
            && self.domain == other.domain
            && self.range == other.range
            && self.expressions == other.expressions
    }

    pub fn pullback_multi_aff<T: TupleSpec>(self, pullback: MultiAff<T, D>) -> MultiAff<T, R> {
        self.ctx.assert_same(&pullback.ctx);
        assert!(
            self.domain == pullback.range,
            "pullback range does not match affine domain"
        );
        let mut params = Vec::new();
        let expressions = self
            .expressions
            .iter()
            .map(|expression| {
                let (component_params, expression) = compose_native_aff(
                    &self.ctx,
                    expression,
                    &self.params,
                    pullback.expressions.as_ref(),
                    &pullback.params,
                    &pullback.domain,
                );
                params = component_params;
                expression
            })
            .collect();
        MultiAff {
            ctx: self.ctx,
            params,
            domain: pullback.domain,
            range: self.range,
            expressions: Rc::new(expressions),
            marker: PhantomData,
        }
    }

    pub fn as_map(&self) -> crate::Map<D, R> {
        let space = crate::relation::map_space(&self.ctx, &self.params, &self.domain, &self.range);
        let visible_map = (0..self.params.len() + self.domain.arity()).collect::<Vec<_>>();
        let mut relation = RelationData::universe(space.clone());
        for (position, expression) in self.expressions.iter().enumerate() {
            let expression = expression
                .clone()
                .remap_visible(space.clone(), &visible_map);
            let mut graph = BasicMapData::from_local_space(expression.local_space.clone());
            let mut equality = expression.coefficients[1..].to_vec();
            for value in &mut equality {
                *value = -value.clone();
            }
            equality[1 + self.params.len() + self.domain.arity() + position] +=
                expression.coefficients[0].clone();
            graph.add_equality(crate::int::IntVec::from_values(equality));
            relation = relation.intersect(RelationData::from_basic(graph));
        }
        crate::Map::from_core(
            self.ctx.clone(),
            MapCore {
                params: self.params.clone(),
                domain: self.domain.clone(),
                range: self.range.clone(),
                relation,
            },
        )
    }

    pub fn as_set(&self) -> Set<crate::Pair<D, R>> {
        self.as_map().wrap()
    }

    pub fn to_pw_multi_aff(self) -> PwMultiAff<D, R> {
        let domain = Set::from_core(
            self.ctx.clone(),
            SetCore {
                params: self.params.clone(),
                tuple: self.domain.clone(),
                relation: RelationData::universe(crate::relation::set_space(
                    &self.ctx,
                    &self.params,
                    &self.domain,
                )),
            },
        );
        PwMultiAff {
            ctx: self.ctx.clone(),
            pieces: Rc::new(vec![(domain, self)]),
        }
    }

    pub fn to_multi_pw_aff(self) -> MultiPwAff<D, R> {
        MultiPwAff {
            inner: self.to_pw_multi_aff(),
        }
    }
    pub fn range_product<T: TupleSpec>(self, other: MultiAff<D, T>) -> MultiAff<D, Dyn> {
        self.ctx.assert_same(&other.ctx);
        assert!(self.domain == other.domain, "affine domains do not match");
        let params = align_params(&self.params, &other.params);
        let mut expressions = self
            .expressions
            .iter()
            .cloned()
            .map(|expression| {
                align_native_aff(&self.ctx, expression, &self.params, &self.domain, &params)
            })
            .collect::<Vec<_>>();
        expressions.extend(other.expressions.iter().cloned().map(|expression| {
            align_native_aff(&self.ctx, expression, &other.params, &other.domain, &params)
        }));
        MultiAff {
            ctx: self.ctx,
            params,
            domain: self.domain,
            range: TupleShape::pair(self.range, other.range),
            expressions: Rc::new(expressions),
            marker: PhantomData,
        }
    }

    pub fn flat_range_product<T: TupleSpec>(self, other: MultiAff<D, T>) -> MultiAff<D, Dyn> {
        let mut result = self.range_product(other);
        result.range = TupleShape::Flat {
            name: None,
            arity: result.expressions.len(),
        };
        result
    }

    pub fn product<T: TupleSpec, U: TupleSpec>(
        self,
        other: MultiAff<T, U>,
    ) -> MultiAff<crate::Pair<D, T>, crate::Pair<R, U>> {
        self.ctx.assert_same(&other.ctx);
        let params = align_params(&self.params, &other.params);
        let domain = TupleShape::pair(self.domain.clone(), other.domain.clone());
        let space = crate::relation::set_space(&self.ctx, &params, &domain);
        let mut left_map = self
            .params
            .iter()
            .map(|parameter| {
                params
                    .iter()
                    .position(|candidate| candidate == parameter)
                    .expect("aligned parameters dropped a left parameter")
            })
            .collect::<Vec<_>>();
        left_map.extend((0..self.domain.arity()).map(|position| params.len() + position));
        let mut right_map = other
            .params
            .iter()
            .map(|parameter| {
                params
                    .iter()
                    .position(|candidate| candidate == parameter)
                    .expect("aligned parameters dropped a right parameter")
            })
            .collect::<Vec<_>>();
        right_map.extend(
            (0..other.domain.arity()).map(|position| params.len() + self.domain.arity() + position),
        );
        let mut expressions = self
            .expressions
            .iter()
            .cloned()
            .map(|expression| expression.remap_visible(space.clone(), &left_map))
            .collect::<Vec<_>>();
        expressions.extend(
            other
                .expressions
                .iter()
                .cloned()
                .map(|expression| expression.remap_visible(space.clone(), &right_map)),
        );
        MultiAff {
            ctx: self.ctx,
            params,
            domain,
            range: TupleShape::pair(self.range, other.range),
            expressions: Rc::new(expressions),
            marker: PhantomData,
        }
    }

    fn combine(&mut self, other: Self, operation: impl Fn(NativeAff, NativeAff) -> NativeAff) {
        self.ctx.assert_same(&other.ctx);
        assert!(self.domain == other.domain, "affine domains do not match");
        assert!(self.range == other.range, "affine ranges do not match");
        let params = align_params(&self.params, &other.params);
        let expressions = Rc::make_mut(&mut self.expressions);
        for (left, right) in expressions.iter_mut().zip(other.expressions.iter()) {
            let aligned_left =
                align_native_aff(&self.ctx, left.clone(), &self.params, &self.domain, &params);
            let aligned_right = align_native_aff(
                &self.ctx,
                right.clone(),
                &other.params,
                &other.domain,
                &params,
            );
            *left = operation(aligned_left, aligned_right);
        }
        self.params = params;
    }

    pub fn erase(self) -> MultiAff<Dyn, Dyn> {
        MultiAff {
            ctx: self.ctx,
            params: self.params,
            domain: self.domain,
            range: self.range,
            expressions: self.expressions,
            marker: PhantomData,
        }
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(
        self,
    ) -> MultiAff<crate::Role<D2>, crate::Role<R2>> {
        MultiAff {
            ctx: self.ctx,
            params: self.params,
            domain: self.domain,
            range: self.range,
            expressions: self.expressions,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> MultiAff<D::Weakened, R::Weakened> {
        MultiAff {
            ctx: self.ctx,
            params: self.params,
            domain: self.domain,
            range: self.range,
            expressions: self.expressions,
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Parse for MultiAff<D, R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let ParsedDocument { params, mut pieces } = crate::formula::parse_document(source)?;
        if pieces.len() != 1 {
            return Err(ParseError::new(0, "expected one multi-affine expression"));
        }
        let piece = pieces.remove(0);
        if piece.condition != ParsedFormula::True {
            return Err(ParseError::new(
                0,
                "a MultiAff cannot have a piece condition",
            ));
        }
        let range = piece
            .range
            .as_ref()
            .ok_or_else(|| ParseError::new(0, "expected an affine range tuple"))?;
        let domain_shape = shape_from_parsed(&piece.domain);
        let range_shape = shape_from_parsed(range);
        check_map_specs::<D, R>(ctx, &params, &domain_shape, &range_shape)?;
        let replacements = affine_bindings(&params, &piece.domain);
        let expressions = flatten_elements(range)
            .into_iter()
            .map(|element| {
                let expression = element.expression.rename(&replacements);
                compile_aff_expression(ctx, &params, &domain_shape, &expression)
            })
            .collect::<Result<Vec<_>, ParseError>>()?;
        Ok(Self {
            ctx: ctx.clone(),
            params,
            domain: domain_shape,
            range: range_shape,
            expressions: Rc::new(expressions),
            marker: PhantomData,
        })
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for MultiAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut domain_offset = 0;
        let domain = self.domain.format("i", &mut domain_offset);
        let mut range_offset = 0;
        let mut range = self.range.format("o", &mut range_offset);
        for (index, expression) in self.expressions.iter().enumerate() {
            range = range.replacen(
                &format!("o{index}"),
                &format!(
                    "o{index} = {}",
                    display_aff_expression(expression, self.domain.arity())
                ),
                1,
            );
        }
        if self.params.is_empty() {
            write!(formatter, "{{ {domain} -> {range} }}")
        } else {
            write!(
                formatter,
                "[{}] -> {{ {domain} -> {range} }}",
                self.params.join(", ")
            )
        }
    }
}

impl MultiAff<Dyn, Dyn> {
    pub fn try_exact<D2: crate::TupleSchema, R2: crate::TupleSchema>(
        self,
    ) -> Result<MultiAff<crate::Exact<D2>, crate::Exact<R2>>, crate::TupleCheckError<Self>> {
        let space = crate::relation::map_space(&self.ctx, &self.params, &self.domain, &self.range);
        let domain_matches = D2::matches(&space, SpaceTuple::In);
        let range_matches = R2::matches(&space, SpaceTuple::Out);
        if domain_matches && range_matches {
            Ok(MultiAff {
                ctx: self.ctx,
                params: self.params,
                domain: self.domain,
                range: self.range,
                expressions: self.expressions,
                marker: PhantomData,
            })
        } else {
            let tuple = if !domain_matches {
                SpaceTuple::In
            } else {
                SpaceTuple::Out
            };
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(if !domain_matches {
                    std::any::type_name::<D2>()
                } else {
                    std::any::type_name::<R2>()
                }),
                actual_name: space.tuple_name(tuple).map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(tuple),
            })
        }
    }
}

impl<D: 'static, R: 'static> MultiAff<crate::Role<D>, crate::Role<R>> {
    pub fn try_fix_arities<const ND: usize, const NR: usize>(
        self,
    ) -> Result<MultiAff<crate::Fixed<D, ND>, crate::Fixed<R, NR>>, crate::TupleCheckError<Self>>
    {
        let space = crate::relation::map_space(&self.ctx, &self.params, &self.domain, &self.range);
        let domain_arity = space.tuple_dim(SpaceTuple::In);
        let range_arity = space.tuple_dim(SpaceTuple::Out);
        if domain_arity == ND && range_arity == NR {
            Ok(MultiAff {
                ctx: self.ctx,
                params: self.params,
                domain: self.domain,
                range: self.range,
                expressions: self.expressions,
                marker: PhantomData,
            })
        } else {
            let (tuple, expected) = if domain_arity != ND {
                (SpaceTuple::In, ND)
            } else {
                (SpaceTuple::Out, NR)
            };
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(expected),
                actual_name: space.tuple_name(tuple).map(ToOwned::to_owned),
                actual_arity: space.tuple_dim(tuple),
            })
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for MultiAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

#[must_use]
pub struct PwMultiAff<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    ctx: Context,
    pieces: Rc<Vec<(Set<D>, MultiAff<D, R>)>>,
}

impl<D: TupleSpec, R: TupleSpec> Clone for PwMultiAff<D, R> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            pieces: self.pieces.clone(),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> PwMultiAff<D, R> {
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<D>, MultiAff<D, R>)> + '_ {
        self.pieces.iter().cloned()
    }
    pub fn len(&self) -> usize {
        self.pieces.first().map_or(0, |(_, multi)| multi.len())
    }

    pub fn n_pieces(&self) -> usize {
        self.pieces.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pieces.is_empty()
    }

    pub fn at(&self, position: usize) -> PwAff<D> {
        PwAff {
            ctx: self.ctx.clone(),
            pieces: Rc::new(
                self.pieces
                    .iter()
                    .map(|(domain, multi)| PwAffPiece {
                        domain: domain.core.as_ref().clone(),
                        expression: multi.at(position).core.expression.clone(),
                    })
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn domain(&self) -> Set<D> {
        self.pieces
            .iter()
            .map(|(domain, _)| domain.clone())
            .reduce(Set::union)
            .expect("piecewise multi-affine expression has no pieces")
    }
    pub fn from_multi_aff(value: MultiAff<D, R>) -> Self {
        value.to_pw_multi_aff()
    }
    pub fn from_pw_aff(value: PwAff<D>) -> Self {
        let ctx = value.ctx.clone();
        let pieces = value
            .pieces
            .iter()
            .map(|piece| {
                let affine = Aff::from_core(
                    ctx.clone(),
                    AffCore {
                        params: piece.domain.params.clone(),
                        domain: piece.domain.tuple.clone(),
                        expression: piece.expression.clone(),
                    },
                );
                (
                    Set::from_core(ctx.clone(), piece.domain.clone()),
                    MultiAff::<D, R>::from_aff(affine),
                )
            })
            .collect();
        Self {
            ctx,
            pieces: Rc::new(pieces),
        }
    }

    pub fn zero(space: crate::MapSpace<D, R>) -> Self {
        MultiAff::zero(space).to_pw_multi_aff()
    }

    pub fn identity_on_domain_space(space: crate::SetSpace<D>) -> Self {
        MultiAff::identity_on_domain_space(space).to_pw_multi_aff()
    }

    pub fn range_product<T: TupleSpec>(self, other: PwMultiAff<D, T>) -> PwMultiAff<D, Dyn> {
        self.product_with(other, MultiAff::range_product)
    }

    pub fn flat_range_product<T: TupleSpec>(self, other: PwMultiAff<D, T>) -> PwMultiAff<D, Dyn> {
        self.product_with(other, MultiAff::flat_range_product)
    }

    fn product_with<T: TupleSpec>(
        self,
        other: PwMultiAff<D, T>,
        operation: impl Fn(MultiAff<D, R>, MultiAff<D, T>) -> MultiAff<D, Dyn>,
    ) -> PwMultiAff<D, Dyn> {
        self.ctx.assert_same(&other.ctx);
        let mut pieces = Vec::new();
        for (left_domain, left) in self.pieces.iter() {
            for (right_domain, right) in other.pieces.iter() {
                let domain = left_domain.clone().intersect(right_domain.clone());
                if !domain.is_empty() {
                    pieces.push((domain, operation(left.clone(), right.clone())));
                }
            }
        }
        PwMultiAff {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
        }
    }

    pub fn space(&self) -> Space {
        self.pieces
            .first()
            .expect("empty piecewise multi-affine expression has no space")
            .1
            .space()
    }

    pub fn as_multi_aff(&self) -> Option<MultiAff<D, R>> {
        let (domain, multi) = self.pieces.first()?;
        (self.pieces.len() == 1 && domain.core.relation.is_plain_universe()).then(|| multi.clone())
    }

    pub fn add(mut self, other: Self) -> Self {
        self.combine(other, MultiAff::add);
        self
    }

    pub fn sub(mut self, other: Self) -> Self {
        self.combine(other, MultiAff::sub);
        self
    }

    pub fn neg(mut self) -> Self {
        self.map_multi(MultiAff::neg);
        self
    }

    pub fn floor(mut self) -> Self {
        self.map_multi(MultiAff::floor);
        self
    }

    pub fn scale(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        self.map_multi(|multi| multi.scale(value.clone()));
        self
    }

    pub fn scale_down(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        self.map_multi(|multi| multi.scale_down(value.clone()));
        self
    }

    pub fn scale_multi(mut self, values: MultiVal<R>) -> Self {
        self.map_multi(|multi| multi.scale_multi(values.clone()));
        self
    }

    pub fn scale_down_multi(mut self, values: MultiVal<R>) -> Self {
        self.map_multi(|multi| multi.scale_down_multi(values.clone()));
        self
    }

    pub fn add_constant(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        self.map_multi(|multi| multi.add_constant(value.clone()));
        self
    }

    pub fn add_constant_multi(mut self, values: MultiVal<R>) -> Self {
        self.map_multi(|multi| multi.add_constant_multi(values.clone()));
        self
    }

    pub fn union_add(self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        let mut pieces = Vec::new();
        for (left_domain, left) in self.pieces.iter() {
            let mut remaining = left_domain.clone();
            for (right_domain, right) in other.pieces.iter() {
                if left.domain != right.domain || left.range != right.range {
                    continue;
                }
                let common = remaining.clone().intersect(right_domain.clone());
                if !common.is_empty() {
                    pieces.push((common, left.clone().add(right.clone())));
                }
                remaining = remaining.subtract(right_domain.clone());
            }
            if !remaining.is_empty() {
                pieces.push((remaining, left.clone()));
            }
        }
        for (right_domain, right) in other.pieces.iter() {
            let remaining = self
                .pieces
                .iter()
                .filter(|(_, left)| left.domain == right.domain && left.range == right.range)
                .fold(right_domain.clone(), |remaining, (left_domain, _)| {
                    remaining.subtract(left_domain.clone())
                });
            if !remaining.is_empty() {
                pieces.push((remaining, right.clone()));
            }
        }
        Self {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
        }
        .coalesce()
    }

    pub fn subtract_domain(mut self, domain: Set<D>) -> Self {
        self.ctx.assert_same(domain.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|(piece_domain, multi)| {
                    let domain = piece_domain.subtract(domain.clone());
                    (!domain.is_empty()).then_some((domain, multi))
                })
                .collect(),
        );
        self
    }

    pub fn drop_unused_params(mut self) -> Self {
        let parameter_count = self
            .pieces
            .first()
            .map_or(0, |(_, multi)| multi.params.len());
        for position in (0..parameter_count).rev() {
            let used = self.pieces.iter().any(|(domain, multi)| {
                domain.core.relation.involves_dims(position, 1)
                    || multi
                        .expressions
                        .iter()
                        .any(|expression| expression.depends_on_parameter(position))
            });
            if used {
                continue;
            }
            for (domain, multi) in Rc::make_mut(&mut self.pieces) {
                let core = Rc::make_mut(&mut domain.core);
                core.relation = core
                    .relation
                    .clone()
                    .project_out(SpaceDim::Param, position, 1);
                core.params.remove(position);
                multi.params.remove(position);
                for expression in Rc::make_mut(&mut multi.expressions) {
                    *expression = expression.clone().drop_parameter(position);
                }
            }
        }
        self
    }

    pub fn domain_reverse(self) -> PwMultiAff<Dyn, R> {
        let pieces = self
            .pieces
            .iter()
            .cloned()
            .map(|(mut domain, multi)| {
                let old_domain = domain.core.tuple.clone();
                let (reversed, _, _) = reversed_domain(&old_domain);
                let parameters = domain.core.params.len();
                let mut visible_map = (0..parameters).collect::<Vec<_>>();
                let TupleShape::Pair(left, right) = &old_domain else {
                    panic!("domain reversal requires a wrapped domain");
                };
                visible_map.extend(
                    (0..right.arity()).map(|position| parameters + left.arity() + position),
                );
                visible_map.extend((0..left.arity()).map(|position| parameters + position));
                let core = Rc::make_mut(&mut domain.core);
                let space = crate::relation::set_space(&self.ctx, &core.params, &reversed);
                core.relation = core.relation.clone().remap_visible(space, &visible_map);
                core.tuple = reversed;
                (domain.erase(), multi.domain_reverse())
            })
            .collect();
        PwMultiAff {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
        }
    }

    pub fn min_multi_val(&self) -> MultiVal<R> {
        MultiVal {
            ctx: self.ctx.clone(),
            values: Rc::new(
                (0..self.len())
                    .map(|position| self.at(position).min_val())
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn max_multi_val(&self) -> MultiVal<R> {
        MultiVal {
            ctx: self.ctx.clone(),
            values: Rc::new(
                (0..self.len())
                    .map(|position| self.at(position).max_val())
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn intersect_domain(mut self, domain: Set<D>) -> Self {
        self.ctx.assert_same(domain.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .map(|(piece_domain, multi)| (piece_domain.intersect(domain.clone()), multi))
                .filter(|(piece_domain, _)| !piece_domain.is_empty())
                .collect(),
        );
        self
    }
    pub fn intersect_params(mut self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .map(|(domain, multi)| (domain.intersect_params(params.clone()), multi))
                .collect(),
        );
        self
    }

    pub fn gist(mut self, context: Set<D>) -> Self {
        self.ctx.assert_same(context.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|(domain, multi)| {
                    let relevant = domain.clone().intersect(context.clone());
                    (!relevant.is_empty()).then(|| (domain.gist(&context), multi.gist(&relevant)))
                })
                .collect(),
        );
        self
    }

    pub fn gist_params(mut self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|(domain, multi)| {
                    let relevant = domain.clone().intersect_params(params.clone());
                    (!relevant.is_empty()).then(|| {
                        (
                            domain.gist_params(params.clone()),
                            multi.gist_params(&params),
                        )
                    })
                })
                .collect(),
        );
        self
    }

    pub fn involves_locals(&self) -> bool {
        self.pieces
            .iter()
            .any(|(domain, _)| domain.involves_locals())
    }
    pub fn involves_nan(&self) -> bool {
        self.pieces.iter().any(|(_, multi)| multi.involves_nan())
    }

    pub fn coalesce(mut self) -> Self {
        let mut grouped: Vec<(Set<D>, MultiAff<D, R>)> = Vec::new();
        for (domain, multi) in self.pieces.iter().cloned() {
            if domain.is_empty() {
                continue;
            }
            if let Some((existing_domain, _)) = grouped
                .iter_mut()
                .find(|(_, existing)| existing.plain_is_equal(&multi))
            {
                *existing_domain = existing_domain.clone().union(domain).coalesce();
            } else {
                grouped.push((domain.coalesce(), multi));
            }
        }
        self.pieces = Rc::new(grouped);
        self
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx.same(&other.ctx)
            && self.pieces.len() == other.pieces.len()
            && self.pieces.iter().zip(other.pieces.iter()).all(
                |((left_domain, left), (right_domain, right))| {
                    left_domain.core.params == right_domain.core.params
                        && left_domain.core.tuple == right_domain.core.tuple
                        && left_domain
                            .core
                            .relation
                            .is_equal(&right_domain.core.relation)
                        && left.plain_is_equal(right)
                },
            )
    }

    pub(crate) fn from_map_graph(map: crate::Map<D, R>) -> Option<Self> {
        if map.is_empty() {
            return None;
        }
        let ctx = map.ctx().clone();
        let mut pieces = Vec::new();
        for part in map.core.relation.parts() {
            let (domain, expressions) = affine_graph_part(
                &ctx,
                &map.core.params,
                &map.core.domain,
                &map.core.range,
                part,
            )?;
            pieces.push((
                Set::from_core(ctx.clone(), domain),
                MultiAff {
                    ctx: ctx.clone(),
                    params: map.core.params.clone(),
                    domain: map.core.domain.clone(),
                    range: map.core.range.clone(),
                    expressions: Rc::new(expressions),
                    marker: PhantomData,
                },
            ));
        }
        let result = Self {
            ctx,
            pieces: Rc::new(pieces),
        };
        result.as_map().is_equal(&map).then_some(result)
    }

    pub fn pullback_multi_aff<T: TupleSpec>(self, pullback: MultiAff<T, D>) -> PwMultiAff<T, R> {
        self.ctx.assert_same(&pullback.ctx);
        let pieces = self
            .pieces
            .iter()
            .map(|(domain, multi)| {
                (
                    Set::from_core(
                        self.ctx.clone(),
                        pullback_set_core(domain.core.as_ref(), &pullback),
                    ),
                    multi.clone().pullback_multi_aff(pullback.clone()),
                )
            })
            .filter(|(domain, _)| !domain.is_empty())
            .collect();
        PwMultiAff {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
        }
    }

    pub fn pullback_pw_multi_aff<T: TupleSpec>(
        self,
        pullback: PwMultiAff<T, D>,
    ) -> PwMultiAff<T, R> {
        self.ctx.assert_same(&pullback.ctx);
        let mut pieces = Vec::new();
        for (domain, multi) in self.pieces.iter() {
            for (pullback_domain, pullback_multi) in pullback.pieces.iter() {
                let mut preimage = Set::from_core(
                    self.ctx.clone(),
                    pullback_set_core(domain.core.as_ref(), pullback_multi),
                );
                preimage = preimage.intersect(pullback_domain.clone());
                if preimage.is_empty() {
                    continue;
                }
                pieces.push((
                    preimage,
                    multi.clone().pullback_multi_aff(pullback_multi.clone()),
                ));
            }
        }
        PwMultiAff {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
        }
        .coalesce()
    }
    pub fn as_map(&self) -> crate::Map<D, R> {
        self.pieces
            .iter()
            .map(|(domain, multi)| multi.as_map().intersect_domain(domain.clone()))
            .reduce(crate::Map::union)
            .expect("empty piecewise multi-affine expression has no map")
    }

    pub fn as_set(&self) -> Set<crate::Pair<D, R>> {
        self.as_map().wrap()
    }

    fn map_multi(&mut self, operation: impl Fn(MultiAff<D, R>) -> MultiAff<D, R>) {
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .map(|(domain, multi)| (domain, operation(multi)))
                .collect(),
        );
    }

    fn combine(
        &mut self,
        other: Self,
        operation: impl Fn(MultiAff<D, R>, MultiAff<D, R>) -> MultiAff<D, R>,
    ) {
        self.ctx.assert_same(&other.ctx);
        let mut pieces = Vec::new();
        for (left_domain, left) in self.pieces.iter() {
            for (right_domain, right) in other.pieces.iter() {
                let domain = left_domain.clone().intersect(right_domain.clone());
                if !domain.is_empty() {
                    pieces.push((domain, operation(left.clone(), right.clone())));
                }
            }
        }
        self.pieces = Rc::new(pieces);
    }
    pub fn to_multi_pw_aff(self) -> MultiPwAff<D, R> {
        MultiPwAff { inner: self }
    }

    pub fn erase(self) -> PwMultiAff<Dyn, Dyn> {
        PwMultiAff {
            ctx: self.ctx,
            pieces: Rc::new(
                self.pieces
                    .iter()
                    .cloned()
                    .map(|(set, multi)| (set.erase(), multi.erase()))
                    .collect(),
            ),
        }
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(
        self,
    ) -> PwMultiAff<crate::Role<D2>, crate::Role<R2>> {
        PwMultiAff {
            ctx: self.ctx,
            pieces: Rc::new(
                self.pieces
                    .iter()
                    .cloned()
                    .map(|(set, multi)| (set.assume_role(), multi.assume_roles()))
                    .collect(),
            ),
        }
    }

    pub fn widen_roles(self) -> PwMultiAff<D::Weakened, R::Weakened> {
        PwMultiAff {
            ctx: self.ctx,
            pieces: Rc::new(
                self.pieces
                    .iter()
                    .cloned()
                    .map(|(set, multi)| (set.widen_roles(), multi.widen_roles()))
                    .collect(),
            ),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Parse for PwMultiAff<D, R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let ParsedDocument { params, pieces } = crate::formula::parse_document(source)?;
        let pieces = pieces
            .into_iter()
            .map(|piece| multi_aff_piece(ctx, &params, piece))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some((_, first)) = pieces.first() {
            if pieces
                .iter()
                .any(|(_, multi)| multi.domain != first.domain || multi.range != first.range)
            {
                return Err(ParseError::new(
                    0,
                    "a PwMultiAff cannot contain multiple tuple spaces",
                ));
            }
        }
        Ok(Self {
            ctx: ctx.clone(),
            pieces: Rc::new(pieces),
        })
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for PwMultiAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.pieces.is_empty() {
            return formatter.write_str("{ }");
        }
        let params = &self.pieces[0].1.params;
        let prefix = if params.is_empty() {
            String::new()
        } else {
            format!("[{}] -> ", params.join(", "))
        };
        let pieces = self
            .pieces
            .iter()
            .map(|(domain, multi)| format_multi_piece(domain, multi))
            .collect::<Vec<_>>()
            .join("; ");
        write!(formatter, "{prefix}{{ {pieces} }}")
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for PwMultiAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

#[must_use]
pub struct MultiPwAff<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    inner: PwMultiAff<D, R>,
}

impl<D: TupleSpec, R: TupleSpec> Clone for MultiPwAff<D, R> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> MultiPwAff<D, R> {
    pub fn from_pw_multi_aff(value: PwMultiAff<D, R>) -> Self {
        Self { inner: value }
    }
    pub fn from_aff(value: Aff<D>) -> Self {
        Self {
            inner: MultiAff::<D, R>::from_aff(value).to_pw_multi_aff(),
        }
    }

    pub fn from_multi_aff(value: MultiAff<D, R>) -> Self {
        Self {
            inner: value.to_pw_multi_aff(),
        }
    }

    pub fn from_pw_aff(value: PwAff<D>) -> Self {
        Self {
            inner: PwMultiAff::<D, R>::from_pw_aff(value),
        }
    }

    pub(crate) fn from_pw_aff_components(
        ctx: &Context,
        range: TupleShape,
        values: Vec<PwAff<D>>,
    ) -> Self {
        assert_eq!(
            values.len(),
            range.arity(),
            "component count does not match range tuple"
        );
        let first = values
            .first()
            .expect("component construction requires a non-empty range");
        let mut partials = first
            .pieces
            .iter()
            .map(|piece| {
                (
                    Set::<D>::from_core(ctx.clone(), piece.domain.clone()),
                    vec![piece.expression.clone()],
                )
            })
            .collect::<Vec<_>>();
        for value in values.iter().skip(1) {
            let mut next = Vec::new();
            for (domain, expressions) in partials {
                for piece in value.pieces.iter() {
                    assert_eq!(
                        domain.core.tuple, piece.domain.tuple,
                        "piecewise affine domains do not match"
                    );
                    let common = domain
                        .clone()
                        .intersect(Set::<D>::from_core(ctx.clone(), piece.domain.clone()));
                    if common.is_empty() {
                        continue;
                    }
                    let params = common.core.params.clone();
                    let mut combined = expressions
                        .iter()
                        .cloned()
                        .map(|expression| {
                            align_native_aff(
                                ctx,
                                expression,
                                &domain.core.params,
                                &domain.core.tuple,
                                &params,
                            )
                        })
                        .collect::<Vec<_>>();
                    combined.push(align_native_aff(
                        ctx,
                        piece.expression.clone(),
                        &piece.domain.params,
                        &piece.domain.tuple,
                        &params,
                    ));
                    next.push((common, combined));
                }
            }
            partials = next;
        }
        let pieces = partials
            .into_iter()
            .map(|(domain, expressions)| {
                let multi = MultiAff {
                    ctx: ctx.clone(),
                    params: domain.core.params.clone(),
                    domain: domain.core.tuple.clone(),
                    range: range.clone(),
                    expressions: Rc::new(expressions),
                    marker: PhantomData,
                };
                (domain, multi)
            })
            .collect();
        Self {
            inner: PwMultiAff {
                ctx: ctx.clone(),
                pieces: Rc::new(pieces),
            },
        }
    }

    pub fn zero(space: crate::MapSpace<D, R>) -> Self {
        Self {
            inner: PwMultiAff::zero(space),
        }
    }

    pub fn identity_on_domain_space(space: crate::SetSpace<D>) -> Self {
        Self {
            inner: PwMultiAff::identity_on_domain_space(space),
        }
    }

    pub fn range_product<T: TupleSpec>(self, other: MultiPwAff<D, T>) -> MultiPwAff<D, Dyn> {
        MultiPwAff {
            inner: self.inner.range_product(other.inner),
        }
    }

    pub fn flat_range_product<T: TupleSpec>(self, other: MultiPwAff<D, T>) -> MultiPwAff<D, Dyn> {
        MultiPwAff {
            inner: self.inner.flat_range_product(other.inner),
        }
    }

    pub fn ctx(&self) -> &Context {
        self.inner.ctx()
    }

    pub fn space(&self) -> Space {
        self.inner.space()
    }

    pub fn as_multi_aff(&self) -> Option<MultiAff<D, R>> {
        self.inner.as_multi_aff()
    }

    pub fn as_map(&self) -> crate::Map<D, R> {
        self.inner.as_map()
    }

    pub fn as_set(&self) -> Set<crate::Pair<D, R>> {
        self.inner.as_set()
    }

    pub fn to_pw_multi_aff(self) -> PwMultiAff<D, R> {
        self.inner
    }

    pub fn add(self, other: Self) -> Self {
        Self {
            inner: self.inner.add(other.inner),
        }
    }

    pub fn sub(self, other: Self) -> Self {
        Self {
            inner: self.inner.sub(other.inner),
        }
    }

    pub fn neg(self) -> Self {
        Self {
            inner: self.inner.neg(),
        }
    }

    pub fn floor(self) -> Self {
        Self {
            inner: self.inner.floor(),
        }
    }

    pub fn scale(self, value: impl IntoVal) -> Self {
        Self {
            inner: self.inner.scale(value),
        }
    }

    pub fn scale_down(self, value: impl IntoVal) -> Self {
        Self {
            inner: self.inner.scale_down(value),
        }
    }

    pub fn scale_multi(self, values: MultiVal<R>) -> Self {
        Self {
            inner: self.inner.scale_multi(values),
        }
    }

    pub fn scale_down_multi(self, values: MultiVal<R>) -> Self {
        Self {
            inner: self.inner.scale_down_multi(values),
        }
    }

    pub fn add_constant(self, value: impl IntoVal) -> Self {
        Self {
            inner: self.inner.add_constant(value),
        }
    }

    pub fn add_constant_multi(self, values: MultiVal<R>) -> Self {
        Self {
            inner: self.inner.add_constant_multi(values),
        }
    }

    pub fn intersect_domain(self, domain: Set<D>) -> Self {
        Self {
            inner: self.inner.intersect_domain(domain),
        }
    }
    pub fn intersect_params(self, params: Set<Dyn>) -> Self {
        Self {
            inner: self.inner.intersect_params(params),
        }
    }

    pub fn gist(self, context: Set<D>) -> Self {
        Self {
            inner: self.inner.gist(context),
        }
    }

    pub fn gist_params(self, params: Set<Dyn>) -> Self {
        Self {
            inner: self.inner.gist_params(params),
        }
    }

    pub fn involves_locals(&self) -> bool {
        self.inner.involves_locals()
    }
    pub fn involves_nan(&self) -> bool {
        self.inner.involves_nan()
    }

    pub fn coalesce(self) -> Self {
        Self {
            inner: self.inner.coalesce(),
        }
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.inner.plain_is_equal(&other.inner)
    }
    pub fn len(&self) -> usize {
        self.inner
            .pieces
            .first()
            .map_or(0, |(_, multi)| multi.len())
    }

    pub fn at(&self, position: usize) -> PwAff<D> {
        assert!(
            position < self.len(),
            "piecewise affine position out of bounds"
        );
        PwAff {
            ctx: self.inner.ctx.clone(),
            pieces: Rc::new(
                self.inner
                    .pieces
                    .iter()
                    .map(|(domain, multi)| PwAffPiece {
                        domain: (*domain.core).clone(),
                        expression: multi.expressions[position].clone(),
                    })
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = PwAff<D>> + '_ {
        (0..self.len()).map(|position| self.at(position))
    }

    pub fn domain(&self) -> Set<D> {
        self.inner.domain()
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(
        self,
    ) -> MultiPwAff<crate::Role<D2>, crate::Role<R2>> {
        MultiPwAff {
            inner: self.inner.assume_roles(),
        }
    }

    pub fn widen_roles(self) -> MultiPwAff<D::Weakened, R::Weakened> {
        MultiPwAff {
            inner: self.inner.widen_roles(),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Parse for MultiPwAff<D, R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        Ok(Self {
            inner: PwMultiAff::parse(ctx, source)?,
        })
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for MultiPwAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.inner, formatter)
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for MultiPwAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

#[must_use]
pub struct UnionPwAff<D: TupleSpec = Dyn> {
    ctx: Context,
    pieces: Rc<Vec<PwAffPiece>>,
    marker: PhantomData<D>,
}

impl<D: TupleSpec> Clone for UnionPwAff<D> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            pieces: self.pieces.clone(),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec> UnionPwAff<D> {
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn domain(&self) -> crate::UnionSet<D> {
        crate::UnionSet {
            ctx: self.ctx.clone(),
            cores: Rc::new(
                self.pieces
                    .iter()
                    .map(|piece| piece.domain.clone())
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<D>, Aff<D>)> + '_ {
        self.pieces.iter().map(|piece| {
            (
                Set::from_core(self.ctx.clone(), piece.domain.clone()),
                Aff::from_core(
                    self.ctx.clone(),
                    AffCore {
                        params: piece.domain.params.clone(),
                        domain: piece.domain.tuple.clone(),
                        expression: piece.expression.clone(),
                    },
                ),
            )
        })
    }

    pub fn coalesce(mut self) -> Self {
        let mut grouped: Vec<PwAffPiece> = Vec::new();
        for piece in self.pieces.iter().cloned() {
            if piece.domain.relation.is_empty() {
                continue;
            }
            if let Some(existing) = grouped.iter_mut().find(|existing| {
                existing.domain.tuple == piece.domain.tuple
                    && existing.expression == piece.expression
            }) {
                let domain = Set::<D>::from_core(self.ctx.clone(), existing.domain.clone())
                    .union(Set::from_core(self.ctx.clone(), piece.domain))
                    .coalesce();
                existing.domain = domain.core.as_ref().clone();
            } else {
                grouped.push(piece);
            }
        }
        self.pieces = Rc::new(grouped);
        self
    }
    pub fn involves_nan(&self) -> bool {
        self.pieces.iter().any(|piece| piece.expression.is_nan())
    }

    pub fn bind_id(self, id: Id) -> crate::UnionSet<Dyn> {
        self.ctx.assert_same(id.ctx());
        self.pieces
            .iter()
            .cloned()
            .map(|piece| crate::UnionSet::from_set(bind_affine_piece(&self.ctx, piece, &id)))
            .reduce(crate::UnionSet::union)
            .unwrap_or_else(|| crate::UnionSet::empty_in(&self.ctx))
    }

    pub fn erase(self) -> UnionPwAff<Dyn> {
        UnionPwAff {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }

    pub fn assume_role<R: 'static>(self) -> UnionPwAff<crate::Role<R>> {
        UnionPwAff {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }
    pub fn from_pw_aff(value: PwAff<D>) -> Self {
        value.to_union_pw_aff()
    }

    pub fn intersect_domain(mut self, context: crate::UnionSet<D>) -> Self {
        self.ctx.assert_same(context.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|mut piece| {
                    let context = matching_union_set(&self.ctx, &context, &piece.domain.tuple)?;
                    let domain =
                        Set::<D>::from_core(self.ctx.clone(), piece.domain).intersect(context);
                    if domain.is_empty() {
                        None
                    } else {
                        piece.domain = domain.core.as_ref().clone();
                        Some(piece)
                    }
                })
                .collect(),
        );
        self
    }

    pub fn subtract_domain(mut self, context: crate::UnionSet<D>) -> Self {
        self.ctx.assert_same(context.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|mut piece| {
                    let Some(context) =
                        matching_union_set(&self.ctx, &context, &piece.domain.tuple)
                    else {
                        return Some(piece);
                    };
                    let domain =
                        Set::<D>::from_core(self.ctx.clone(), piece.domain).subtract(context);
                    if domain.is_empty() {
                        None
                    } else {
                        piece.domain = domain.core.as_ref().clone();
                        Some(piece)
                    }
                })
                .collect(),
        );
        self
    }

    pub fn intersect_params(mut self, params: Set<Dyn>) -> Self {
        self.ctx.assert_same(params.ctx());
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.domain = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                .intersect_params(params.clone())
                .core
                .as_ref()
                .clone();
        }
        self.coalesce()
    }

    pub fn drop_unused_params(mut self) -> Self {
        let parameter_count = self
            .pieces
            .first()
            .map_or(0, |piece| piece.domain.params.len());
        for position in (0..parameter_count).rev() {
            if self.pieces.iter().any(|piece| {
                piece.domain.relation.involves_dims(position, 1)
                    || piece.expression.depends_on_parameter(position)
            }) {
                continue;
            }
            for piece in Rc::make_mut(&mut self.pieces) {
                piece.domain.relation =
                    piece
                        .domain
                        .relation
                        .clone()
                        .project_out(SpaceDim::Param, position, 1);
                piece.domain.params.remove(position);
                piece.expression = piece.expression.clone().drop_parameter(position);
            }
        }
        self
    }

    pub fn gist(mut self, context: crate::UnionSet<D>) -> Self {
        self.ctx.assert_same(context.ctx());
        self.pieces = Rc::new(
            self.pieces
                .iter()
                .cloned()
                .filter_map(|mut piece| {
                    let domain_context =
                        matching_union_set(&self.ctx, &context, &piece.domain.tuple)?;
                    let overlap = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                        .intersect(domain_context.clone());
                    if overlap.is_empty() {
                        return None;
                    }
                    let affine = Aff::from_core(
                        self.ctx.clone(),
                        AffCore {
                            params: piece.domain.params.clone(),
                            domain: piece.domain.tuple.clone(),
                            expression: piece.expression,
                        },
                    )
                    .gist(&overlap);
                    let domain =
                        Set::<D>::from_core(self.ctx.clone(), piece.domain).gist(&domain_context);
                    piece.domain = domain.core.as_ref().clone();
                    piece.expression = affine.core.expression.clone();
                    Some(piece)
                })
                .collect(),
        );
        self
    }

    pub fn gist_params(mut self, context: Set<Dyn>) -> Self {
        self.ctx.assert_same(context.ctx());
        for piece in Rc::make_mut(&mut self.pieces) {
            let domain = Set::<D>::from_core(self.ctx.clone(), piece.domain.clone())
                .gist_params(context.clone());
            let affine: Aff<D> = Aff::from_core(
                self.ctx.clone(),
                AffCore {
                    params: piece.domain.params.clone(),
                    domain: piece.domain.tuple.clone(),
                    expression: piece.expression.clone(),
                },
            )
            .gist_params(&context);
            piece.domain = domain.core.as_ref().clone();
            piece.expression = affine.core.expression.clone();
        }
        self
    }

    pub fn as_pw_aff(&self) -> Option<PwAff<D>> {
        let first = self.pieces.first()?;
        if self
            .pieces
            .iter()
            .any(|piece| piece.domain.tuple != first.domain.tuple)
        {
            return None;
        }
        Some(PwAff {
            ctx: self.ctx.clone(),
            pieces: self.pieces.clone(),
            marker: PhantomData,
        })
    }
    pub fn add(self, other: Self) -> Self {
        self.combine(other, NativeAff::add)
    }

    pub fn sub(self, other: Self) -> Self {
        self.combine(other, NativeAff::sub)
    }

    pub fn union_add(self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        let mut pieces = Vec::new();
        for left in self.pieces.iter() {
            let mut remaining = Set::<D>::from_core(self.ctx.clone(), left.domain.clone());
            for right in other
                .pieces
                .iter()
                .filter(|right| right.domain.tuple == left.domain.tuple)
            {
                let right_domain = Set::<D>::from_core(self.ctx.clone(), right.domain.clone());
                let common = remaining.clone().intersect(right_domain.clone());
                if !common.is_empty() {
                    let params = common.core.params.clone();
                    let left_expression = align_native_aff(
                        &self.ctx,
                        left.expression.clone(),
                        &left.domain.params,
                        &left.domain.tuple,
                        &params,
                    );
                    let right_expression = align_native_aff(
                        &self.ctx,
                        right.expression.clone(),
                        &right.domain.params,
                        &right.domain.tuple,
                        &params,
                    );
                    pieces.push(PwAffPiece {
                        domain: common.core.as_ref().clone(),
                        expression: left_expression.add(right_expression),
                    });
                }
                remaining = remaining.subtract(right_domain);
            }
            if !remaining.is_empty() {
                pieces.push(PwAffPiece {
                    domain: remaining.core.as_ref().clone(),
                    expression: left.expression.clone(),
                });
            }
        }
        for right in other.pieces.iter() {
            let mut remaining = Set::<D>::from_core(self.ctx.clone(), right.domain.clone());
            for left in self
                .pieces
                .iter()
                .filter(|left| left.domain.tuple == right.domain.tuple)
            {
                remaining =
                    remaining.subtract(Set::<D>::from_core(self.ctx.clone(), left.domain.clone()));
            }
            if !remaining.is_empty() {
                pieces.push(PwAffPiece {
                    domain: remaining.core.as_ref().clone(),
                    expression: right.expression.clone(),
                });
            }
        }
        Self {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
            marker: PhantomData,
        }
        .coalesce()
    }

    pub fn neg(mut self) -> Self {
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().neg();
        }
        self
    }

    pub fn floor(mut self) -> Self {
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().floor();
        }
        self
    }

    pub fn scale(mut self, value: impl IntoVal) -> Self {
        let value = checked_affine_scalar(value.into_val(&self.ctx), false, false);
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().scale(value.clone());
        }
        self
    }

    pub fn scale_down(mut self, value: impl IntoVal) -> Self {
        let value = checked_affine_scalar(value.into_val(&self.ctx), true, false);
        for piece in Rc::make_mut(&mut self.pieces) {
            piece.expression = piece.expression.clone().scale(value.clone().recip());
        }
        self
    }

    pub fn add_constant(mut self, value: impl IntoVal) -> Self {
        let value = checked_affine_scalar(value.into_val(&self.ctx), false, false);
        for piece in Rc::make_mut(&mut self.pieces) {
            let constant =
                NativeAff::from_rational(piece.expression.local_space.clone(), value.clone());
            piece.expression = piece.expression.clone().add(constant);
        }
        self
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        let left = self.clone().coalesce();
        let right = other.clone().coalesce();
        left.ctx.same(&right.ctx)
            && left.pieces.len() == right.pieces.len()
            && left.pieces.iter().all(|left_piece| {
                right.pieces.iter().any(|right_piece| {
                    left_piece.domain.tuple == right_piece.domain.tuple
                        && left_piece.expression == right_piece.expression
                        && Set::<D>::from_core(self.ctx.clone(), left_piece.domain.clone())
                            .is_equal(&Set::<D>::from_core(
                                other.ctx.clone(),
                                right_piece.domain.clone(),
                            ))
                })
            })
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        if !self.domain().is_equal(&other.domain()) {
            return false;
        }
        self.pieces.iter().all(|left| {
            other.pieces.iter().all(|right| {
                if left.domain.tuple != right.domain.tuple {
                    return true;
                }
                let common = Set::<D>::from_core(self.ctx.clone(), left.domain.clone())
                    .intersect(Set::<D>::from_core(self.ctx.clone(), right.domain.clone()));
                if common.is_empty() {
                    return true;
                }
                let params = common.core.params.clone();
                let left_expression = align_native_aff(
                    &self.ctx,
                    left.expression.clone(),
                    &left.domain.params,
                    &left.domain.tuple,
                    &params,
                );
                let right_expression = align_native_aff(
                    &self.ctx,
                    right.expression.clone(),
                    &right.domain.params,
                    &right.domain.tuple,
                    &params,
                );
                let unequal = native_aff_comparison(
                    &self.ctx,
                    &params,
                    &left.domain.tuple,
                    left_expression,
                    right_expression,
                    CompareOp::Ne,
                );
                common.core.relation.clone().intersect(unequal).is_empty()
            })
        })
    }

    pub fn pullback_union_pw_multi_aff<T: TupleSpec>(
        self,
        pullback: UnionPwMultiAff<T, D>,
    ) -> UnionPwAff<T> {
        self.ctx.assert_same(pullback.ctx());
        let mut pieces = Vec::new();
        for piece in self.pieces.iter() {
            for (pullback_domain, multi) in pullback.inner.pieces.iter() {
                if piece.domain.tuple != multi.range {
                    continue;
                }
                let domain =
                    Set::<T>::from_core(self.ctx.clone(), pullback_set_core(&piece.domain, multi))
                        .intersect(pullback_domain.clone());
                if domain.is_empty() {
                    continue;
                }
                pieces.push(PwAffPiece {
                    domain: domain.core.as_ref().clone(),
                    expression: compose_native_aff(
                        &self.ctx,
                        &piece.expression,
                        &piece.domain.params,
                        &multi.expressions,
                        &multi.params,
                        &multi.domain,
                    )
                    .1,
                });
            }
        }
        UnionPwAff {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
            marker: PhantomData,
        }
        .coalesce()
    }

    fn combine(self, other: Self, operation: impl Fn(NativeAff, NativeAff) -> NativeAff) -> Self {
        self.ctx.assert_same(&other.ctx);
        let mut pieces = Vec::new();
        for left in self.pieces.iter() {
            for right in other.pieces.iter() {
                if left.domain.tuple != right.domain.tuple {
                    continue;
                }
                let common = Set::<D>::from_core(self.ctx.clone(), left.domain.clone())
                    .intersect(Set::<D>::from_core(self.ctx.clone(), right.domain.clone()));
                if common.is_empty() {
                    continue;
                }
                let params = common.core.params.clone();
                let left_expression = align_native_aff(
                    &self.ctx,
                    left.expression.clone(),
                    &left.domain.params,
                    &left.domain.tuple,
                    &params,
                );
                let right_expression = align_native_aff(
                    &self.ctx,
                    right.expression.clone(),
                    &right.domain.params,
                    &right.domain.tuple,
                    &params,
                );
                pieces.push(PwAffPiece {
                    domain: common.core.as_ref().clone(),
                    expression: operation(left_expression, right_expression),
                });
            }
        }
        Self {
            ctx: self.ctx,
            pieces: Rc::new(pieces),
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> UnionPwAff<D::Weakened> {
        UnionPwAff {
            ctx: self.ctx,
            pieces: self.pieces,
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec> Parse for UnionPwAff<D> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let ParsedDocument { params, pieces } = crate::formula::parse_document(source)?;
        let pieces = pieces
            .into_iter()
            .map(|piece| {
                let (tuple, expression, condition) = canonicalize_aff_piece(&params, piece)?;
                check_set_spec::<D>(ctx, &params, &tuple)?;
                Ok(PwAffPiece {
                    domain: compile_set_core(ctx, &params, &tuple, &condition)?,
                    expression: compile_aff_expression(ctx, &params, &tuple, &expression)?,
                })
            })
            .collect::<Result<Vec<_>, ParseError>>()?;
        Ok(Self {
            ctx: ctx.clone(),
            pieces: Rc::new(pieces),
            marker: PhantomData,
        })
    }
}

impl<D: TupleSpec> fmt::Display for UnionPwAff<D> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let pw = PwAff::<D> {
            ctx: self.ctx.clone(),
            pieces: self.pieces.clone(),
            marker: PhantomData,
        };
        fmt::Display::fmt(&pw, formatter)
    }
}

impl<D: TupleSpec> fmt::Debug for UnionPwAff<D> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

#[must_use]
pub struct UnionPwMultiAff<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    inner: PwMultiAff<D, R>,
}

impl<D: TupleSpec, R: TupleSpec> Clone for UnionPwMultiAff<D, R> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> UnionPwMultiAff<D, R> {
    pub fn ctx(&self) -> &Context {
        self.inner.ctx()
    }
    pub fn from_pw_multi_aff(value: PwMultiAff<D, R>) -> Self {
        Self { inner: value }
    }

    pub fn len(&self) -> usize {
        let mut spaces: Vec<(&TupleShape, &TupleShape)> = Vec::new();
        for (_, multi) in self.inner.pieces.iter() {
            if !spaces
                .iter()
                .any(|(domain, range)| **domain == multi.domain && **range == multi.range)
            {
                spaces.push((&multi.domain, &multi.range));
            }
        }
        spaces.len()
    }

    pub fn at(&self, position: usize) -> UnionPwAff<D> {
        self.inner.at(position).to_union_pw_aff()
    }

    pub fn space(&self) -> Space {
        let params = self
            .inner
            .pieces
            .first()
            .map_or(&[][..], |(_, multi)| multi.params.as_slice());
        params.iter().enumerate().fold(
            Space::params(&self.inner.ctx, params.len()),
            |space, (position, name)| {
                space.set_dim_id(
                    SpaceDim::Param,
                    position,
                    Id::new(&self.inner.ctx, name.clone()),
                )
            },
        )
    }
    pub fn as_pw_multi_aff(&self) -> Option<PwMultiAff<D, R>> {
        let (_, first) = self.inner.pieces.first()?;
        if self
            .inner
            .pieces
            .iter()
            .any(|(_, multi)| multi.domain != first.domain || multi.range != first.range)
        {
            return None;
        }
        Some(self.inner.clone())
    }

    pub fn plain_is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    pub fn as_union_map(&self) -> UnionMap<D, R> {
        self.inner
            .pieces
            .iter()
            .map(|(domain, multi)| {
                UnionMap::from_map(multi.as_map().intersect_domain(domain.clone()))
            })
            .reduce(UnionMap::union)
            .unwrap_or_else(|| UnionMap::empty_in(&self.inner.ctx))
    }

    pub fn intersect_domain(mut self, context: crate::UnionSet<D>) -> Self {
        self.inner.ctx.assert_same(context.ctx());
        self.inner.pieces = Rc::new(
            self.inner
                .pieces
                .iter()
                .cloned()
                .filter_map(|(domain, multi)| {
                    let context =
                        matching_union_set(&self.inner.ctx, &context, &domain.core.tuple)?;
                    let domain = domain.intersect(context);
                    (!domain.is_empty()).then_some((domain, multi))
                })
                .collect(),
        );
        self
    }

    pub fn gist(mut self, context: crate::UnionSet<D>) -> Self {
        self.inner.ctx.assert_same(context.ctx());
        self.inner.pieces = Rc::new(
            self.inner
                .pieces
                .iter()
                .cloned()
                .filter_map(|(domain, multi)| {
                    let context =
                        matching_union_set(&self.inner.ctx, &context, &domain.core.tuple)?;
                    let relevant = domain.clone().intersect(context.clone());
                    (!relevant.is_empty()).then(|| (domain.gist(&context), multi.gist(&relevant)))
                })
                .collect(),
        );
        self
    }

    pub fn intersect_params(self, params: Set<Dyn>) -> Self {
        Self {
            inner: self.inner.intersect_params(params),
        }
    }

    pub fn subtract_domain(mut self, context: crate::UnionSet<D>) -> Self {
        self.inner.ctx.assert_same(context.ctx());
        self.inner.pieces = Rc::new(
            self.inner
                .pieces
                .iter()
                .cloned()
                .filter_map(|(mut domain, multi)| {
                    let tuple = domain.core.tuple.clone();
                    for core in context.cores.iter().filter(|core| core.tuple == tuple) {
                        domain = domain
                            .subtract(Set::<D>::from_core(self.inner.ctx.clone(), core.clone()));
                    }
                    (!domain.is_empty()).then_some((domain, multi))
                })
                .collect(),
        );
        self
    }

    pub fn drop_unused_params(self) -> Self {
        Self {
            inner: self.inner.drop_unused_params(),
        }
    }

    pub fn involves_locals(&self) -> bool {
        self.inner.involves_locals()
    }

    pub fn union_add(self, other: Self) -> Self {
        Self {
            inner: self.inner.union_add(other.inner),
        }
    }

    pub fn range_product<T: TupleSpec>(
        self,
        other: UnionPwMultiAff<D, T>,
    ) -> UnionPwMultiAff<D, Dyn> {
        self.union_range_product(other, false)
    }

    pub fn flat_range_product<T: TupleSpec>(
        self,
        other: UnionPwMultiAff<D, T>,
    ) -> UnionPwMultiAff<D, Dyn> {
        self.union_range_product(other, true)
    }

    fn union_range_product<T: TupleSpec>(
        self,
        other: UnionPwMultiAff<D, T>,
        flatten: bool,
    ) -> UnionPwMultiAff<D, Dyn> {
        self.inner.ctx.assert_same(&other.inner.ctx);
        let mut pieces = Vec::new();
        for (left_domain, left) in self.inner.pieces.iter() {
            for (right_domain, right) in other.inner.pieces.iter() {
                if left.domain != right.domain {
                    continue;
                }
                let domain = left_domain.clone().intersect(right_domain.clone());
                if domain.is_empty() {
                    continue;
                }
                let multi = if flatten {
                    left.clone().flat_range_product(right.clone())
                } else {
                    left.clone().range_product(right.clone())
                };
                pieces.push((domain, multi));
            }
        }
        UnionPwMultiAff {
            inner: PwMultiAff {
                ctx: self.inner.ctx,
                pieces: Rc::new(pieces),
            },
        }
    }

    pub fn gist_params(self, context: Set<Dyn>) -> Self {
        Self {
            inner: self.inner.gist_params(context),
        }
    }
    fn combine_matching(
        self,
        other: Self,
        operation: impl Fn(MultiAff<D, R>, MultiAff<D, R>) -> MultiAff<D, R>,
    ) -> Self {
        self.inner.ctx.assert_same(&other.inner.ctx);
        let mut pieces = Vec::new();
        for (left_domain, left) in self.inner.pieces.iter() {
            for (right_domain, right) in other.inner.pieces.iter() {
                if left.domain != right.domain || left.range != right.range {
                    continue;
                }
                let domain = left_domain.clone().intersect(right_domain.clone());
                if !domain.is_empty() {
                    pieces.push((domain, operation(left.clone(), right.clone())));
                }
            }
        }
        Self {
            inner: PwMultiAff {
                ctx: self.inner.ctx,
                pieces: Rc::new(pieces),
            },
        }
    }

    pub fn add(self, other: Self) -> Self {
        self.combine_matching(other, MultiAff::add)
    }

    pub fn sub(self, other: Self) -> Self {
        self.combine_matching(other, MultiAff::sub)
    }

    pub fn neg(self) -> Self {
        Self {
            inner: self.inner.neg(),
        }
    }

    pub fn floor(self) -> Self {
        Self {
            inner: self.inner.floor(),
        }
    }

    pub fn scale(self, value: impl IntoVal) -> Self {
        Self {
            inner: self.inner.scale(value),
        }
    }

    pub fn scale_down(self, value: impl IntoVal) -> Self {
        Self {
            inner: self.inner.scale_down(value),
        }
    }

    pub fn add_constant(self, value: impl IntoVal) -> Self {
        Self {
            inner: self.inner.add_constant(value),
        }
    }

    pub fn add_constant_multi(self, values: MultiVal<R>) -> Self {
        Self {
            inner: self.inner.add_constant_multi(values),
        }
    }

    pub fn pullback_union_pw_multi_aff<T: TupleSpec>(
        self,
        pullback: UnionPwMultiAff<T, D>,
    ) -> UnionPwMultiAff<T, R> {
        self.inner.ctx.assert_same(&pullback.inner.ctx);
        let mut pieces = Vec::new();
        for (domain, multi) in self.inner.pieces.iter() {
            for (pullback_domain, pullback_multi) in pullback.inner.pieces.iter() {
                if domain.core.tuple != pullback_multi.range {
                    continue;
                }
                let mut preimage = Set::from_core(
                    self.inner.ctx.clone(),
                    pullback_set_core(domain.core.as_ref(), pullback_multi),
                );
                preimage = preimage.intersect(pullback_domain.clone());
                if preimage.is_empty() {
                    continue;
                }
                pieces.push((
                    preimage,
                    multi.clone().pullback_multi_aff(pullback_multi.clone()),
                ));
            }
        }
        UnionPwMultiAff {
            inner: PwMultiAff {
                ctx: self.inner.ctx,
                pieces: Rc::new(pieces),
            },
        }
        .coalesce()
    }

    pub fn apply_union_pw_multi_aff<T: TupleSpec>(
        self,
        after: UnionPwMultiAff<R, T>,
    ) -> UnionPwMultiAff<D, T> {
        after.pullback_union_pw_multi_aff(self)
    }

    pub fn coalesce(self) -> Self {
        Self {
            inner: self.inner.coalesce(),
        }
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.inner.plain_is_equal(&other.inner)
    }
    pub fn domain(&self) -> crate::UnionSet<D> {
        crate::UnionSet {
            ctx: self.inner.ctx.clone(),
            cores: Rc::new(
                self.inner
                    .pieces
                    .iter()
                    .map(|(domain, _)| (*domain.core).clone())
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<D>, MultiAff<D, R>)> + '_ {
        self.inner.pieces()
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(
        self,
    ) -> UnionPwMultiAff<crate::Role<D2>, crate::Role<R2>> {
        UnionPwMultiAff {
            inner: self.inner.assume_roles(),
        }
    }

    pub fn widen_roles(self) -> UnionPwMultiAff<D::Weakened, R::Weakened> {
        UnionPwMultiAff {
            inner: self.inner.widen_roles(),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Parse for UnionPwMultiAff<D, R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let ParsedDocument { params, pieces } = crate::formula::parse_document(source)?;
        let pieces = pieces
            .into_iter()
            .map(|piece| multi_aff_piece(ctx, &params, piece))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            inner: PwMultiAff {
                ctx: ctx.clone(),
                pieces: Rc::new(pieces),
            },
        })
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for UnionPwMultiAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.inner, formatter)
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for UnionPwMultiAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

#[must_use]
pub struct MultiUnionPwAff<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    ctx: Context,
    components: Rc<Vec<UnionPwAff<D>>>,
    marker: PhantomData<R>,
}

impl<D: TupleSpec, R: TupleSpec> Clone for MultiUnionPwAff<D, R> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            components: self.components.clone(),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> MultiUnionPwAff<D, R> {
    pub fn zero(ctx: &Context) -> Self {
        let range_space = Space::set(ctx, 0, 0);
        assert!(
            R::matches(&range_space, SpaceTuple::Set),
            "zero-dimensional result tuple does not match {:?}",
            R::expectation()
        );
        Self {
            ctx: ctx.clone(),
            components: Rc::new(Vec::new()),
            marker: PhantomData,
        }
    }

    pub fn from_components(components: Vec<UnionPwAff<D>>) -> Self {
        let ctx = components
            .first()
            .expect("a multi union piecewise affine needs a context witness")
            .ctx()
            .clone();
        let range_space = Space::set(&ctx, 0, components.len());
        assert!(
            R::matches(&range_space, SpaceTuple::Set),
            "result tuple does not match {:?}",
            R::expectation()
        );
        Self {
            ctx,
            components: Rc::new(components),
            marker: PhantomData,
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }
    pub fn from_union_pw_aff(value: UnionPwAff<D>) -> Self {
        Self::from_components(vec![value])
    }

    pub fn from_multi_pw_aff(value: MultiPwAff<D, R>) -> Self {
        let components = value.iter().map(PwAff::to_union_pw_aff).collect();
        Self {
            ctx: value.ctx().clone(),
            components: Rc::new(components),
            marker: PhantomData,
        }
    }

    pub fn space(&self) -> Space {
        Space::set(&self.ctx, 0, self.components.len())
    }

    pub fn domain(&self) -> crate::UnionSet<D> {
        self.components
            .iter()
            .map(UnionPwAff::domain)
            .reduce(crate::UnionSet::union)
            .unwrap_or_else(|| crate::UnionSet::empty_in(&self.ctx))
    }

    pub fn add(mut self, other: Self) -> Self {
        self.combine(other, UnionPwAff::add);
        self
    }

    pub fn sub(mut self, other: Self) -> Self {
        self.combine(other, UnionPwAff::sub);
        self
    }

    pub fn neg(mut self) -> Self {
        self.map_components(UnionPwAff::neg);
        self
    }

    pub fn floor(mut self) -> Self {
        self.map_components(UnionPwAff::floor);
        self
    }

    pub fn scale(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        self.map_components(|component| component.scale(value.clone()));
        self
    }

    pub fn scale_down(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        self.map_components(|component| component.scale_down(value.clone()));
        self
    }
    pub fn scale_multi(mut self, values: MultiVal<R>) -> Self {
        self.ctx.assert_same(values.ctx());
        assert_eq!(
            self.components.len(),
            values.len(),
            "range sizes do not match"
        );
        self.components = Rc::new(
            self.components
                .iter()
                .cloned()
                .zip(values.iter())
                .map(|(component, value)| component.scale(value.clone()))
                .collect(),
        );
        self
    }

    pub fn scale_down_multi(mut self, values: MultiVal<R>) -> Self {
        self.ctx.assert_same(values.ctx());
        assert_eq!(
            self.components.len(),
            values.len(),
            "range sizes do not match"
        );
        self.components = Rc::new(
            self.components
                .iter()
                .cloned()
                .zip(values.iter())
                .map(|(component, value)| component.scale_down(value.clone()))
                .collect(),
        );
        self
    }

    pub fn add_constant(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        self.map_components(|component| component.add_constant(value.clone()));
        self
    }

    pub fn set(mut self, position: usize, value: UnionPwAff<D>) -> Self {
        self.ctx.assert_same(value.ctx());
        assert!(
            position < self.components.len(),
            "multi union affine position out of bounds"
        );
        Rc::make_mut(&mut self.components)[position] = value;
        self
    }

    pub fn range_product<T: TupleSpec>(
        self,
        other: MultiUnionPwAff<D, T>,
    ) -> MultiUnionPwAff<D, Dyn> {
        self.ctx.assert_same(&other.ctx);
        let mut components = self.components.iter().cloned().collect::<Vec<_>>();
        components.extend(other.components.iter().cloned());
        MultiUnionPwAff {
            ctx: self.ctx,
            components: Rc::new(components),
            marker: PhantomData,
        }
    }

    pub fn flat_range_product<T: TupleSpec>(
        self,
        other: MultiUnionPwAff<D, T>,
    ) -> MultiUnionPwAff<D, Dyn> {
        self.range_product(other)
    }

    pub fn union_add(mut self, other: Self) -> Self {
        self.combine(other, UnionPwAff::union_add);
        self
    }

    pub fn intersect_domain(mut self, context: crate::UnionSet<D>) -> Self {
        self.map_components(|component| component.intersect_domain(context.clone()));
        self
    }

    pub fn intersect_params(mut self, params: Set<Dyn>) -> Self {
        self.map_components(|component| component.intersect_params(params.clone()));
        self
    }

    pub fn gist(mut self, context: crate::UnionSet<D>) -> Self {
        self.map_components(|component| component.gist(context.clone()));
        self
    }

    pub fn gist_params(mut self, params: Set<Dyn>) -> Self {
        self.map_components(|component| component.gist_params(params.clone()));
        self
    }

    pub fn pullback_union_pw_multi_aff<T: TupleSpec>(
        self,
        pullback: UnionPwMultiAff<T, D>,
    ) -> MultiUnionPwAff<T, R> {
        MultiUnionPwAff {
            ctx: self.ctx,
            components: Rc::new(
                self.components
                    .iter()
                    .cloned()
                    .map(|component| component.pullback_union_pw_multi_aff(pullback.clone()))
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn coalesce(mut self) -> Self {
        self.map_components(UnionPwAff::coalesce);
        self
    }
    pub fn involves_nan(&self) -> bool {
        self.components.iter().any(UnionPwAff::involves_nan)
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx.same(&other.ctx)
            && self.components.len() == other.components.len()
            && self
                .components
                .iter()
                .zip(other.components.iter())
                .all(|(left, right)| left.plain_is_equal(right))
    }

    fn map_components(&mut self, operation: impl Fn(UnionPwAff<D>) -> UnionPwAff<D>) {
        self.components = Rc::new(self.components.iter().cloned().map(operation).collect());
    }

    fn combine(
        &mut self,
        other: Self,
        operation: impl Fn(UnionPwAff<D>, UnionPwAff<D>) -> UnionPwAff<D>,
    ) {
        self.ctx.assert_same(&other.ctx);
        assert_eq!(
            self.components.len(),
            other.components.len(),
            "range sizes do not match"
        );
        self.components = Rc::new(
            self.components
                .iter()
                .cloned()
                .zip(other.components.iter().cloned())
                .map(|(left, right)| operation(left, right))
                .collect(),
        );
    }
    pub fn len(&self) -> usize {
        self.components.len()
    }

    pub fn is_empty(&self) -> bool {
        self.components.is_empty()
    }
    pub fn as_union_map(&self) -> UnionMap<D, Dyn> {
        let Some(first) = self.components.first() else {
            return UnionMap::empty_in(&self.ctx);
        };
        let mut partials = first
            .pieces
            .iter()
            .map(|piece| (piece.domain.clone(), vec![piece.expression.clone()]))
            .collect::<Vec<_>>();
        for component in self.components.iter().skip(1) {
            let mut next = Vec::new();
            for (domain, expressions) in partials {
                for piece in component
                    .pieces
                    .iter()
                    .filter(|piece| piece.domain.tuple == domain.tuple)
                {
                    let common = Set::<D>::from_core(self.ctx.clone(), domain.clone())
                        .intersect(Set::<D>::from_core(self.ctx.clone(), piece.domain.clone()));
                    if common.is_empty() {
                        continue;
                    }
                    let params = common.core.params.clone();
                    let mut combined = expressions
                        .iter()
                        .cloned()
                        .map(|expression| {
                            align_native_aff(
                                &self.ctx,
                                expression,
                                &domain.params,
                                &domain.tuple,
                                &params,
                            )
                        })
                        .collect::<Vec<_>>();
                    combined.push(align_native_aff(
                        &self.ctx,
                        piece.expression.clone(),
                        &piece.domain.params,
                        &piece.domain.tuple,
                        &params,
                    ));
                    next.push((common.core.as_ref().clone(), combined));
                }
            }
            partials = next;
        }
        let cores = partials
            .into_iter()
            .map(|(domain, expressions)| {
                let range = TupleShape::Flat {
                    name: None,
                    arity: expressions.len(),
                };
                MultiAff::<D, Dyn> {
                    ctx: self.ctx.clone(),
                    params: domain.params.clone(),
                    domain: domain.tuple.clone(),
                    range,
                    expressions: Rc::new(expressions),
                    marker: PhantomData,
                }
                .as_map()
                .intersect_domain(Set::<D>::from_core(self.ctx.clone(), domain))
                .core
                .as_ref()
                .clone()
            })
            .collect();
        UnionMap::from_cores(self.ctx.clone(), cores)
    }

    pub fn at(&self, position: usize) -> &UnionPwAff<D> {
        &self.components[position]
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &UnionPwAff<D>> {
        self.components.iter()
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(
        self,
    ) -> MultiUnionPwAff<crate::Role<D2>, crate::Role<R2>> {
        MultiUnionPwAff {
            ctx: self.ctx,
            components: Rc::new(
                self.components
                    .iter()
                    .cloned()
                    .map(UnionPwAff::assume_role)
                    .collect(),
            ),
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> MultiUnionPwAff<D::Weakened, R::Weakened> {
        MultiUnionPwAff {
            ctx: self.ctx,
            components: Rc::new(
                self.components
                    .iter()
                    .cloned()
                    .map(UnionPwAff::widen_roles)
                    .collect(),
            ),
            marker: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Parse for MultiUnionPwAff<D, R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let source = source.trim();
        let parameter_arrow = source
            .find("->")
            .filter(|arrow| source.find('{').is_none_or(|brace| *arrow < brace));
        let (parameters, list) = if let Some(arrow) = parameter_arrow {
            (Some(source[..arrow].trim()), source[arrow + 2..].trim())
        } else {
            (None, source)
        };
        let components = split_top_level_list(list)?
            .into_iter()
            .map(|component| match parameters {
                Some(parameters) => format!("{parameters} -> {component}"),
                None => component.to_owned(),
            })
            .map(|component| UnionPwAff::parse(ctx, &component))
            .collect::<Result<Vec<_>, _>>()?;
        let range_space = Space::set(ctx, 0, components.len());
        if !R::matches(&range_space, SpaceTuple::Set) {
            return Err(ParseError::new(
                0,
                format!("result tuple does not match {:?}", R::expectation()),
            ));
        }
        Ok(Self::from_components(components))
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for MultiUnionPwAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "[{}]",
            self.components
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for MultiUnionPwAff<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}
#[must_use]
pub struct MultiVal<R: TupleSpec = Dyn> {
    ctx: Context,
    values: Rc<Vec<Val>>,
    marker: PhantomData<R>,
}

impl<R: TupleSpec> Clone for MultiVal<R> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            values: self.values.clone(),
            marker: PhantomData,
        }
    }
}

impl<R: TupleSpec> MultiVal<R> {
    pub fn from_values(ctx: &Context, values: impl IntoIterator<Item = impl IntoVal>) -> Self {
        let values = values
            .into_iter()
            .map(|value| value.into_val(ctx))
            .collect::<Vec<_>>();
        let space = Space::set(ctx, 0, values.len());
        assert!(
            R::matches(&space, SpaceTuple::Set),
            "multi-value result tuple does not match {:?}",
            R::expectation()
        );
        Self {
            ctx: ctx.clone(),
            values: Rc::new(values),
            marker: PhantomData,
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }
    pub fn zero(space: Space) -> Self {
        let ctx = space.ctx().clone();
        let length = space.dim(SpaceDim::Set);
        assert!(
            R::matches(&space, SpaceTuple::Set),
            "multi-value result tuple does not match {:?}",
            R::expectation()
        );
        Self {
            ctx: ctx.clone(),
            values: Rc::new((0..length).map(|_| Val::zero(&ctx)).collect()),
            marker: PhantomData,
        }
    }

    pub fn space(&self) -> Space {
        Space::set(&self.ctx, 0, self.values.len())
    }

    pub fn set(mut self, position: usize, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        let values = Rc::make_mut(&mut self.values);
        assert!(
            position < values.len(),
            "multi-value position out of bounds"
        );
        values[position] = value;
        self
    }

    pub fn add(self, other: Self) -> Self {
        self.combine(other, |left, right| left.add(right))
    }

    pub fn sub(self, other: Self) -> Self {
        self.combine(other, |left, right| left.sub(right))
    }

    pub fn min(self, other: Self) -> Self {
        self.combine(
            other,
            |left, right| if left <= right { left } else { right },
        )
    }

    pub fn max(self, other: Self) -> Self {
        self.combine(
            other,
            |left, right| if left >= right { left } else { right },
        )
    }

    pub fn add_val(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        for element in Rc::make_mut(&mut self.values) {
            *element = element.clone().add(value.clone());
        }
        self
    }

    pub fn scale(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        for element in Rc::make_mut(&mut self.values) {
            *element = element.clone().mul(value.clone());
        }
        self
    }

    pub fn scale_down(mut self, value: impl IntoVal) -> Self {
        let value = value.into_val(&self.ctx);
        for element in Rc::make_mut(&mut self.values) {
            *element = element.clone().div(value.clone());
        }
        self
    }

    pub fn scale_multi(self, other: Self) -> Self {
        self.combine(other, |left, right| left.mul(right))
    }

    pub fn scale_down_multi(self, other: Self) -> Self {
        self.combine(other, |left, right| left.div(right))
    }

    pub fn neg(mut self) -> Self {
        for element in Rc::make_mut(&mut self.values) {
            *element = element.clone().neg();
        }
        self
    }

    pub fn involves_nan(&self) -> bool {
        self.values.iter().any(Val::is_nan)
    }

    pub fn is_equal(&self, other: &Self) -> bool {
        self.ctx.same(&other.ctx) && self.values == other.values
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.is_equal(other)
    }

    pub fn product<T: TupleSpec>(self, other: MultiVal<T>) -> MultiVal<crate::Pair<R, T>> {
        self.ctx.assert_same(&other.ctx);
        let mut values = self.values.iter().cloned().collect::<Vec<_>>();
        values.extend(other.values.iter().cloned());
        MultiVal {
            ctx: self.ctx,
            values: Rc::new(values),
            marker: PhantomData,
        }
    }

    pub fn range_product<T: TupleSpec>(self, other: MultiVal<T>) -> MultiVal<crate::Pair<R, T>> {
        self.product(other)
    }

    pub fn flat_range_product<T: TupleSpec>(self, other: MultiVal<T>) -> MultiVal<Dyn> {
        self.product(other).erase()
    }

    fn combine(mut self, other: Self, operation: impl Fn(Val, Val) -> Val) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert_eq!(
            self.values.len(),
            other.values.len(),
            "multi-value lengths do not match"
        );
        let values = Rc::make_mut(&mut self.values);
        for (left, right) in values.iter_mut().zip(other.values.iter()) {
            *left = operation(left.clone(), right.clone());
        }
        self
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn at(&self, position: usize) -> &Val {
        &self.values[position]
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Val> {
        self.values.iter()
    }

    pub fn erase(self) -> MultiVal<Dyn> {
        MultiVal {
            ctx: self.ctx,
            values: self.values,
            marker: PhantomData,
        }
    }

    pub fn assume_role<T: 'static>(self) -> MultiVal<crate::Role<T>> {
        MultiVal {
            ctx: self.ctx,
            values: self.values,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> MultiVal<R::Weakened> {
        MultiVal {
            ctx: self.ctx,
            values: self.values,
            marker: PhantomData,
        }
    }
}

impl<T: 'static> MultiVal<crate::Role<T>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<MultiVal<crate::Fixed<T, N>>, crate::TupleCheckError<Self>> {
        if self.values.len() == N {
            Ok(MultiVal {
                ctx: self.ctx,
                values: self.values,
                marker: PhantomData,
            })
        } else {
            Err(crate::TupleCheckError {
                actual_arity: self.values.len(),
                value: self,
                expected: crate::TupleExpectation::FixedArity(N),
                actual_name: None,
            })
        }
    }
}

impl<R: TupleSpec> Parse for MultiVal<R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let trimmed = source.trim();
        let start = trimmed
            .find('[')
            .ok_or_else(|| ParseError::new(0, "expected '[' in multi-value"))?;
        let end = trimmed
            .rfind(']')
            .ok_or_else(|| ParseError::new(trimmed.len(), "expected ']' in multi-value"))?;
        let values = if trimmed[start + 1..end].trim().is_empty() {
            Vec::new()
        } else {
            trimmed[start + 1..end]
                .split(',')
                .map(|value| Val::parse(ctx, value.trim()))
                .collect::<Result<Vec<_>, _>>()?
        };
        let space = Space::set(ctx, 0, values.len());
        if !R::matches(&space, SpaceTuple::Set) {
            return Err(ParseError::new(
                0,
                format!(
                    "multi-value result tuple does not match {:?}",
                    R::expectation()
                ),
            ));
        }
        Ok(Self {
            ctx: ctx.clone(),
            values: Rc::new(values),
            marker: PhantomData,
        })
    }
}

impl<R: TupleSpec> fmt::Display for MultiVal<R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "{{ [{}] }}",
            self.values
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

#[must_use]
pub struct MultiId<R: TupleSpec = Dyn> {
    ctx: Context,
    ids: Rc<Vec<Option<crate::Id>>>,
    marker: PhantomData<R>,
}

impl<R: TupleSpec> Clone for MultiId<R> {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx.clone(),
            ids: self.ids.clone(),
            marker: PhantomData,
        }
    }
}

impl<R: TupleSpec> MultiId<R> {
    pub fn new(ctx: &Context, ids: Vec<Option<crate::Id>>) -> Self {
        let space = Space::set(ctx, 0, ids.len());
        assert!(
            R::matches(&space, SpaceTuple::Set),
            "multi-id result tuple does not match {:?}",
            R::expectation()
        );
        for id in ids.iter().flatten() {
            ctx.assert_same(id.ctx());
        }
        Self {
            ctx: ctx.clone(),
            ids: Rc::new(ids),
            marker: PhantomData,
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn space(&self) -> Space {
        Space::set(&self.ctx, 0, self.ids.len())
    }

    pub fn set(mut self, position: usize, id: Option<crate::Id>) -> Self {
        if let Some(id) = &id {
            self.ctx.assert_same(id.ctx());
        }
        let ids = Rc::make_mut(&mut self.ids);
        assert!(position < ids.len(), "multi-id position out of bounds");
        ids[position] = id;
        self
    }

    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx.same(&other.ctx)
            && self.ids.len() == other.ids.len()
            && self
                .ids
                .iter()
                .zip(other.ids.iter())
                .all(|(left, right)| match (left, right) {
                    (Some(left), Some(right)) => left.name() == right.name(),
                    (None, None) => true,
                    _ => false,
                })
    }

    pub fn product<T: TupleSpec>(self, other: MultiId<T>) -> MultiId<crate::Pair<R, T>> {
        self.ctx.assert_same(&other.ctx);
        let mut ids = self.ids.iter().cloned().collect::<Vec<_>>();
        ids.extend(other.ids.iter().cloned());
        MultiId {
            ctx: self.ctx,
            ids: Rc::new(ids),
            marker: PhantomData,
        }
    }

    pub fn range_product<T: TupleSpec>(self, other: MultiId<T>) -> MultiId<crate::Pair<R, T>> {
        self.product(other)
    }

    pub fn flat_range_product<T: TupleSpec>(self, other: MultiId<T>) -> MultiId<Dyn> {
        self.product(other).erase()
    }

    pub fn len(&self) -> usize {
        self.ids.len()
    }

    pub fn at(&self, position: usize) -> Option<&crate::Id> {
        self.ids[position].as_ref()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Option<&crate::Id>> {
        self.ids.iter().map(Option::as_ref)
    }

    pub fn erase(self) -> MultiId<Dyn> {
        MultiId {
            ctx: self.ctx,
            ids: self.ids,
            marker: PhantomData,
        }
    }

    pub fn assume_role<T: 'static>(self) -> MultiId<crate::Role<T>> {
        MultiId {
            ctx: self.ctx,
            ids: self.ids,
            marker: PhantomData,
        }
    }

    pub fn widen_roles(self) -> MultiId<R::Weakened> {
        MultiId {
            ctx: self.ctx,
            ids: self.ids,
            marker: PhantomData,
        }
    }
}

impl<T: 'static> MultiId<crate::Role<T>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<MultiId<crate::Fixed<T, N>>, crate::TupleCheckError<Self>> {
        if self.ids.len() == N {
            Ok(MultiId {
                ctx: self.ctx,
                ids: self.ids,
                marker: PhantomData,
            })
        } else {
            Err(crate::TupleCheckError {
                actual_arity: self.ids.len(),
                value: self,
                expected: crate::TupleExpectation::FixedArity(N),
                actual_name: None,
            })
        }
    }
}

impl<R: TupleSpec> Parse for MultiId<R> {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let values = split_top_level_list(source)?;
        let ids: Vec<Option<crate::Id>> = values
            .into_iter()
            .map(|name| {
                let name = name.trim();
                if name.is_empty() || name == "null" {
                    None
                } else {
                    Some(crate::Id::new(ctx, name))
                }
            })
            .collect();
        let space = Space::set(ctx, 0, ids.len());
        if !R::matches(&space, SpaceTuple::Set) {
            return Err(ParseError::new(
                0,
                format!(
                    "multi-id result tuple does not match {:?}",
                    R::expectation()
                ),
            ));
        }
        Ok(Self::new(ctx, ids))
    }
}

impl<R: TupleSpec> fmt::Display for MultiId<R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "[{}]",
            self.ids
                .iter()
                .map(|id| id.as_ref().map_or("null", crate::Id::name))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

fn split_top_level_list(source: &str) -> Result<Vec<&str>, ParseError> {
    let source = source.trim();
    if !source.starts_with('[') || !source.ends_with(']') {
        return Err(ParseError::new(0, "expected a bracketed list"));
    }
    let contents = &source[1..source.len() - 1];
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut values = Vec::new();
    for (offset, character) in contents.char_indices() {
        match character {
            '[' | '{' | '(' => depth += 1,
            ']' | '}' | ')' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| ParseError::new(offset + 1, "unbalanced delimiter"))?;
            }
            ',' if depth == 0 => {
                values.push(contents[start..offset].trim());
                start = offset + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(ParseError::new(source.len(), "unbalanced delimiter"));
    }
    if !contents.trim().is_empty() {
        values.push(contents[start..].trim());
    }
    Ok(values)
}

fn reversed_domain(
    domain: &TupleShape,
) -> (
    TupleShape,
    BTreeMap<String, String>,
    BTreeMap<String, String>,
) {
    let TupleShape::Pair(left, right) = domain else {
        panic!("domain reversal requires a wrapped domain");
    };
    let left_arity = left.arity();
    let right_arity = right.arity();
    let input_replacements = (0..left_arity)
        .map(|index| (input_var(index), input_var(right_arity + index)))
        .chain((0..right_arity).map(|index| (input_var(left_arity + index), input_var(index))))
        .collect();
    let set_replacements = (0..left_arity)
        .map(|index| (set_var(index), set_var(right_arity + index)))
        .chain((0..right_arity).map(|index| (set_var(left_arity + index), set_var(index))))
        .collect();
    (
        TupleShape::pair((**right).clone(), (**left).clone()),
        input_replacements,
        set_replacements,
    )
}

fn matching_union_set<D: TupleSpec>(
    ctx: &Context,
    union: &crate::UnionSet<D>,
    tuple: &TupleShape,
) -> Option<Set<D>> {
    union
        .cores
        .iter()
        .filter(|core| &core.tuple == tuple)
        .cloned()
        .map(|core| Set::from_core(ctx.clone(), core))
        .reduce(Set::union)
}

fn integer_gcd(mut left: Integer, mut right: Integer) -> Integer {
    while right != 0 {
        let remainder = left % &right;
        left = right;
        right = remainder;
    }
    left.abs()
}

fn integral_rational_row(values: &[Rational], denominator_factor: &Integer) -> Vec<Integer> {
    let mut denominator = Integer::from(1);
    for value in values {
        let divisor = value.denom().clone();
        let gcd = integer_gcd(denominator.clone(), divisor.clone());
        denominator = (denominator / gcd) * divisor;
    }
    let mut row = Vec::with_capacity(1 + values.len());
    row.push(Integer::from(denominator_factor * &denominator));
    row.extend(values.iter().map(|value| {
        let scale = denominator.clone() / value.denom();
        Integer::from(value.numer() * scale)
    }));
    row
}

fn affine_graph_part(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    range: &TupleShape,
    part: &BasicMapData,
) -> Option<(SetCore, Vec<NativeAff>)> {
    let mut part = part.clone();
    part.detect_equalities();
    part.order_divisions();
    if !part.divisions_known() {
        return None;
    }
    let base = params.len() + domain.arity();
    let outputs = range.arity();
    let divisions = part.division_count();
    let columns = 1 + base + outputs + divisions;
    let mut rows = (0..part.equalities().rows())
        .map(|row| {
            part.equalities()
                .row(row)
                .iter()
                .cloned()
                .map(Rational::from)
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    if rows.iter().any(|row| row.len() != columns) {
        return None;
    }

    let mut next_pivot = 0;
    let mut pivots = vec![None; outputs];
    for output in 0..outputs {
        let column = 1 + base + output;
        let pivot = (next_pivot..rows.len()).find(|&row| rows[row][column] != 0)?;
        rows.swap(next_pivot, pivot);
        let divisor = rows[next_pivot][column].clone();
        for value in &mut rows[next_pivot] {
            *value /= divisor.clone();
        }
        let pivot_row = rows[next_pivot].clone();
        for row in 0..rows.len() {
            if row == next_pivot || rows[row][column] == 0 {
                continue;
            }
            let factor = rows[row][column].clone();
            for (value, pivot_value) in rows[row].iter_mut().zip(&pivot_row) {
                *value -= factor.clone() * pivot_value;
            }
        }
        pivots[output] = Some(next_pivot);
        next_pivot += 1;
    }

    let solutions = pivots
        .into_iter()
        .map(|pivot| {
            let row = &rows[pivot?];
            if (0..outputs).any(|output| {
                let coefficient = &row[1 + base + output];
                coefficient != &0 && coefficient != &1
            }) {
                return None;
            }
            let mut values = Vec::with_capacity(1 + base + divisions);
            values.push(-row[0].clone());
            values.extend(row[1..1 + base].iter().cloned().map(Neg::neg));
            values.extend(row[1 + base + outputs..].iter().cloned().map(Neg::neg));
            Some(values)
        })
        .collect::<Option<Vec<_>>>()?;

    let mut division_rows = Vec::with_capacity(divisions);
    for division in 0..divisions {
        let source = part.divisions().row(division);
        if source[0] <= 0 {
            return None;
        }
        let mut values = Vec::with_capacity(1 + base + divisions);
        values.push(Rational::from(source[1].clone()));
        values.extend(source[2..2 + base].iter().cloned().map(Rational::from));
        values.extend(
            source[2 + base + outputs..]
                .iter()
                .cloned()
                .map(Rational::from),
        );
        for output in 0..outputs {
            let coefficient = source[2 + base + output].clone();
            if coefficient == 0 {
                continue;
            }
            for (value, replacement) in values.iter_mut().zip(&solutions[output]) {
                *value += Rational::from(coefficient.clone()) * replacement;
            }
        }
        if values[1 + base + division..]
            .iter()
            .any(|value| value != &0)
        {
            return None;
        }
        division_rows.push(integral_rational_row(&values, &source[0]));
    }

    let space = crate::relation::set_space(ctx, params, domain);
    let local_space = LocalSpace::from_divs(
        space.clone(),
        if division_rows.is_empty() {
            IntMatrix::zero(0, 2 + space.total_dim())
        } else {
            IntMatrix::from_rows(division_rows)
        },
    );
    let expressions = solutions
        .iter()
        .map(|solution| NativeAff {
            local_space: local_space.clone(),
            coefficients: integral_rational_row(solution, &Integer::from(1)),
        })
        .collect::<Vec<_>>();
    let relation = RelationData::from_basic(part).domain().reset_space(space);
    Some((
        SetCore {
            params: params.to_vec(),
            tuple: domain.clone(),
            relation,
        },
        expressions,
    ))
}

pub(crate) fn compile_set_core(
    ctx: &Context,
    params: &[String],
    tuple: &TupleShape,
    condition: &ParsedFormula,
) -> Result<SetCore, ParseError> {
    let space = crate::relation::set_space(ctx, params, tuple);
    let names = params
        .iter()
        .cloned()
        .chain((0..tuple.arity()).map(set_var))
        .collect::<Vec<_>>();
    let relation = RelationData::compile_parsed(
        space,
        &names,
        &input_formula_to_set(condition, tuple.arity()),
    )
    .ok_or_else(|| ParseError::new(0, "set is outside Presburger arithmetic"))?;
    Ok(SetCore {
        params: params.to_vec(),
        tuple: tuple.clone(),
        relation,
    })
}

fn bind_affine_piece(ctx: &Context, piece: PwAffPiece, id: &Id) -> Set<Dyn> {
    let old_params = piece.domain.params;
    let tuple = piece.domain.tuple;
    let mut params = old_params.clone();
    if !params.iter().any(|name| name == id.name()) {
        params.push(id.name().to_owned());
    }
    let space = crate::relation::set_space(ctx, &params, &tuple);
    let relation = piece
        .domain
        .relation
        .align_parameters(&old_params, &params, space.clone());
    let expression = align_native_aff(ctx, piece.expression, &old_params, &tuple, &params);
    let parameter = native_aff_variable(
        LocalSpace::new(space),
        AffCoeffDim::Param,
        params
            .iter()
            .position(|name| name == id.name())
            .expect("bound identifier was not inserted"),
    );
    let equality =
        native_aff_comparison(ctx, &params, &tuple, parameter, expression, CompareOp::Eq);
    Set::<Dyn>::from_core(
        ctx.clone(),
        SetCore {
            params,
            tuple,
            relation: relation.intersect(equality),
        },
    )
}

fn pullback_set_core<T: TupleSpec, D: TupleSpec>(
    core: &SetCore,
    pullback: &MultiAff<T, D>,
) -> SetCore {
    assert!(
        core.tuple == pullback.range,
        "pullback range does not match set domain"
    );
    let ctx = core.relation.space().ctx().clone();
    pullback
        .clone()
        .as_map()
        .intersect_range(Set::<D>::from_core(ctx, core.clone()))
        .domain()
        .core
        .as_ref()
        .clone()
}

fn multi_aff_piece<D: TupleSpec, R: TupleSpec>(
    ctx: &Context,
    params: &[String],
    piece: ParsedPiece,
) -> Result<(Set<D>, MultiAff<D, R>), ParseError> {
    let range = piece
        .range
        .as_ref()
        .ok_or_else(|| ParseError::new(0, "expected a multi-affine result tuple"))?;
    let domain_shape = shape_from_parsed(&piece.domain);
    let range_shape = shape_from_parsed(range);
    check_map_specs::<D, R>(ctx, params, &domain_shape, &range_shape)?;
    let replacements = affine_bindings(params, &piece.domain);
    let mut condition = piece.condition.rename(&replacements);
    for (index, element) in flatten_elements(&piece.domain).iter().enumerate() {
        let expression = element.expression.rename(&replacements);
        if expression != ParsedExpr::Wildcard {
            condition = condition.and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(input_var(index)),
                expression,
            ));
        }
    }
    let expressions = flatten_elements(range)
        .into_iter()
        .map(|element| {
            let expression = element.expression.rename(&replacements);
            compile_aff_expression(ctx, params, &domain_shape, &expression)
        })
        .collect::<Result<Vec<_>, ParseError>>()?;
    let set = Set::from_core(
        ctx.clone(),
        compile_set_core(ctx, params, &domain_shape, &condition)?,
    );
    let multi = MultiAff {
        ctx: ctx.clone(),
        params: params.to_vec(),
        domain: domain_shape,
        range: range_shape,
        expressions: Rc::new(expressions),
        marker: PhantomData,
    };
    Ok((set, multi))
}

fn format_multi_piece<D: TupleSpec, R: TupleSpec>(
    domain_set: &Set<D>,
    multi: &MultiAff<D, R>,
) -> String {
    let mut domain_offset = 0;
    let domain = multi.domain.format("i", &mut domain_offset);
    let mut range_offset = 0;
    let mut range = multi.range.format("o", &mut range_offset);
    for index in (0..multi.expressions.len()).rev() {
        range = range.replace(
            &format!("o{index}"),
            &format!(
                "o{index} = {}",
                display_aff_expression(&multi.expressions[index], multi.domain.arity())
            ),
        );
    }
    let names = domain_set
        .core
        .params
        .iter()
        .cloned()
        .chain((0..domain_set.core.tuple.arity()).map(|index| format!("i{index}")))
        .collect::<Vec<_>>();
    let condition = domain_set.core.relation.format_condition(&names);
    if condition == "true" {
        format!("{domain} -> {range}")
    } else {
        format!("{domain} -> {range} : {condition}")
    }
}

pub(crate) fn canonicalize_aff_piece(
    params: &[String],
    piece: ParsedPiece,
) -> Result<(TupleShape, ParsedExpr, ParsedFormula), ParseError> {
    let range = piece
        .range
        .as_ref()
        .ok_or_else(|| ParseError::new(0, "expected an affine result tuple"))?;
    let range_elements = flatten_elements(range);
    if range_elements.len() != 1 {
        return Err(ParseError::new(0, "expected one affine result expression"));
    }
    let domain = shape_from_parsed(&piece.domain);
    let replacements = affine_bindings(params, &piece.domain);
    let mut condition = piece.condition.rename(&replacements);
    for (index, element) in flatten_elements(&piece.domain).iter().enumerate() {
        let expression = element.expression.rename(&replacements);
        if expression != ParsedExpr::Wildcard {
            condition = condition.and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(input_var(index)),
                expression,
            ));
        }
    }
    let expression = range_elements[0].expression.rename(&replacements);
    let allowed = params
        .iter()
        .cloned()
        .chain((0..domain.arity()).map(input_var))
        .collect::<BTreeSet<_>>();
    let mut unknown = expression.variables_for_validation();
    unknown.extend(condition.variables());
    unknown.retain(|name| !allowed.contains(name));
    if !unknown.is_empty() {
        return Err(ParseError::new(
            0,
            format!(
                "unbound identifiers: {}",
                unknown.into_iter().collect::<Vec<_>>().join(", ")
            ),
        ));
    }
    let domain_variables = (0..domain.arity())
        .map(|position| (input_var(position), ParsedExpr::var(set_var(position))))
        .collect::<BTreeMap<_, _>>();
    Ok((
        domain,
        expression,
        condition.substitute(&domain_variables).simplify(),
    ))
}

fn affine_bindings(
    params: &[String],
    domain: &crate::formula::ParsedTuple,
) -> BTreeMap<String, String> {
    let mut replacements = params
        .iter()
        .map(|name| (name.clone(), name.clone()))
        .collect::<BTreeMap<_, _>>();
    for (index, element) in flatten_elements(domain).iter().enumerate() {
        if let Some(binding) = &element.binding {
            replacements.insert(binding.clone(), input_var(index));
        }
    }
    replacements
}

fn domain_from_space(space: &Space) -> (Vec<String>, TupleShape) {
    let params = (0..space.dim(SpaceDim::Param))
        .map(|index| {
            space
                .dim_name(SpaceDim::Param, index)
                .map(ToOwned::to_owned)
                .unwrap_or_else(|| format!("p{index}"))
        })
        .collect();
    let (tuple, dim) = if space.is_set() {
        (SpaceTuple::Set, SpaceDim::Set)
    } else {
        (SpaceTuple::In, SpaceDim::In)
    };
    let domain = TupleShape::Flat {
        name: space.tuple_name(tuple).map(ToOwned::to_owned),
        arity: space.dim(dim),
    };
    (params, domain)
}

pub(crate) fn input_formula_to_set(formula: &ParsedFormula, arity: usize) -> ParsedFormula {
    let replacements = (0..arity)
        .map(|index| (input_var(index), ParsedExpr::var(set_var(index))))
        .collect();
    formula.substitute(&replacements)
}

fn aff_point_values<D: TupleSpec>(
    point: &crate::Point<D>,
    params: &[String],
) -> BTreeMap<String, Rational> {
    params
        .iter()
        .cloned()
        .zip(point.parameters().map(val_as_rational))
        .chain(
            point
                .coordinates()
                .enumerate()
                .map(|(index, value)| (input_var(index), val_as_rational(value))),
        )
        .collect()
}

fn val_as_rational(value: &Val) -> Rational {
    let (numerator, denominator) = value
        .as_fraction()
        .expect("affine evaluation requires finite point coordinates");
    Rational::from((numerator, denominator))
}

fn point_in_aff_domain<D: TupleSpec>(point: &crate::Point<D>, set: &Set<D>) -> bool {
    let values = point
        .parameters()
        .chain(point.coordinates())
        .map(|value| {
            value
                .as_integer()
                .expect("set membership requires integer point coordinates")
        })
        .collect::<Vec<_>>();
    set.core.relation.contains_visible(&values)
}

fn format_aff_core(core: &AffCore) -> String {
    let mut offset = 0;
    let domain = core.domain.format("i", &mut offset);
    let expression = display_aff_expression(&core.expression, core.domain.arity());
    if core.params.is_empty() {
        format!("{{ {domain} -> [{expression}] }}")
    } else {
        format!(
            "[{}] -> {{ {domain} -> [{expression}] }}",
            core.params.join(", ")
        )
    }
}

fn format_pw_aff_piece(piece: &PwAffPiece) -> String {
    let mut offset = 0;
    let domain = piece.domain.tuple.format("i", &mut offset);
    let expression = display_aff_expression(&piece.expression, piece.domain.tuple.arity());
    let names = piece
        .domain
        .params
        .iter()
        .cloned()
        .chain((0..piece.domain.tuple.arity()).map(|index| format!("i{index}")))
        .collect::<Vec<_>>();
    let condition = piece.domain.relation.format_condition(&names);
    if condition == "true" {
        format!("{domain} -> [{expression}]")
    } else {
        format!("{domain} -> [{expression}] : {condition}")
    }
}

fn display_aff_expression(expression: &NativeAff, arity: usize) -> String {
    fn linear_expression(
        constant: &Integer,
        coefficients: &[Integer],
        variables: &[ParsedExpr],
    ) -> ParsedExpr {
        coefficients.iter().zip(variables).fold(
            ParsedExpr::Const(constant.clone()),
            |result, (coefficient, variable)| {
                if coefficient == &0 {
                    result
                } else {
                    ParsedExpr::Add(
                        Box::new(result),
                        Box::new(ParsedExpr::Mul(
                            Box::new(ParsedExpr::Const(coefficient.clone())),
                            Box::new(variable.clone()),
                        )),
                    )
                    .simplify()
                }
            },
        )
    }

    if expression.is_nan() {
        return ParsedExpr::NaN.to_string();
    }
    let space = expression.local_space.space();
    let mut variables = (0..space.dim(SpaceDim::Param))
        .map(|position| {
            ParsedExpr::var(
                space
                    .dim_name(SpaceDim::Param, position)
                    .map(ToOwned::to_owned)
                    .unwrap_or_else(|| format!("p{position}")),
            )
        })
        .chain((0..arity).map(|position| ParsedExpr::var(input_var(position))))
        .collect::<Vec<_>>();
    for division in 0..expression.local_space.n_div() {
        let row = expression.local_space.div_row(division);
        if row[0] == 0 {
            return ParsedExpr::NaN.to_string();
        }
        let numerator = linear_expression(&row[1], &row[2..], &variables);
        variables.push(
            ParsedExpr::FloorDiv(
                Box::new(numerator),
                Box::new(ParsedExpr::Const(row[0].clone())),
            )
            .simplify(),
        );
    }
    let numerator = linear_expression(
        &expression.coefficients[1],
        &expression.coefficients[2..],
        &variables,
    );
    let result = if expression.coefficients[0] == 1 {
        numerator
    } else {
        ParsedExpr::ExactDiv(
            Box::new(numerator),
            Box::new(ParsedExpr::Const(expression.coefficients[0].clone())),
        )
        .simplify()
    };
    let replacements = (0..arity)
        .map(|index| (input_var(index), ParsedExpr::var(format!("i{index}"))))
        .collect();
    result.substitute(&replacements).to_string()
}

trait ExprValidation {
    fn variables_for_validation(&self) -> BTreeSet<String>;
}

impl ExprValidation for ParsedExpr {
    fn variables_for_validation(&self) -> BTreeSet<String> {
        let mut variables = BTreeSet::new();
        self.variables(&mut variables);
        variables
    }
}
