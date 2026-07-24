use crate::basic_map::BasicMapData;
use crate::formula::ParsedExpr;
use crate::int::IntMatrix;
use crate::native_relation::RelationData;
use crate::{Context, Space, SpaceDim};
use rug::Integer;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

/// A native Presburger scan domain.  `names` follows the visible coefficient
/// order: parameters first, then set dimensions.  Mathematical operations stay
/// on `RelationData`; `ParsedExpr` is used only for already-derived code syntax.
#[derive(Clone, Debug)]
pub(crate) struct ScanDomain {
    relation: RelationData,
    names: Vec<String>,
    parameter_count: usize,
}

impl PartialEq for ScanDomain {
    fn eq(&self, other: &Self) -> bool {
        self.parameter_count == other.parameter_count
            && self.names == other.names
            && self.relation.is_equal(&other.relation)
    }
}

impl Eq for ScanDomain {}

impl ScanDomain {
    pub(crate) fn new(relation: RelationData, names: Vec<String>, parameter_count: usize) -> Self {
        assert!(relation.space().is_set(), "scan domains require set spaces");
        assert_eq!(relation.space().dim(SpaceDim::Param), parameter_count);
        assert_eq!(relation.space().total_dim(), names.len());
        Self {
            relation: relation.compute_divisions(),
            names,
            parameter_count,
        }
    }

    pub(crate) fn universe(ctx: &Context, names: Vec<String>, parameter_count: usize) -> Self {
        let relation = RelationData::universe(Space::set(
            ctx,
            parameter_count,
            names.len() - parameter_count,
        ));
        Self::new(relation, names, parameter_count)
    }

    pub(crate) fn relation(&self) -> &RelationData {
        &self.relation
    }

    pub(crate) fn names(&self) -> &[String] {
        &self.names
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.relation.is_empty()
    }

    pub(crate) fn is_universe(&self) -> bool {
        self.relation.is_plain_universe()
    }

    fn has_unknown_divisions(&self) -> bool {
        self.relation
            .parts()
            .iter()
            .any(|part| !part.divisions_known())
    }

    fn universe_like(&self) -> Self {
        Self::new(
            RelationData::universe(self.relation.space().clone()),
            self.names.clone(),
            self.parameter_count,
        )
    }

    pub(crate) fn equivalent(&self, other: &Self) -> bool {
        let target = merged_names(&self.names, &other.names, self.parameter_count);
        let left = self.aligned_to(&target);
        let right = other.aligned_to(&target);
        left.relation.is_equal(&right.relation)
    }

    pub(crate) fn branches(&self) -> Vec<Self> {
        self.relation
            .parts()
            .iter()
            .cloned()
            .map(|part| {
                Self::new(
                    RelationData::from_basic(part),
                    self.names.clone(),
                    self.parameter_count,
                )
            })
            .collect()
    }

    pub(crate) fn intersect(&self, other: &Self) -> Self {
        self.assert_compatible(other);
        let target = merged_names(&self.names, &other.names, self.parameter_count);
        let left = self.aligned_to(&target);
        let right = other.aligned_to(&target);
        Self::new(
            left.relation.intersect(right.relation),
            target,
            self.parameter_count,
        )
    }

    pub(crate) fn subtract(&self, other: &Self) -> Self {
        self.assert_compatible(other);
        let target = merged_names(&self.names, &other.names, self.parameter_count);
        let left = self.aligned_to(&target);
        let right = other.aligned_to(&target);
        Self::new(
            left.relation.subtract(right.relation),
            target,
            self.parameter_count,
        )
    }

    pub(crate) fn union(&self, other: &Self) -> Self {
        self.assert_compatible(other);
        let target = merged_names(&self.names, &other.names, self.parameter_count);
        let left = self.aligned_to(&target);
        let right = other.aligned_to(&target);
        Self::new(
            left.relation.union(right.relation),
            target,
            self.parameter_count,
        )
    }

    fn constant_lower_key(&self) -> Option<Vec<Integer>> {
        self.names[self.parameter_count..]
            .iter()
            .map(|name| match self.bounds(name)?.lower {
                ParsedExpr::Const(value) => Some(value),
                _ => None,
            })
            .collect()
    }
    pub(crate) fn gist(&self, context: &Self) -> Self {
        self.assert_compatible(context);
        let context = context.aligned_to(&self.names);
        Self::new(
            self.relation.clone().gist(&context.relation),
            self.names.clone(),
            self.parameter_count,
        )
    }

    pub(crate) fn project_names(&self, projected: &[String]) -> Self {
        let projected = projected.iter().collect::<BTreeSet<_>>();
        let mut result = self.clone();
        for position in (self.parameter_count..result.names.len()).rev() {
            if projected.contains(&result.names[position]) {
                result.relation =
                    result
                        .relation
                        .project_out(SpaceDim::Set, position - self.parameter_count, 1);
                result.names.remove(position);
            }
        }
        result
    }

    pub(crate) fn fix_and_project(&self, name: &str, value: &ParsedExpr) -> Option<Self> {
        let position = self.names.iter().position(|candidate| candidate == name)?;
        if position < self.parameter_count {
            return None;
        }
        let coefficients = affine_coefficients(value, &self.names)?;
        let mut equality = coefficients
            .into_iter()
            .map(|value| -value)
            .collect::<Vec<_>>();
        equality[1 + position] += 1;
        let relation = self.relation.clone().add_equality(equality).project_out(
            SpaceDim::Set,
            position - self.parameter_count,
            1,
        );
        let mut names = self.names.clone();
        names.remove(position);
        Some(Self::new(relation, names, self.parameter_count))
    }

    fn aligned_to(&self, target: &[String]) -> Self {
        assert_eq!(
            &target[..self.parameter_count],
            &self.names[..self.parameter_count]
        );
        let mut result = self.clone();

        for position in (self.parameter_count..result.names.len()).rev() {
            if !target[self.parameter_count..].contains(&result.names[position]) {
                result.relation =
                    result
                        .relation
                        .project_out(SpaceDim::Set, position - self.parameter_count, 1);
                result.names.remove(position);
            }
        }
        for target_position in self.parameter_count..target.len() {
            if result.names.get(target_position) == Some(&target[target_position]) {
                continue;
            }
            let current = result.names[target_position..]
                .iter()
                .position(|name| name == &target[target_position])
                .map(|offset| target_position + offset);
            if let Some(current) = current {
                let mut visible_map = (0..result.names.len()).collect::<Vec<_>>();
                for source in self.parameter_count..result.names.len() {
                    visible_map[source] = target
                        .iter()
                        .position(|name| name == &result.names[source])
                        .expect("target dropped a retained scan dimension");
                }
                let space = result.relation.space().clone();
                result.relation = result.relation.remap_visible(space, &visible_map);
                let name = result.names.remove(current);
                result.names.insert(target_position, name);
            } else {
                result.relation = result.relation.insert_dims(
                    SpaceDim::Set,
                    target_position - self.parameter_count,
                    1,
                );
                result
                    .names
                    .insert(target_position, target[target_position].clone());
            }
        }
        debug_assert_eq!(result.names, target);
        result
    }

    fn bounds(&self, name: &str) -> Option<NativeBounds> {
        let position = self.names.iter().position(|candidate| candidate == name)?;
        let part = self.relation.parts().iter().exactly_one()?;
        let direct = local_expressions(part, &self.names).and_then(|locals| {
            let mut variables = self
                .names
                .iter()
                .cloned()
                .map(ParsedExpr::Var)
                .collect::<Vec<_>>();
            variables.extend(locals);
            extract_part_bounds(part, position, &variables, true)
        });
        let (lower, upper) = direct.or_else(|| {
            let hull = part.rational_visible_hull();
            let variables = self
                .names
                .iter()
                .cloned()
                .map(ParsedExpr::Var)
                .collect::<Vec<_>>();
            extract_part_bounds(&hull, position, &variables, false)
        })?;
        if lower.contains_variable(name) || upper.contains_variable(name) {
            return None;
        }
        let (residue, stride) = if lower == upper {
            (lower.clone(), Integer::from(1))
        } else {
            lattice_stride(part, position, &self.names)?
        };
        let lower = residue_start(lower, &stride, residue);
        let guard = self.project_names(&[name.to_owned()]);
        Some(NativeBounds {
            lower,
            upper,
            stride,
            guard,
        })
    }

    fn constrain_between(
        &self,
        name: &str,
        lower: &ParsedExpr,
        upper: &ParsedExpr,
    ) -> Option<Self> {
        let position = self.names.iter().position(|candidate| candidate == name)?;
        let mut lower_row = affine_coefficients(lower, &self.names)?;
        for coefficient in &mut lower_row {
            *coefficient = -coefficient.clone();
        }
        lower_row[1 + position] += 1;

        let mut upper_row = affine_coefficients(upper, &self.names)?;
        upper_row[1 + position] -= 1;
        Some(Self::new(
            self.relation
                .clone()
                .add_inequality(lower_row)
                .add_inequality(upper_row),
            self.names.clone(),
            self.parameter_count,
        ))
    }

    fn assert_compatible(&self, other: &Self) {
        assert_eq!(self.parameter_count, other.parameter_count);
        assert_eq!(
            &self.names[..self.parameter_count],
            &other.names[..other.parameter_count]
        );
        self.relation
            .space()
            .ctx()
            .assert_same(other.relation.space().ctx());
    }
}

impl fmt::Display for ScanDomain {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.relation.format_condition(&self.names))
    }
}

trait ExactlyOne<T> {
    fn exactly_one(self) -> Option<T>;
}

impl<I: Iterator> ExactlyOne<I::Item> for I {
    fn exactly_one(mut self) -> Option<I::Item> {
        let value = self.next()?;
        self.next().is_none().then_some(value)
    }
}

fn merged_names(left: &[String], right: &[String], parameter_count: usize) -> Vec<String> {
    assert_eq!(&left[..parameter_count], &right[..parameter_count]);
    let mut result = left.to_vec();
    for name in &right[parameter_count..] {
        if !result[parameter_count..].contains(name) {
            result.push(name.clone());
        }
    }

    result
}
fn lattice_stride(
    part: &BasicMapData,
    position: usize,
    names: &[String],
) -> Option<(ParsedExpr, Integer)> {
    let variables = part.total_dimension();
    let mut rows = (0..part.equality_count())
        .map(|row| part.equalities().row(row)[1..].to_vec())
        .collect::<Vec<_>>();
    for fixed in 0..position {
        let mut row = vec![Integer::from(0); variables];
        row[fixed] = Integer::from(1);
        rows.push(row);
    }
    let equalities = if rows.is_empty() {
        IntMatrix::zero(0, variables)
    } else {
        IntMatrix::from_rows(rows)
    };
    let kernel = equalities.right_kernel();
    let mut stride = Integer::from(0);
    for value in kernel.row(position) {
        stride.gcd_mut(&value.clone().abs());
    }
    if stride <= 1 {
        return Some((ParsedExpr::integer(0), Integer::from(1)));
    }

    let visible = part.space().total_dim();
    for row_index in 0..part.equality_count() {
        let row = part.equalities().row(row_index);
        let coefficient = row[1 + position].clone();
        if coefficient == 0 {
            continue;
        }
        let mut modulus = Integer::from(0);
        for local in &row[1 + visible..] {
            modulus.gcd_mut(&local.clone().abs());
        }
        if modulus != stride {
            continue;
        }
        let inverse = modular_inverse(&coefficient, &stride)?;
        let mut visible_row = row[..1 + visible].to_vec();
        visible_row[1 + position] = Integer::from(0);
        let rest = affine_expression(
            &visible_row,
            &names
                .iter()
                .cloned()
                .map(ParsedExpr::Var)
                .collect::<Vec<_>>(),
        )?;
        return Some((scale_expr(-inverse, rest), stride));
    }
    None
}

fn modular_inverse(value: &Integer, modulus: &Integer) -> Option<Integer> {
    let mut old_t = Integer::from(0);
    let mut t = Integer::from(1);
    let mut old_r = modulus.clone();
    let mut r = value.clone() % modulus;
    if r < 0 {
        r += modulus;
    }
    while r != 0 {
        let quotient = old_r.clone() / &r;
        let next_r = old_r - &quotient * &r;
        old_r = r;
        r = next_r;
        let next_t = old_t - quotient * &t;
        old_t = t;
        t = next_t;
    }
    if old_r != 1 {
        return None;
    }
    old_t %= modulus;
    if old_t < 0 {
        old_t += modulus;
    }
    Some(old_t)
}

fn affine_coefficients(expression: &ParsedExpr, names: &[String]) -> Option<Vec<Integer>> {
    let mut rest = expression.clone();
    let mut coefficients = vec![Integer::from(0); 1 + names.len()];
    for (position, name) in names.iter().enumerate() {
        let (coefficient, remainder) = rest.linear_split(name)?;
        coefficients[1 + position] = coefficient;
        rest = remainder;
    }
    let ParsedExpr::Const(constant) = rest.simplify() else {
        return None;
    };
    coefficients[0] = constant;
    Some(coefficients)
}

pub(crate) fn local_expressions(part: &BasicMapData, names: &[String]) -> Option<Vec<ParsedExpr>> {
    let mut variables = names
        .iter()
        .cloned()
        .map(ParsedExpr::Var)
        .collect::<Vec<_>>();
    let mut locals = Vec::with_capacity(part.division_count());
    for division in 0..part.division_count() {
        let row = part.divisions().row(division);
        if row[0] <= 0 {
            return None;
        }
        let numerator = affine_expression(&row[1..2 + names.len() + division], &variables)?;
        let expression = ParsedExpr::FloorDiv(
            Box::new(numerator),
            Box::new(ParsedExpr::Const(row[0].clone())),
        )
        .simplify();
        variables.push(expression.clone());
        locals.push(expression);
    }
    Some(locals)
}

pub(crate) fn affine_expression(row: &[Integer], variables: &[ParsedExpr]) -> Option<ParsedExpr> {
    if row.len() != 1 + variables.len() {
        return None;
    }
    let mut expression = ParsedExpr::Const(row[0].clone());
    for (coefficient, variable) in row[1..].iter().zip(variables) {
        if coefficient == &0 {
            continue;
        }
        expression = ParsedExpr::Add(
            Box::new(expression),
            Box::new(scale_expr(coefficient.clone(), variable.clone())),
        )
        .simplify();
    }
    Some(expression)
}

fn extract_part_bounds(
    part: &BasicMapData,
    position: usize,
    variables: &[ParsedExpr],
    include_division_constraints: bool,
) -> Option<(ParsedExpr, ParsedExpr)> {
    let mut lower = Vec::new();
    let mut upper = Vec::new();
    for equality in 0..part.equality_count() {
        collect_row_bound(
            part.equalities().row(equality),
            position,
            variables,
            true,
            &mut lower,
            &mut upper,
        )?;
    }
    for inequality in 0..part.inequality_count() {
        collect_row_bound(
            part.inequalities().row(inequality),
            position,
            variables,
            false,
            &mut lower,
            &mut upper,
        )?;
    }
    if include_division_constraints {
        for inequality in part.known_division_inequalities() {
            collect_row_bound(
                &inequality,
                position,
                variables,
                false,
                &mut lower,
                &mut upper,
            )?;
        }
    }
    Some((combine_bounds(lower, false)?, combine_bounds(upper, true)?))
}

fn collect_row_bound(
    row: &[Integer],
    position: usize,
    variables: &[ParsedExpr],
    equality: bool,
    lower: &mut Vec<ParsedExpr>,
    upper: &mut Vec<ParsedExpr>,
) -> Option<()> {
    let coefficient = row.get(1 + position)?.clone();
    if coefficient == 0 {
        return Some(());
    }
    let mut rest = row.to_vec();
    rest[1 + position] = Integer::from(0);
    let rest = affine_expression(&rest, variables)?;
    let value = if coefficient == 1 {
        ParsedExpr::Neg(Box::new(rest)).simplify()
    } else if coefficient == -1 {
        rest
    } else if equality {
        ParsedExpr::ExactDiv(
            Box::new(ParsedExpr::Neg(Box::new(rest)).simplify()),
            Box::new(ParsedExpr::Const(coefficient.clone())),
        )
        .simplify()
    } else if coefficient > 0 {
        ParsedExpr::Neg(Box::new(
            ParsedExpr::FloorDiv(
                Box::new(rest),
                Box::new(ParsedExpr::Const(coefficient.clone())),
            )
            .simplify(),
        ))
        .simplify()
    } else {
        ParsedExpr::FloorDiv(
            Box::new(rest),
            Box::new(ParsedExpr::Const(-coefficient.clone())),
        )
        .simplify()
    };
    if let ParsedExpr::Var(name) = &variables[position]
        && value.contains_variable(name)
    {
        return Some(());
    }
    if equality {
        lower.push(value.clone());
        upper.push(value);
    } else if coefficient > 0 {
        lower.push(value);
    } else {
        upper.push(value);
    }
    Some(())
}

fn combine_bounds(values: Vec<ParsedExpr>, upper: bool) -> Option<ParsedExpr> {
    let mut unique = Vec::with_capacity(values.len());
    for value in values {
        if !unique.contains(&value) {
            unique.push(value);
        }
    }
    match unique.len() {
        0 => None,
        1 => unique.pop(),
        _ if upper => Some(ParsedExpr::Min(unique).simplify()),
        _ => Some(ParsedExpr::Max(unique).simplify()),
    }
}

fn scale_expr(coefficient: Integer, expression: ParsedExpr) -> ParsedExpr {
    if coefficient == 0 {
        ParsedExpr::integer(0)
    } else if coefficient == 1 {
        expression
    } else if coefficient == -1 {
        ParsedExpr::Neg(Box::new(expression)).simplify()
    } else {
        ParsedExpr::Mul(
            Box::new(ParsedExpr::Const(coefficient)),
            Box::new(expression),
        )
        .simplify()
    }
}

fn residue_start(lower: ParsedExpr, stride: &Integer, residue: ParsedExpr) -> ParsedExpr {
    if stride <= &1 {
        return lower;
    }
    let adjustment = if let ParsedExpr::Const(value) = &lower {
        let mut adjustment = -value.clone();
        adjustment %= stride;
        if adjustment < 0 {
            adjustment += stride;
        }
        if adjustment == 0 {
            residue
        } else {
            ParsedExpr::Add(Box::new(residue), Box::new(ParsedExpr::Const(adjustment))).simplify()
        }
    } else {
        ParsedExpr::Sub(Box::new(residue), Box::new(lower.clone())).simplify()
    };
    ParsedExpr::Add(
        Box::new(lower),
        Box::new(ParsedExpr::Mod(
            Box::new(adjustment),
            Box::new(ParsedExpr::Const(stride.clone())),
        )),
    )
    .simplify()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ScanCall {
    pub(crate) statement: String,
    pub(crate) order: usize,
    pub(crate) arguments: Vec<ParsedExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ScanStatement {
    pub(crate) domain: ScanDomain,
    pub(crate) call: ScanCall,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScanPlan {
    Empty,
    Block(Vec<ScanPlan>),
    Loop(ScanLoop),
    Guard(ScanGuard),
    Call(ScanCall),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ScanLoop {
    pub(crate) iterator: String,
    pub(crate) lower: ParsedExpr,
    pub(crate) upper: ParsedExpr,
    pub(crate) stride: Integer,
    pub(crate) body: Box<ScanPlan>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ScanGuard {
    pub(crate) condition: ScanDomain,
    pub(crate) body: Box<ScanPlan>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ScanError {
    NonAffine {
        iterator: String,
        domain: ScanDomain,
    },
    Unbounded {
        iterator: String,
        domain: ScanDomain,
    },
}

impl fmt::Display for ScanError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ScanError::NonAffine { iterator, domain } => write!(
                formatter,
                "cannot derive an exact affine scan for iterator {iterator} in {domain}"
            ),
            ScanError::Unbounded { iterator, domain } => write!(
                formatter,
                "iterator {iterator} is not bounded on both sides in {domain}"
            ),
        }
    }
}

impl Error for ScanError {}

#[derive(Clone)]
struct WorkItem {
    domain: ScanDomain,
    call: ScanCall,
    serial: usize,
    needs_guard: bool,
}

#[derive(Clone)]
struct LoopKey {
    guard: ScanDomain,
    lower: ParsedExpr,
    upper: ParsedExpr,
    stride: Integer,
    fixed: bool,
}

struct LoopGroup {
    key: LoopKey,
    items: Vec<WorkItem>,
}

struct NativeBounds {
    lower: ParsedExpr,
    upper: ParsedExpr,
    stride: Integer,
    guard: ScanDomain,
}

/// Construct an exact recursive scan over native integer relations.
///
/// Projection, feasibility, gist, and stride discovery are all performed by
/// `RelationData`.  Failure to derive symbolic affine bounds is reported; no
/// finite enumeration or widened rectangular fallback is used.
pub(crate) fn plan_scan(
    iterators: &[String],
    statements: Vec<ScanStatement>,
    context: ScanDomain,
) -> Result<ScanPlan, ScanError> {
    if context.is_empty() {
        return Ok(ScanPlan::Empty);
    }
    let mut items = Vec::new();
    let mut serial = 0;
    for statement in statements {
        for branch in context.intersect(&statement.domain).branches() {
            if branch.is_empty() {
                continue;
            }
            items.push(WorkItem {
                domain: branch,
                call: statement.call.clone(),
                serial,
                needs_guard: false,
            });
            serial += 1;
        }
    }
    items.sort_by_key(|item| (item.call.order, item.serial));
    plan_depth(iterators, 0, items, context)
}

fn plan_depth(
    iterators: &[String],
    depth: usize,
    items: Vec<WorkItem>,
    facts: ScanDomain,
) -> Result<ScanPlan, ScanError> {
    if items.is_empty() {
        return Ok(ScanPlan::Empty);
    }
    if depth == iterators.len() {
        return Ok(plan_calls(items, facts));
    }

    let iterator = &iterators[depth];
    let future = &iterators[depth + 1..];
    let mut groups: Vec<LoopGroup> = Vec::new();
    for item in items {
        let projected = item.domain.project_names(future);
        for cell in projected.branches() {
            if cell.is_empty() {
                continue;
            }
            let bounds = cell.bounds(iterator).ok_or_else(|| {
                if cell.relation.coordinate_has_bound(
                    cell.names.iter().position(|name| name == iterator).unwrap(),
                    true,
                ) && cell.relation.coordinate_has_bound(
                    cell.names.iter().position(|name| name == iterator).unwrap(),
                    false,
                ) {
                    ScanError::NonAffine {
                        iterator: iterator.clone(),
                        domain: cell.clone(),
                    }
                } else {
                    ScanError::Unbounded {
                        iterator: iterator.clone(),
                        domain: cell.clone(),
                    }
                }
            })?;
            for name in future {
                if bounds.lower.contains_variable(name) || bounds.upper.contains_variable(name) {
                    return Err(ScanError::NonAffine {
                        iterator: iterator.clone(),
                        domain: cell,
                    });
                }
            }
            let fixed = bounds.lower == bounds.upper;
            let guard = if fixed && depth > 0 {
                bounds.guard.universe_like()
            } else if bounds.guard.has_unknown_divisions() {
                bounds.guard.universe_like()
            } else {
                bounds.guard.gist(&facts)
            };
            if guard.is_empty() {
                continue;
            }
            let key = LoopKey {
                guard,
                lower: bounds.lower,
                upper: bounds.upper,
                stride: bounds.stride,
                fixed,
            };
            let mut grouped = false;
            for group in &mut groups {
                let same_scan = loop_keys_equivalent(&group.key, &key);
                if merge_loop_keys(&mut group.key, &key) {
                    let mut grouped_item = item.clone();
                    if !same_scan {
                        for existing in &mut group.items {
                            existing.needs_guard = true;
                        }
                        grouped_item.needs_guard = true;
                    }
                    group.items.push(grouped_item);
                    grouped = true;
                    break;
                }
            }
            if !grouped {
                groups.push(LoopGroup {
                    key,
                    items: vec![item.clone()],
                });
            }
        }
    }

    let mut plans = Vec::with_capacity(groups.len());
    for group in groups {
        let guarded_facts = facts.intersect(&group.key.guard);
        let body = if group.key.fixed {
            let replacement = group.key.lower.clone();
            let replacements = BTreeMap::from([(iterator.clone(), replacement.clone())]);
            let mut substituted = Vec::with_capacity(group.items.len());
            for mut item in group.items {
                let Some(domain) = item.domain.fix_and_project(iterator, &replacement) else {
                    return Err(ScanError::NonAffine {
                        iterator: iterator.clone(),
                        domain: item.domain,
                    });
                };
                item.domain = domain;
                item.call.arguments = item
                    .call
                    .arguments
                    .iter()
                    .map(|argument| argument.substitute(&replacements))
                    .collect();
                substituted.push(item);
            }
            let next_facts = guarded_facts
                .fix_and_project(iterator, &replacement)
                .unwrap_or(guarded_facts);
            plan_depth(iterators, depth + 1, substituted, next_facts)?
        } else {
            let loop_facts = guarded_facts
                .constrain_between(iterator, &group.key.lower, &group.key.upper)
                .unwrap_or_else(|| guarded_facts.clone());
            let body = plan_depth(iterators, depth + 1, group.items, loop_facts)?;
            if body == ScanPlan::Empty {
                ScanPlan::Empty
            } else {
                ScanPlan::Loop(ScanLoop {
                    iterator: iterator.clone(),
                    lower: group.key.lower.clone(),
                    upper: group.key.upper.clone(),
                    stride: group.key.stride.clone(),
                    body: Box::new(body),
                })
            }
        };
        if body == ScanPlan::Empty {
            continue;
        }
        plans.push(if group.key.guard.is_universe() {
            body
        } else {
            ScanPlan::Guard(ScanGuard {
                condition: group.key.guard,
                body: Box::new(body),
            })
        });
    }
    Ok(block(plans))
}

fn loop_keys_equivalent(left: &LoopKey, right: &LoopKey) -> bool {
    left.lower == right.lower
        && left.upper == right.upper
        && left.stride == right.stride
        && left.fixed == right.fixed
        && left.guard.equivalent(&right.guard)
}

fn merge_loop_keys(left: &mut LoopKey, right: &LoopKey) -> bool {
    if loop_keys_equivalent(left, right) {
        return true;
    }
    if left.fixed && right.fixed {
        return false;
    }
    if left.stride != right.stride || !left.guard.equivalent(&right.guard) {
        return false;
    }
    let (
        ParsedExpr::Const(left_lower),
        ParsedExpr::Const(left_upper),
        ParsedExpr::Const(right_lower),
        ParsedExpr::Const(right_upper),
    ) = (&left.lower, &left.upper, &right.lower, &right.upper)
    else {
        return false;
    };
    if left.stride <= 0 {
        return false;
    }
    let mut residue_delta = right_lower.clone() - left_lower;
    residue_delta %= &left.stride;
    if residue_delta != 0 {
        return false;
    }
    if right_lower > &(left_upper.clone() + &left.stride)
        || left_lower > &(right_upper.clone() + &left.stride)
    {
        return false;
    }
    if right_lower < left_lower {
        left.lower = right.lower.clone();
    }
    if right_upper > left_upper {
        left.upper = right.upper.clone();
    }
    left.fixed = left.lower == left.upper;
    true
}

fn plan_calls(mut items: Vec<WorkItem>, facts: ScanDomain) -> ScanPlan {
    if items.len() == 1 && !items[0].needs_guard {
        return ScanPlan::Call(items.pop().expect("one scan item").call);
    }
    items.sort_by(|left, right| {
        left.call
            .order
            .cmp(&right.call.order)
            .then_with(|| {
                match (
                    left.domain.constant_lower_key(),
                    right.domain.constant_lower_key(),
                ) {
                    (Some(left), Some(right)) => right.cmp(&left),
                    _ => std::cmp::Ordering::Equal,
                }
            })
            .then(left.serial.cmp(&right.serial))
    });
    let mut groups: Vec<(ScanDomain, Vec<ScanCall>)> = Vec::new();
    for item in items {
        let condition = item.domain.gist(&facts);
        if condition.is_empty() {
            continue;
        }
        if let Some((_, calls)) = groups
            .last_mut()
            .filter(|(guard, _)| guard.equivalent(&condition))
        {
            calls.push(item.call);
        } else {
            groups.push((condition, vec![item.call]));
        }
    }
    let plans = groups
        .into_iter()
        .map(|(condition, mut calls)| {
            calls.sort_by_key(|call| call.order);
            let body = block(calls.into_iter().map(ScanPlan::Call).collect());
            if condition.is_universe() {
                body
            } else {
                ScanPlan::Guard(ScanGuard {
                    condition,
                    body: Box::new(body),
                })
            }
        })
        .collect();
    block(plans)
}

fn block(plans: Vec<ScanPlan>) -> ScanPlan {
    let mut flat = Vec::new();
    for plan in plans {
        match plan {
            ScanPlan::Empty => {}
            ScanPlan::Block(nested) => flat.extend(nested),
            plan => flat.push(plan),
        }
    }
    match flat.len() {
        0 => ScanPlan::Empty,
        1 => flat.pop().expect("one plan"),
        _ => ScanPlan::Block(flat),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::{CompareOp, ParsedFormula};

    fn var(name: &str) -> ParsedExpr {
        ParsedExpr::var(name)
    }

    fn int(value: i32) -> ParsedExpr {
        ParsedExpr::integer(value)
    }
    fn cmp(op: CompareOp, left: ParsedExpr, right: ParsedExpr) -> ParsedFormula {
        ParsedFormula::Compare(op, left, right)
    }

    fn and(values: Vec<ParsedFormula>) -> ParsedFormula {
        ParsedFormula::And(values).simplify()
    }

    fn add(left: ParsedExpr, right: ParsedExpr) -> ParsedExpr {
        ParsedExpr::Add(Box::new(left), Box::new(right)).simplify()
    }

    fn mul(value: i32, expression: ParsedExpr) -> ParsedExpr {
        ParsedExpr::Mul(Box::new(int(value)), Box::new(expression)).simplify()
    }

    fn compile(
        ctx: &Context,
        formula: &ParsedFormula,
        params: &[&str],
        iterators: &[&str],
    ) -> ScanDomain {
        let names = params
            .iter()
            .chain(iterators)
            .map(|name| (*name).to_owned())
            .collect::<Vec<_>>();
        let relation = RelationData::compile_parsed(
            Space::set(ctx, params.len(), iterators.len()),
            &names,
            formula,
        )
        .expect("test domain must be Presburger");
        ScanDomain::new(relation, names, params.len())
    }

    fn statement(
        ctx: &Context,
        name: &str,
        order: usize,
        domain: ParsedFormula,
        params: &[&str],
        iterators: &[&str],
        arguments: Vec<ParsedExpr>,
    ) -> ScanStatement {
        ScanStatement {
            domain: compile(ctx, &domain, params, iterators),
            call: ScanCall {
                statement: name.to_owned(),
                order,
                arguments,
            },
        }
    }

    fn universe(ctx: &Context, params: &[&str], iterators: &[&str]) -> ScanDomain {
        compile(ctx, &ParsedFormula::True, params, iterators)
    }

    fn unwrap_loop(plan: &ScanPlan) -> &ScanLoop {
        match plan {
            ScanPlan::Loop(loop_) => loop_,
            ScanPlan::Guard(guard) => unwrap_loop(&guard.body),
            _ => panic!("expected loop, got {plan:?}"),
        }
    }

    #[test]
    fn triangular_bounds_do_not_depend_on_future_iterators() {
        let ctx = Context::new();
        let domain = and(vec![
            cmp(CompareOp::Le, int(0), var("i")),
            cmp(CompareOp::Le, var("i"), var("n")),
            cmp(CompareOp::Le, var("i"), var("j")),
            cmp(CompareOp::Le, var("j"), var("n")),
        ]);
        let plan = plan_scan(
            &["i".into(), "j".into()],
            vec![statement(
                &ctx,
                "S",
                0,
                domain,
                &["n"],
                &["i", "j"],
                vec![var("i"), var("j")],
            )],
            compile(
                &ctx,
                &cmp(CompareOp::Ge, var("n"), int(0)),
                &["n"],
                &["i", "j"],
            ),
        )
        .unwrap();
        let outer = unwrap_loop(&plan);
        assert_eq!(outer.lower, int(0));
        assert_eq!(outer.upper, var("n"));
        let inner = unwrap_loop(&outer.body);
        assert_eq!(inner.lower, var("i"));
        assert_eq!(inner.upper, var("n"));
    }

    #[test]
    fn disjoint_native_cells_remain_separate() {
        let ctx = Context::new();
        let domain = ParsedFormula::Or(vec![
            and(vec![
                cmp(CompareOp::Le, int(0), var("i")),
                cmp(CompareOp::Le, var("i"), int(2)),
            ]),
            and(vec![
                cmp(CompareOp::Le, int(5), var("i")),
                cmp(CompareOp::Le, var("i"), int(7)),
            ]),
        ]);
        let plan = plan_scan(
            &["i".into()],
            vec![statement(&ctx, "S", 0, domain, &[], &["i"], vec![var("i")])],
            universe(&ctx, &[], &["i"]),
        )
        .unwrap();
        let ScanPlan::Block(cells) = plan else {
            panic!("expected two cells")
        };
        assert_eq!(cells.len(), 2);
        assert_eq!(
            (
                unwrap_loop(&cells[0]).lower.clone(),
                unwrap_loop(&cells[0]).upper.clone()
            ),
            (int(0), int(2))
        );
        assert_eq!(
            (
                unwrap_loop(&cells[1]).lower.clone(),
                unwrap_loop(&cells[1]).upper.clone()
            ),
            (int(5), int(7))
        );
    }

    #[test]
    fn singleton_dimension_is_substituted_without_a_loop() {
        let ctx = Context::new();
        let plan = plan_scan(
            &["i".into()],
            vec![statement(
                &ctx,
                "S",
                3,
                cmp(CompareOp::Eq, var("i"), int(3)),
                &[],
                &["i"],
                vec![add(var("i"), int(1))],
            )],
            universe(&ctx, &[], &["i"]),
        )
        .unwrap();
        let ScanPlan::Call(call) = plan else {
            panic!("expected direct call")
        };
        assert_eq!(call.arguments, vec![int(4)]);
    }

    #[test]
    fn non_unit_bounds_use_exact_floor_and_ceiling() {
        let ctx = Context::new();
        let domain = and(vec![
            cmp(CompareOp::Ge, mul(2, var("i")), var("m")),
            cmp(CompareOp::Le, mul(3, var("i")), var("n")),
        ]);
        let plan = plan_scan(
            &["i".into()],
            vec![statement(
                &ctx,
                "S",
                0,
                domain,
                &["m", "n"],
                &["i"],
                vec![var("i")],
            )],
            universe(&ctx, &["m", "n"], &["i"]),
        )
        .unwrap();
        let loop_ = unwrap_loop(&plan);
        assert!(matches!(loop_.lower, ParsedExpr::Neg(_)));
        assert!(matches!(loop_.upper, ParsedExpr::FloorDiv(_, _)));
    }

    #[test]
    fn native_stride_classes_are_not_merged() {
        let ctx = Context::new();
        let class = |residue| {
            and(vec![
                cmp(CompareOp::Le, int(0), var("i")),
                cmp(CompareOp::Le, var("i"), int(9)),
                cmp(
                    CompareOp::Eq,
                    ParsedExpr::Mod(Box::new(var("i")), Box::new(int(2))),
                    int(residue),
                ),
            ])
        };
        let plan = plan_scan(
            &["i".into()],
            vec![
                statement(&ctx, "even", 0, class(0), &[], &["i"], vec![var("i")]),
                statement(&ctx, "odd", 1, class(1), &[], &["i"], vec![var("i")]),
            ],
            universe(&ctx, &[], &["i"]),
        )
        .unwrap();
        let ScanPlan::Block(classes) = plan else {
            panic!("expected residue classes")
        };
        assert_eq!(unwrap_loop(&classes[0]).stride, 2);
        assert_eq!(unwrap_loop(&classes[1]).stride, 2);
        assert_eq!(unwrap_loop(&classes[0]).lower, int(0));
        assert_eq!(unwrap_loop(&classes[1]).lower, int(1));
    }

    #[test]
    fn unbounded_native_domain_is_rejected_without_enumeration() {
        let ctx = Context::new();
        let error = plan_scan(
            &["i".into()],
            vec![statement(
                &ctx,
                "S",
                0,
                cmp(CompareOp::Le, int(0), var("i")),
                &[],
                &["i"],
                vec![var("i")],
            )],
            universe(&ctx, &[], &["i"]),
        )
        .unwrap_err();
        assert!(matches!(error, ScanError::Unbounded { .. }));
    }
}
