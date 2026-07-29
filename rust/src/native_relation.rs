use crate::basic_map::BasicMapData;
use crate::formula::{CompareOp, ParsedExpr, ParsedFormula};
use crate::int::{IntMatrix, IntVec, normalize_seq};
use crate::sample::integer_sample;
use crate::sample::{IntegerLpResult, maximize_integer, minimize_integer};
use crate::{Space, SpaceDim};
use rug::{Integer, Rational};
use std::collections::BTreeMap;

/// Finite union of native basic maps/basic sets in one space.
///
/// This is the storage model behind isl's `isl_map`/`isl_set`: disjunction is
/// structural, while each part remains a conjunction of affine constraints.
#[derive(Clone, Debug)]
pub(crate) struct RelationData {
    space: Space,
    parts: Vec<BasicMapData>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum AffineOptimum {
    Empty,
    Unbounded,
    Optimal(Rational),
}

impl RelationData {
    pub(crate) fn empty(space: Space) -> Self {
        Self {
            space,
            parts: Vec::new(),
        }
    }

    pub(crate) fn universe(space: Space) -> Self {
        Self::from_basic(BasicMapData::universe(space))
    }

    pub(crate) fn from_basic(basic: BasicMapData) -> Self {
        let space = basic.space().clone();
        let parts = if basic.is_empty_exact() {
            Vec::new()
        } else {
            vec![basic]
        };
        Self { space, parts }
    }

    pub(crate) fn space(&self) -> &Space {
        &self.space
    }

    pub(crate) fn parts(&self) -> &[BasicMapData] {
        &self.parts
    }

    fn assert_same_space(&self, other: &Self) {
        self.space.ctx().assert_same(other.space.ctx());
        assert_eq!(self.space, other.space, "relation spaces do not match");
    }

    fn remove_empty_parts(&mut self) {
        self.parts.retain(|part| !part.is_empty_exact());
    }

    pub(crate) fn union(mut self, other: Self) -> Self {
        self.assert_same_space(&other);
        self.parts.extend(other.parts);
        self
    }

    pub(crate) fn intersect(self, other: Self) -> Self {
        self.assert_same_space(&other);
        let mut parts = Vec::new();
        for left in self.parts {
            for right in &other.parts {
                let part = left.clone().intersect(right.clone());
                if !part.is_empty_exact() {
                    parts.push(part);
                }
            }
        }
        Self {
            space: self.space,
            parts,
        }
    }

    pub(crate) fn subtract(self, other: Self) -> Self {
        self.assert_same_space(&other);
        // A zero-dimensional relation has exactly one possible visible point.
        // This is the dimension-zero base case of `isl_map_subtract`
        // (`isl_map_subtract.c:525-581`): any nonempty subtractor covers it.
        if self.space.total_dim() == 0 {
            return if self.is_empty() || !other.is_empty() {
                Self::empty(self.space)
            } else {
                self
            };
        }
        let mut subtractors = other.parts;
        for subtractor in &mut subtractors {
            subtractor.compute_divisions();
            assert!(
                subtractor.divisions_known(),
                "subtraction requires recoverable local division expressions"
            );
        }
        let mut result = Vec::new();
        for part in self.parts {
            let mut remaining = vec![part];
            for subtractor in &subtractors {
                remaining = remaining
                    .into_iter()
                    .flat_map(|part| part.subtract_known(subtractor))
                    .collect();
                if remaining.is_empty() {
                    break;
                }
            }
            result.extend(remaining);
        }
        let mut relation = Self {
            space: self.space,
            parts: result,
        };
        relation.remove_empty_parts();
        relation
    }

    pub(crate) fn complement(self) -> Self {
        Self::universe(self.space.clone()).subtract(self)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.parts.iter().all(BasicMapData::is_empty_exact)
    }

    pub(crate) fn is_disjoint(&self, other: &Self) -> bool {
        self.clone().intersect(other.clone()).is_empty()
    }

    pub(crate) fn is_subset(&self, other: &Self) -> bool {
        self.clone().subtract(other.clone()).is_empty()
    }

    pub(crate) fn is_equal(&self, other: &Self) -> bool {
        self.is_subset(other) && other.is_subset(self)
    }

    pub(crate) fn is_single_valued(&self) -> bool {
        assert!(self.space.is_map(), "single-valuedness requires a map");
        let parameters = self.space.dim(SpaceDim::Param);
        let inputs = self.space.dim(SpaceDim::In);
        let outputs = self.space.dim(SpaceDim::Out);
        let witness_space = Space::set(self.space.ctx(), parameters, inputs + 2 * outputs);
        let mut left_map = (0..parameters + inputs).collect::<Vec<_>>();
        left_map.extend((0..outputs).map(|position| parameters + inputs + position));
        let mut right_map = (0..parameters + inputs).collect::<Vec<_>>();
        right_map.extend((0..outputs).map(|position| parameters + inputs + outputs + position));
        let pairs = self
            .clone()
            .remap_visible(witness_space.clone(), &left_map)
            .intersect(
                self.clone()
                    .remap_visible(witness_space.clone(), &right_map),
            );
        for position in 0..outputs {
            for reverse in [false, true] {
                let mut different = vec![Integer::from(0); 1 + witness_space.total_dim()];
                different[0] = Integer::from(-1);
                let left = 1 + parameters + inputs + position;
                let right = left + outputs;
                if reverse {
                    different[right] = Integer::from(1);
                    different[left] = Integer::from(-1);
                } else {
                    different[left] = Integer::from(1);
                    different[right] = Integer::from(-1);
                }
                if !pairs.clone().add_inequality(different).is_empty() {
                    return false;
                }
            }
        }
        true
    }

    pub(crate) fn sample(&self) -> Option<Vec<Integer>> {
        let visible = self.space.total_dim();
        self.parts.iter().find_map(|part| {
            let sample = integer_sample(part)?;
            Some(sample.as_slice()[..visible].to_vec())
        })
    }

    pub(crate) fn is_plain_universe(&self) -> bool {
        self.parts.len() == 1 && self.parts[0].is_plain_universe()
    }

    pub(crate) fn involves_locals(&self) -> bool {
        self.parts.iter().any(|part| part.division_count() != 0)
    }

    pub(crate) fn align_parameters(
        self,
        source: &[String],
        target: &[String],
        space: Space,
    ) -> Self {
        assert_eq!(
            self.space.total_dim() - source.len(),
            space.total_dim() - target.len(),
            "parameter alignment changed tuple dimensions"
        );
        let tuple_dimensions = self.space.total_dim() - source.len();
        let mut visible_map = source
            .iter()
            .map(|name| {
                target
                    .iter()
                    .position(|target| target == name)
                    .unwrap_or_else(|| panic!("aligned parameter set dropped {name}"))
            })
            .collect::<Vec<_>>();
        visible_map.extend((0..tuple_dimensions).map(|position| target.len() + position));
        self.remap_visible(space, &visible_map)
    }

    pub(crate) fn remap_visible(self, space: Space, visible_map: &[usize]) -> Self {
        let parts = self
            .parts
            .into_iter()
            .map(|part| part.remap_visible(space.clone(), visible_map))
            .collect();
        Self { space, parts }
    }

    pub(crate) fn add_equality(mut self, row: Vec<Integer>) -> Self {
        assert_eq!(row.len(), 1 + self.space.total_dim());
        for part in &mut self.parts {
            let mut expanded = row.clone();
            expanded.resize(1 + part.total_dimension(), Integer::from(0));
            part.add_equality(IntVec::from_values(expanded));
        }
        self.remove_empty_parts();
        self
    }

    pub(crate) fn add_inequality(mut self, row: Vec<Integer>) -> Self {
        assert_eq!(row.len(), 1 + self.space.total_dim());
        for part in &mut self.parts {
            let mut expanded = row.clone();
            expanded.resize(1 + part.total_dimension(), Integer::from(0));
            part.add_inequality(IntVec::from_values(expanded));
        }
        self.remove_empty_parts();
        self
    }

    pub(crate) fn add_constraint(
        mut self,
        equality: bool,
        row: Vec<Integer>,
        divs: &[Integer],
    ) -> Self {
        assert_eq!(row.len(), 1 + self.space.total_dim());
        for part in &mut self.parts {
            assert_eq!(
                part.division_count(),
                divs.len(),
                "constraint local divisions do not match basic relation divisions"
            );
            let mut expanded = row.clone();
            expanded.extend(divs.iter().cloned());
            if equality {
                part.add_equality(IntVec::from_values(expanded));
            } else {
                part.add_inequality(IntVec::from_values(expanded));
            }
        }
        self.remove_empty_parts();
        self
    }

    pub(crate) fn insert_dims(mut self, dim: SpaceDim, position: usize, count: usize) -> Self {
        for part in &mut self.parts {
            part.insert_dimensions(dim, position, count);
        }
        self.space = self.space.clone().insert_dims(dim, position, count);
        self
    }

    pub(crate) fn eliminate_dims(mut self, dim: SpaceDim, position: usize, count: usize) -> Self {
        for part in &mut self.parts {
            part.eliminate_dimensions(dim, position, count);
        }
        self.remove_empty_parts();
        self
    }

    pub(crate) fn involves_dims(&self, first: usize, count: usize) -> bool {
        assert!(first + count <= self.space.total_dim());
        self.parts.iter().any(|part| {
            (0..part.equality_count()).any(|row| {
                part.equalities().row(row)[1 + first..1 + first + count]
                    .iter()
                    .any(|value| value != &0)
            }) || (0..part.inequality_count()).any(|row| {
                part.inequalities().row(row)[1 + first..1 + first + count]
                    .iter()
                    .any(|value| value != &0)
            }) || (0..part.division_count()).any(|row| {
                part.divisions().row(row)[2 + first..2 + first + count]
                    .iter()
                    .any(|value| value != &0)
            })
        })
    }

    pub(crate) fn coordinate_is_bounded(&self, position: usize) -> bool {
        assert!(position < self.space.total_dim());
        let mut has_nonempty_part = false;
        for part in &self.parts {
            let mut objective = vec![Integer::from(0); 1 + part.total_dimension()];
            objective[1 + position] = Integer::from(1);
            for minimum in [true, false] {
                let result = if minimum {
                    minimize_integer(part, &objective)
                } else {
                    maximize_integer(part, &objective)
                };
                match result {
                    IntegerLpResult::Empty => {}
                    IntegerLpResult::Unbounded => return false,
                    IntegerLpResult::Optimal { .. } => {
                        has_nonempty_part = true;
                    }
                }
            }
        }
        has_nonempty_part || self.is_empty()
    }

    pub(crate) fn coordinate_has_bound(&self, position: usize, lower: bool) -> bool {
        assert!(position < self.space.total_dim());
        self.parts.iter().all(|part| {
            let mut objective = vec![Integer::from(0); 1 + part.total_dimension()];
            objective[1 + position] = Integer::from(1);
            !matches!(
                if lower {
                    minimize_integer(part, &objective)
                } else {
                    maximize_integer(part, &objective)
                },
                IntegerLpResult::Unbounded
            )
        })
    }

    pub(crate) fn try_project_out_unit(
        mut self,
        dim: SpaceDim,
        position: usize,
        count: usize,
    ) -> Option<Self> {
        for part in &mut self.parts {
            if !part.try_project_out_unit(dim, position, count) {
                return None;
            }
        }
        self.space = self
            .space
            .clone()
            .drop_dims(dim, position..position + count);
        self.remove_empty_parts();
        Some(self)
    }

    pub(crate) fn project_out(mut self, dim: SpaceDim, position: usize, count: usize) -> Self {
        for part in &mut self.parts {
            if !part.try_project_out_unit(dim, position, count) {
                part.project_out(dim, position, count);
            }
        }
        self.space = self
            .space
            .clone()
            .drop_dims(dim, position..position + count);
        self.remove_empty_parts();
        self
    }

    pub(crate) fn reset_space(mut self, space: Space) -> Self {
        assert_eq!(self.space.total_dim(), space.total_dim());
        for part in &mut self.parts {
            part.reset_space(space.clone());
        }
        self.space = space;
        self
    }

    pub(crate) fn reverse(self) -> Self {
        assert!(self.space.is_map(), "reverse requires a map relation");
        let space = self.space.clone().reverse();
        let parts = self.parts.into_iter().map(BasicMapData::reverse).collect();
        Self { space, parts }
    }

    pub(crate) fn domain(self) -> Self {
        assert!(self.space.is_map(), "domain requires a map relation");
        let space = self.space.domain();
        let parts = self
            .parts
            .into_iter()
            .map(BasicMapData::domain)
            .filter(|part| !part.is_empty_exact())
            .collect();
        Self { space, parts }
    }

    pub(crate) fn range(self) -> Self {
        assert!(self.space.is_map(), "range requires a map relation");
        let space = self.space.range();
        let parts = self
            .parts
            .into_iter()
            .map(BasicMapData::range)
            .filter(|part| !part.is_empty_exact())
            .collect();
        Self { space, parts }
    }

    pub(crate) fn apply_range(self, other: Self) -> Self {
        let space = self.space.clone().join(other.space.clone());
        let mut parts = Vec::new();
        for left in self.parts {
            for right in &other.parts {
                let part = left.clone().apply_range(right.clone());
                if !part.is_empty_exact() {
                    parts.push(part);
                }
            }
        }
        Self { space, parts }
    }

    pub(crate) fn product(self, other: Self) -> Self {
        let space = self.space.clone().product(other.space.clone());
        let mut parts = Vec::new();
        for left in self.parts {
            for right in &other.parts {
                let part = left.clone().product(right.clone());
                if !part.is_empty_exact() {
                    parts.push(part);
                }
            }
        }
        Self { space, parts }
    }

    pub(crate) fn detect_equalities(mut self) -> Self {
        for part in &mut self.parts {
            part.detect_equalities();
        }
        self.remove_empty_parts();
        self
    }

    pub(crate) fn remove_redundancies(mut self) -> Self {
        for part in &mut self.parts {
            part.remove_redundancies();
        }
        self.remove_empty_parts();
        self
    }

    pub(crate) fn compute_divisions(mut self) -> Self {
        for part in &mut self.parts {
            part.compute_divisions();
        }
        self.remove_empty_parts();
        self
    }

    /// Port the constraint gist semantics of `isl_map_gist`: drop a
    /// constraint exactly when it is implied by the context together with the
    /// other constraints in the same basic disjunct.
    pub(crate) fn gist(self, context: &Self) -> Self {
        self.assert_same_space(context);
        if self.is_plain_universe() || context.is_plain_universe() {
            return self;
        }
        if context.is_empty() {
            return Self::universe(self.space.clone());
        }
        if self.clone().intersect(context.clone()).is_empty() {
            return Self::empty(self.space.clone());
        }
        if context.is_subset(&self) {
            return Self::universe(self.space.clone());
        }

        // `isl_map_gist` first exploits affine equalities that hold
        // throughout the context.  Extract only equalities without local
        // coefficients; these can be substituted into every disjunct
        // without choosing a context branch.
        let visible = self.space.total_dim();
        let mut context_equalities = Vec::<Vec<Integer>>::new();
        for context_part in &context.parts {
            for row_index in 0..context_part.equality_count() {
                let row = context_part.equalities().row(row_index);
                if row[1 + visible..]
                    .iter()
                    .any(|coefficient| coefficient != &0)
                {
                    continue;
                }
                let mut equality = row[..1 + visible].to_vec();
                normalize_seq(&mut equality);
                if context_equalities.contains(&equality) {
                    continue;
                }
                let mut required = BasicMapData::universe(self.space.clone());
                required.add_equality(IntVec::from_values(equality.clone()));
                if context.is_subset(&Self::from_basic(required)) {
                    context_equalities.push(equality);
                }
            }
        }

        let space = self.space.clone();
        let mut parts = Vec::with_capacity(self.parts.len());
        for mut part in self.parts {
            for equality in &context_equalities {
                part.gist_substitute_equality(equality);
            }
            let mut equality = part.equality_count();
            while equality != 0 {
                equality -= 1;
                let row = part.equalities().row(equality).to_vec();
                let mut candidate = part.clone();
                candidate.remove_equality(equality);
                let under_context = Self::from_basic(candidate.clone()).intersect(context.clone());
                let mut required = BasicMapData::from_local_space(part.local_space());
                required.add_equality(IntVec::from_values(row));
                if under_context.is_subset(&Self::from_basic(required)) {
                    part = candidate;
                }
            }

            let mut inequality = part.inequality_count();
            while inequality != 0 {
                inequality -= 1;
                let row = part.inequalities().row(inequality).to_vec();
                let mut candidate = part.clone();
                candidate.remove_inequality(inequality);
                let under_context = Self::from_basic(candidate.clone()).intersect(context.clone());
                let mut required = BasicMapData::from_local_space(part.local_space());
                required.add_inequality(IntVec::from_values(row));
                if under_context.is_subset(&Self::from_basic(required)) {
                    part = candidate;
                }
            }
            part.remove_redundancies();
            if !part.is_empty_exact() {
                parts.push(part);
            }
        }
        Self { space, parts }
    }

    pub(crate) fn coalesce(mut self) -> Self {
        for part in &mut self.parts {
            part.compute_divisions();
            part.remove_redundancies();
        }
        self.remove_empty_parts();
        loop {
            let mut replacement = None;
            'pairs: for left in 0..self.parts.len() {
                for right in left + 1..self.parts.len() {
                    if !self.parts[left].divisions_known() || !self.parts[right].divisions_known() {
                        continue;
                    }
                    let left_relation = Self::from_basic(self.parts[left].clone());
                    let right_relation = Self::from_basic(self.parts[right].clone());
                    let merged = if left_relation.is_subset(&right_relation) {
                        Some(self.parts[right].clone())
                    } else if right_relation.is_subset(&left_relation) {
                        Some(self.parts[left].clone())
                    } else if let Some(hull) =
                        self.parts[left].common_constraint_hull(&self.parts[right])
                    {
                        let pair = left_relation.union(right_relation);
                        Self::from_basic(hull.clone())
                            .is_subset(&pair)
                            .then_some(hull)
                    } else {
                        None
                    };
                    if let Some(merged) = merged {
                        replacement = Some((left, right, merged));
                        break 'pairs;
                    }
                }
            }
            let Some((left, right, merged)) = replacement else {
                break;
            };
            self.parts[left] = merged;
            self.parts.remove(right);
        }
        self
    }

    fn affine_expression(row: &[Integer], variable_names: &[String]) -> ParsedExpr {
        assert_eq!(row.len(), 1 + variable_names.len());
        let mut expression = ParsedExpr::Const(row[0].clone());
        for (coefficient, variable) in row[1..].iter().zip(variable_names) {
            if coefficient == &0 {
                continue;
            }
            let term = if coefficient == &1 {
                ParsedExpr::var(variable)
            } else {
                ParsedExpr::Mul(
                    Box::new(ParsedExpr::Const(coefficient.clone())),
                    Box::new(ParsedExpr::var(variable)),
                )
            };
            expression = ParsedExpr::Add(Box::new(expression), Box::new(term)).simplify();
        }
        expression
    }

    pub(crate) fn format_condition(&self, visible_names: &[String]) -> String {
        assert_eq!(visible_names.len(), self.space.total_dim());
        if self.parts.is_empty() {
            return "false".to_owned();
        }
        let mut disjuncts = Vec::with_capacity(self.parts.len());
        for (piece, part) in self.parts.iter().enumerate() {
            let local_names = (0..part.division_count())
                .map(|division| format!("__isl_native_{piece}_div_{division}"))
                .collect::<Vec<_>>();
            let mut variable_names = visible_names.to_vec();
            variable_names.extend(local_names.iter().cloned());
            let mut conjuncts = Vec::with_capacity(
                part.equality_count() + part.inequality_count() + 2 * part.division_count(),
            );
            for equality in 0..part.equality_count() {
                conjuncts.push(format!(
                    "{} = 0",
                    Self::affine_expression(part.equalities().row(equality), &variable_names,)
                ));
            }
            for inequality in 0..part.inequality_count() {
                conjuncts.push(format!(
                    "{} >= 0",
                    Self::affine_expression(part.inequalities().row(inequality), &variable_names,)
                ));
            }
            for inequality in part.known_division_inequalities() {
                conjuncts.push(format!(
                    "{} >= 0",
                    Self::affine_expression(&inequality, &variable_names)
                ));
            }
            let body = match conjuncts.len() {
                0 => "true".to_owned(),
                1 => conjuncts.pop().unwrap(),
                _ => format!("({})", conjuncts.join(" and ")),
            };
            disjuncts.push(if local_names.is_empty() {
                body
            } else {
                format!("exists ({} : {body})", local_names.join(", "))
            });
        }
        match disjuncts.len() {
            0 => "false".to_owned(),
            1 => disjuncts.pop().unwrap(),
            _ => format!("({})", disjuncts.join(" or ")),
        }
    }

    pub(crate) fn solved_output_expression(
        &self,
        position: usize,
        variable_names: &[String],
    ) -> Option<ParsedExpr> {
        let output = self.space.dim(SpaceDim::Param) + self.space.dim(SpaceDim::In) + position;
        let mut result = None;
        for part in &self.parts {
            let row = (0..part.equality_count())
                .map(|index| part.equalities().row(index))
                .find(|row| row[1 + output] == 1 || row[1 + output] == -1)?;
            if part.division_count() != 0 {
                return None;
            }
            let coefficient = row[1 + output].clone();
            let mut rest = row.to_vec();
            rest[1 + output] = Integer::from(0);
            let rest = Self::affine_expression(&rest, variable_names);
            let expression = if coefficient == 1 {
                ParsedExpr::Neg(Box::new(rest)).simplify()
            } else {
                rest
            };
            if result.as_ref().is_some_and(|value| value != &expression) {
                return None;
            }
            result = Some(expression);
        }
        result
    }

    fn affine_equations(points: &[Vec<Integer>]) -> Vec<Vec<Integer>> {
        let dimensions = points.first().map_or(0, Vec::len);
        if dimensions == 0 {
            return Vec::new();
        }
        let kernel = if points.len() == 1 {
            IntMatrix::identity(dimensions)
        } else {
            IntMatrix::from_rows(points[1..].iter().map(|point| {
                point
                    .iter()
                    .zip(&points[0])
                    .map(|(value, origin)| value - origin)
                    .map(Integer::from)
                    .collect::<Vec<_>>()
            }))
            .right_kernel()
        };
        let mut equalities = Vec::with_capacity(kernel.columns());
        for column in 0..kernel.columns() {
            let mut row = Vec::with_capacity(1 + dimensions);
            let mut constant = Integer::from(0);
            for dimension in 0..dimensions {
                constant -= &kernel[(dimension, column)] * &points[0][dimension];
            }
            row.push(constant);
            row.extend((0..dimensions).map(|dimension| kernel[(dimension, column)].clone()));
            normalize_seq(&mut row);
            if let Some(first) = row[1..].iter().find(|value| value != &&0) {
                if first < &0 {
                    for value in &mut row {
                        *value = -value.clone();
                    }
                }
            }
            equalities.push(row);
        }
        equalities
    }

    fn part_visible_row(part: &BasicMapData, visible_row: &[Integer]) -> Vec<Integer> {
        let visible = part.space().total_dim();
        assert_eq!(visible_row.len(), 1 + visible);
        let mut row = vec![Integer::from(0); 1 + part.total_dimension()];
        row[..1 + visible].clone_from_slice(visible_row);
        row
    }

    fn implies_visible_equality(&self, row: &[Integer]) -> bool {
        self.parts
            .iter()
            .all(|part| part.implies_equality(&Self::part_visible_row(part, row)))
    }

    fn sample_outside_visible_equality(&self, row: &[Integer]) -> Option<Vec<Integer>> {
        let visible = self.space.total_dim();
        for part in &self.parts {
            assert!(
                !part.flags().rational,
                "relation storage must not retain temporary rational basic parts"
            );
            let expanded = Self::part_visible_row(part, row);
            for negative in [false, true] {
                let mut violation = if negative {
                    expanded
                        .iter()
                        .map(|value| -value.clone())
                        .collect::<Vec<_>>()
                } else {
                    expanded.clone()
                };
                violation[0] -= 1;
                let mut probe = part.clone();
                probe.add_inequality(IntVec::from_values(violation));
                if let Some(sample) = integer_sample(&probe) {
                    return Some(sample.as_slice()[..visible].to_vec());
                }
            }
        }
        None
    }

    pub(crate) fn affine_hull(&self) -> BasicMapData {
        let Some(first) = self.sample() else {
            return BasicMapData::empty(self.space.clone());
        };
        let mut points = vec![first];
        loop {
            let equalities = Self::affine_equations(&points);
            let Some(witness) = equalities.iter().find_map(|equality| {
                (!self.implies_visible_equality(equality))
                    .then(|| self.sample_outside_visible_equality(equality))
                    .flatten()
            }) else {
                let mut hull = BasicMapData::universe(self.space.clone());
                for equality in equalities {
                    hull.add_equality(IntVec::from_values(equality));
                }
                hull.normalize();
                return hull;
            };
            points.push(witness);
        }
    }

    pub(crate) fn simple_hull(&self) -> BasicMapData {
        if self.parts.is_empty() {
            return BasicMapData::empty(self.space.clone());
        }
        let mut hull = self.affine_hull();
        if self.parts.iter().any(|part| part.division_count() != 0) {
            return hull;
        }
        let mut candidates = Vec::<Vec<Integer>>::new();
        for part in &self.parts {
            for inequality in 0..part.inequality_count() {
                let row = part.inequalities().row(inequality);
                if !candidates.iter().any(|known| known == row)
                    && self.parts.iter().all(|part| part.implies_inequality(row))
                {
                    candidates.push(row.to_vec());
                }
            }
        }
        for inequality in candidates {
            hull.add_inequality(IntVec::from_values(inequality));
        }
        hull.remove_redundancies();
        hull
    }

    pub(crate) fn convex_hull_polyhedra(&self) -> Option<BasicMapData> {
        if !self.space.is_set() || self.parts.iter().any(|part| part.division_count() != 0) {
            return None;
        }
        if self.parts.is_empty() {
            return Some(BasicMapData::empty(self.space.clone()));
        }
        let dimensions = self.space.total_dim();
        let piece_count = self.parts.len();
        let copies = piece_count * dimensions;
        let auxiliary = copies + piece_count;
        let mut lifted =
            BasicMapData::universe(self.space.clone().add_dims(SpaceDim::Set, auxiliary));
        lifted.set_rational(true);
        let variables = dimensions + auxiliary;

        let mut weight_sum = vec![Integer::from(0); 1 + variables];
        weight_sum[0] = Integer::from(-1);
        for piece in 0..piece_count {
            weight_sum[1 + dimensions + copies + piece] = Integer::from(1);
        }
        lifted.add_equality(IntVec::from_values(weight_sum));

        for dimension in 0..dimensions {
            let mut sum = vec![Integer::from(0); 1 + variables];
            sum[1 + dimension] = Integer::from(1);
            for piece in 0..piece_count {
                sum[1 + dimensions + piece * dimensions + dimension] = Integer::from(-1);
            }
            lifted.add_equality(IntVec::from_values(sum));
        }

        for (piece, source) in self.parts.iter().enumerate() {
            let homogenize = |row: &[Integer]| {
                let mut result = vec![Integer::from(0); 1 + variables];
                for dimension in 0..dimensions {
                    result[1 + dimensions + piece * dimensions + dimension] =
                        row[1 + dimension].clone();
                }
                result[1 + dimensions + copies + piece] = row[0].clone();
                result
            };
            for equality in 0..source.equality_count() {
                lifted.add_equality(IntVec::from_values(homogenize(
                    source.equalities().row(equality),
                )));
            }
            for inequality in 0..source.inequality_count() {
                lifted.add_inequality(IntVec::from_values(homogenize(
                    source.inequalities().row(inequality),
                )));
            }
            let mut nonnegative = vec![Integer::from(0); 1 + variables];
            nonnegative[1 + dimensions + copies + piece] = Integer::from(1);
            lifted.add_inequality(IntVec::from_values(nonnegative));
        }

        lifted.project_out(SpaceDim::Set, self.space.dim(SpaceDim::Set), auxiliary);
        lifted.reset_space(self.space.clone());
        lifted.set_rational(false);
        lifted.remove_redundancies();
        Some(lifted)
    }
    pub(crate) fn coordinate_stride(&self, position: usize) -> (Integer, Integer) {
        assert!(position < self.space.total_dim());
        let Some(first) = self.sample() else {
            return (Integer::from(0), Integer::from(1));
        };
        let offset = first[position].clone();
        let mut stride = Integer::from(0);
        loop {
            if stride == 0 {
                let mut equality = vec![Integer::from(0); 1 + self.space.total_dim()];
                equality[0] = -offset.clone();
                equality[1 + position] = Integer::from(1);
                if self.implies_visible_equality(&equality) {
                    return (offset, stride);
                }
                let witness = self
                    .sample_outside_visible_equality(&equality)
                    .expect("non-constant coordinate has no witness");
                stride = (witness[position].clone() - &offset).abs();
                continue;
            }

            let existential_dim = if self.space.is_set() {
                SpaceDim::Set
            } else {
                SpaceDim::Out
            };
            let existential_position = self.space.dim(existential_dim);
            let mut congruence =
                BasicMapData::universe(self.space.clone().add_dims(existential_dim, 1));
            let mut equality = vec![Integer::from(0); 2 + self.space.total_dim()];
            equality[0] = -offset.clone();
            equality[1 + position] = Integer::from(1);
            equality[1 + self.space.total_dim()] = -stride.clone();
            congruence.add_equality(IntVec::from_values(equality));
            congruence.project_out(existential_dim, existential_position, 1);
            congruence.reset_space(self.space.clone());
            congruence.normalize();
            let congruence = Self::from_basic(congruence);
            if self.is_subset(&congruence) {
                return (offset, stride);
            }
            let witness = self
                .clone()
                .subtract(congruence)
                .sample()
                .expect("stride counterexample has no sample");
            stride.gcd_mut(&(witness[position].clone() - &offset).abs());
        }
    }

    /// Compute the lexicographic optimum in every fiber.
    ///
    /// This is the relational form of `isl_map_partial_lexopt_aligned`: a
    /// candidate is retained exactly when no point in the same parameter/input
    /// fiber has a lexicographically better selected tuple.  Constructing and
    /// projecting the paired relation keeps unbounded and parametric fibers
    /// exact instead of replacing them by a single global LP optimum.
    pub(crate) fn lex_extreme(
        self,
        positions: &[usize],
        fixed_count: usize,
        minimum: bool,
    ) -> Self {
        let total = self.space.total_dim();
        assert!(fixed_count <= total);
        assert!(
            positions
                .iter()
                .all(|&position| position >= fixed_count && position < total)
        );
        if self.parts.is_empty() || positions.is_empty() {
            return self;
        }

        // Base case of `isl_tab_basic_map_partial_lexopt`/`basic_map_partial_lexopt`
        // (`isl_tab_pip.c`, `isl_map_lexopt_templ.c`): without parameters or
        // input coordinates, lexicographic optimization is a sequence of exact
        // scalar ILPs.  Keeping this case direct also avoids introducing
        // projected existential variables only to complement them again.
        if fixed_count == 0 && self.parts.iter().all(|part| !part.flags().rational) {
            let mut result = self;
            for &position in positions {
                let mut optimum: Option<Integer> = None;
                for part in &result.parts {
                    let mut objective = vec![Integer::from(0); 1 + part.total_dimension()];
                    objective[1 + position] = Integer::from(1);
                    let candidate = if minimum {
                        minimize_integer(part, &objective)
                    } else {
                        maximize_integer(part, &objective)
                    };
                    match candidate {
                        IntegerLpResult::Empty => {}
                        IntegerLpResult::Unbounded => {
                            return Self::empty(result.space);
                        }
                        IntegerLpResult::Optimal { value, .. } => {
                            let better = optimum.as_ref().is_none_or(|current| {
                                if minimum {
                                    value < *current
                                } else {
                                    value > *current
                                }
                            });
                            if better {
                                optimum = Some(value);
                            }
                        }
                    }
                }
                let Some(optimum) = optimum else {
                    return Self::empty(result.space);
                };
                for part in &mut result.parts {
                    let mut equality = vec![Integer::from(0); 1 + part.total_dimension()];
                    equality[0] = -optimum.clone();
                    equality[1 + position] = Integer::from(1);
                    part.add_equality(IntVec::from_values(equality));
                }
                result.remove_empty_parts();
            }
            return result;
        }

        let varying = total - fixed_count;
        let lifted_space = Space::set(self.space.ctx(), 0, total + varying);
        let candidate = self
            .clone()
            .remap_visible(lifted_space.clone(), &(0..total).collect::<Vec<_>>());
        let mut competitor_map = (0..fixed_count).collect::<Vec<_>>();
        competitor_map.extend((fixed_count..total).map(|position| total + position - fixed_count));
        let paired = candidate.intersect(self.clone().remap_visible(lifted_space, &competitor_map));

        let mut dominated = Self::empty(self.space.clone());
        for (lex_position, &position) in positions.iter().enumerate() {
            let mut branch = paired.clone();
            for &equal_position in &positions[..lex_position] {
                let mut equality = vec![Integer::from(0); 1 + total + varying];
                equality[1 + equal_position] = Integer::from(1);
                equality[1 + total + equal_position - fixed_count] = Integer::from(-1);
                branch = branch.add_equality(equality);
            }
            let mut better = vec![Integer::from(0); 1 + total + varying];
            better[0] = Integer::from(-1);
            if minimum {
                better[1 + position] = Integer::from(1);
                better[1 + total + position - fixed_count] = Integer::from(-1);
            } else {
                better[1 + position] = Integer::from(-1);
                better[1 + total + position - fixed_count] = Integer::from(1);
            }
            let constrained = branch.add_inequality(better);
            branch = constrained
                .clone()
                .try_project_out_unit(SpaceDim::Set, total, varying)
                .unwrap_or_else(|| {
                    constrained
                        .project_out(SpaceDim::Set, total, varying)
                        .compute_divisions()
                })
                .reset_space(self.space.clone());
            dominated = dominated.union(branch);
        }
        self.subtract(dominated)
    }

    pub(crate) fn contains_visible(&self, point: &[Integer]) -> bool {
        assert_eq!(point.len(), self.space.total_dim());
        self.parts.iter().any(|part| {
            let mut fixed = part.clone();
            for (variable, value) in point.iter().enumerate() {
                let mut equality = vec![Integer::from(0); 1 + fixed.total_dimension()];
                equality[0] = -value.clone();
                equality[1 + variable] = Integer::from(1);
                fixed.add_equality(IntVec::from_values(equality));
            }
            !fixed.is_empty_exact()
        })
    }

    pub(crate) fn finite_points(&self) -> Option<Vec<Vec<Integer>>> {
        let dimensions = self.space.total_dim();
        let mut ranges = Vec::with_capacity(dimensions);
        for position in 0..dimensions {
            let mut objective = vec![Integer::from(0); 1 + dimensions];
            objective[1 + position] = Integer::from(1);
            let mut lower = None;
            let mut upper = None;
            for part in &self.parts {
                let mut part_objective = objective.clone();
                part_objective.resize(1 + part.total_dimension(), Integer::from(0));
                match minimize_integer(part, &part_objective) {
                    IntegerLpResult::Empty => {}
                    IntegerLpResult::Unbounded => return None,
                    IntegerLpResult::Optimal { value, .. } => {
                        if lower.as_ref().is_none_or(|current| value < *current) {
                            lower = Some(value);
                        }
                    }
                }
                match maximize_integer(part, &part_objective) {
                    IntegerLpResult::Empty => {}
                    IntegerLpResult::Unbounded => return None,
                    IntegerLpResult::Optimal { value, .. } => {
                        if upper.as_ref().is_none_or(|current| value > *current) {
                            upper = Some(value);
                        }
                    }
                }
            }
            let (Some(lower), Some(upper)) = (lower, upper) else {
                return Some(Vec::new());
            };
            ranges.push((lower, upper));
        }
        if dimensions == 0 {
            return Some((!self.is_empty()).then(Vec::new).into_iter().collect());
        }
        let mut point = ranges
            .iter()
            .map(|(lower, _)| lower.clone())
            .collect::<Vec<_>>();
        let mut points = Vec::new();
        loop {
            self.space.ctx().tick(1);
            if self.contains_visible(&point) {
                points.push(point.clone());
            }
            let mut position = dimensions;
            loop {
                if position == 0 {
                    return Some(points);
                }
                position -= 1;
                if point[position] < ranges[position].1 {
                    point[position] += 1;
                    for reset in position + 1..dimensions {
                        point[reset] = ranges[reset].0.clone();
                    }
                    break;
                }
            }
        }
    }

    pub(crate) fn count_points(&self) -> Integer {
        let dimensions = self.space.total_dim();
        let mut ranges = Vec::with_capacity(dimensions);
        for position in 0..dimensions {
            let mut objective = vec![Integer::from(0); 1 + dimensions];
            objective[1 + position] = Integer::from(1);
            let minimum = self.parts.iter().filter_map(|part| {
                let mut objective = objective.clone();
                objective.resize(1 + part.total_dimension(), Integer::from(0));
                match minimize_integer(part, &objective) {
                    IntegerLpResult::Empty => None,
                    IntegerLpResult::Unbounded => Some(Err(())),
                    IntegerLpResult::Optimal { value, .. } => Some(Ok(value)),
                }
            });
            let mut lower: Option<Integer> = None;
            for value in minimum {
                let Ok(value) = value else {
                    return Integer::from(0);
                };
                if lower.as_ref().is_none_or(|lower| value < *lower) {
                    lower = Some(value);
                }
            }
            let maximum = self.parts.iter().filter_map(|part| {
                let mut objective = objective.clone();
                objective.resize(1 + part.total_dimension(), Integer::from(0));
                match maximize_integer(part, &objective) {
                    IntegerLpResult::Empty => None,
                    IntegerLpResult::Unbounded => Some(Err(())),
                    IntegerLpResult::Optimal { value, .. } => Some(Ok(value)),
                }
            });
            let mut upper: Option<Integer> = None;
            for value in maximum {
                let Ok(value) = value else {
                    return Integer::from(0);
                };
                if upper.as_ref().is_none_or(|upper| value > *upper) {
                    upper = Some(value);
                }
            }
            let (Some(lower), Some(upper)) = (lower, upper) else {
                return Integer::from(0);
            };
            ranges.push((lower, upper));
        }
        if dimensions == 0 {
            return Integer::from(!self.is_empty());
        }
        let mut point = ranges
            .iter()
            .map(|(lower, _)| lower.clone())
            .collect::<Vec<_>>();
        let mut count = Integer::from(0);
        loop {
            self.space.ctx().tick(1);
            if self.contains_visible(&point) {
                count += 1;
            }
            let mut position = dimensions;
            loop {
                if position == 0 {
                    return count;
                }
                position -= 1;
                if point[position] < ranges[position].1 {
                    point[position] += 1;
                    for reset in position + 1..dimensions {
                        point[reset] = ranges[reset].0.clone();
                    }
                    break;
                }
            }
        }
    }

    pub(crate) fn optimize_integer_affine(
        &self,
        objective: &[Integer],
        minimum: bool,
    ) -> AffineOptimum {
        assert_eq!(
            objective.len(),
            1 + self.space.total_dim(),
            "affine objective does not match relation space"
        );
        let mut selected: Option<Integer> = None;
        for part in &self.parts {
            let mut objective = objective.to_vec();
            objective.resize(1 + part.total_dimension(), Integer::from(0));
            let result = if minimum {
                minimize_integer(part, &objective)
            } else {
                maximize_integer(part, &objective)
            };
            match result {
                IntegerLpResult::Empty => {}
                IntegerLpResult::Unbounded => return AffineOptimum::Unbounded,
                IntegerLpResult::Optimal { value, .. } => {
                    selected = Some(match selected {
                        None => value,
                        Some(current)
                            if (minimum && value < current) || (!minimum && value > current) =>
                        {
                            value
                        }
                        Some(current) => current,
                    });
                }
            }
        }
        match selected {
            Some(value) => AffineOptimum::Optimal(Rational::from(value)),
            None => AffineOptimum::Empty,
        }
    }
}

#[derive(Clone)]
struct Atom {
    equality: bool,
    expression: ParsedExpr,
}

fn comparison_clauses(op: CompareOp, left: ParsedExpr, right: ParsedExpr) -> Vec<Vec<Atom>> {
    if op == CompareOp::Ne {
        let mut result = comparison_clauses(CompareOp::Lt, left.clone(), right.clone());
        result.extend(comparison_clauses(CompareOp::Gt, left, right));
        return result;
    }
    let (equality, expression) = match op {
        CompareOp::Eq => (
            true,
            ParsedExpr::Sub(Box::new(left), Box::new(right)).simplify(),
        ),
        CompareOp::Le => (
            false,
            ParsedExpr::Sub(Box::new(right), Box::new(left)).simplify(),
        ),
        CompareOp::Lt => (
            false,
            ParsedExpr::Sub(
                Box::new(ParsedExpr::Sub(Box::new(right), Box::new(left))),
                Box::new(ParsedExpr::integer(1)),
            )
            .simplify(),
        ),
        CompareOp::Ge => (
            false,
            ParsedExpr::Sub(Box::new(left), Box::new(right)).simplify(),
        ),
        CompareOp::Gt => (
            false,
            ParsedExpr::Sub(
                Box::new(ParsedExpr::Sub(Box::new(left), Box::new(right))),
                Box::new(ParsedExpr::integer(1)),
            )
            .simplify(),
        ),
        CompareOp::Ne => unreachable!(),
    };
    vec![vec![Atom {
        equality,
        expression,
    }]]
}

fn resize_affine(values: &mut Vec<Integer>, variables: usize) {
    values.resize(1 + variables, Integer::from(0));
}

fn add_affine(mut left: Vec<Integer>, mut right: Vec<Integer>, subtract: bool) -> Vec<Integer> {
    let length = left.len().max(right.len());
    left.resize(length, Integer::from(0));
    right.resize(length, Integer::from(0));
    for (left, right) in left.iter_mut().zip(right) {
        if subtract {
            *left -= right;
        } else {
            *left += right;
        }
    }
    left
}

fn scale_affine(mut values: Vec<Integer>, factor: &Integer) -> Vec<Integer> {
    for value in &mut values {
        *value *= factor;
    }
    values
}

fn linearize(
    expression: &ParsedExpr,
    variables: &BTreeMap<String, usize>,
    map: &mut BasicMapData,
) -> Option<Vec<Integer>> {
    match expression {
        ParsedExpr::Const(value) => {
            let mut result = vec![Integer::from(0); 1 + map.total_dimension()];
            result[0] = value.clone();
            Some(result)
        }
        ParsedExpr::Var(name) => {
            let position = *variables.get(name)?;
            let mut result = vec![Integer::from(0); 1 + map.total_dimension()];
            result[1 + position] = Integer::from(1);
            Some(result)
        }
        ParsedExpr::Add(left, right) => Some(add_affine(
            linearize(left, variables, map)?,
            linearize(right, variables, map)?,
            false,
        )),
        ParsedExpr::Sub(left, right) => Some(add_affine(
            linearize(left, variables, map)?,
            linearize(right, variables, map)?,
            true,
        )),
        ParsedExpr::Neg(value) => Some(scale_affine(
            linearize(value, variables, map)?,
            &Integer::from(-1),
        )),
        ParsedExpr::Mul(left, right) => {
            if let ParsedExpr::Const(factor) = left.as_ref() {
                Some(scale_affine(linearize(right, variables, map)?, factor))
            } else if let ParsedExpr::Const(factor) = right.as_ref() {
                Some(scale_affine(linearize(left, variables, map)?, factor))
            } else {
                None
            }
        }
        ParsedExpr::FloorDiv(numerator, denominator) => {
            let ParsedExpr::Const(denominator) = denominator.as_ref() else {
                return None;
            };
            if denominator == &0 {
                return None;
            }
            let (numerator, denominator) = if denominator < &0 {
                (
                    ParsedExpr::Neg(Box::new(numerator.as_ref().clone())).simplify(),
                    -denominator.clone(),
                )
            } else {
                (numerator.as_ref().clone(), denominator.clone())
            };
            let mut affine = linearize(&numerator, variables, map)?;
            resize_affine(&mut affine, map.total_dimension());
            let mut definition = Vec::with_capacity(1 + affine.len());
            definition.push(denominator);
            definition.extend(affine);
            let division = map.add_division(IntVec::from_values(definition));
            let mut result = vec![Integer::from(0); 1 + map.total_dimension()];
            result[1 + map.space().total_dim() + division] = Integer::from(1);
            Some(result)
        }
        ParsedExpr::Mod(numerator, denominator) => {
            let ParsedExpr::Const(divisor) = denominator.as_ref() else {
                return None;
            };
            if divisor == &0 {
                return None;
            }
            let numerator_affine = linearize(numerator, variables, map)?;
            let quotient = linearize(
                &ParsedExpr::FloorDiv(
                    numerator.clone(),
                    Box::new(ParsedExpr::Const(divisor.clone())),
                ),
                variables,
                map,
            )?;
            Some(add_affine(
                numerator_affine,
                scale_affine(quotient, divisor),
                true,
            ))
        }
        ParsedExpr::ExactDiv(numerator, denominator) => {
            let ParsedExpr::Const(divisor) = denominator.as_ref() else {
                return None;
            };
            if divisor == &0 {
                return None;
            }
            let numerator = linearize(numerator, variables, map)?;
            let unknown = vec![Integer::from(0); 2 + map.total_dimension()];
            let division = map.add_division(IntVec::from_values(unknown));
            let mut quotient = vec![Integer::from(0); 1 + map.total_dimension()];
            quotient[1 + map.space().total_dim() + division] = Integer::from(1);
            let equality = add_affine(numerator, scale_affine(quotient.clone(), divisor), true);
            map.add_equality(IntVec::from_values(equality));
            Some(quotient)
        }
        ParsedExpr::Min(_) | ParsedExpr::Max(_) | ParsedExpr::Wildcard | ParsedExpr::NaN => None,
    }
}

impl RelationData {
    fn compile_atoms(space: Space, visible_names: &[String], atoms: Vec<Atom>) -> Option<Self> {
        let variables = visible_names
            .iter()
            .cloned()
            .enumerate()
            .map(|(position, name)| (name, position))
            .collect::<BTreeMap<_, _>>();
        if variables.len() != visible_names.len() {
            return None;
        }
        let mut basic = BasicMapData::universe(space);
        for atom in atoms {
            let mut row = linearize(&atom.expression, &variables, &mut basic)?;
            resize_affine(&mut row, basic.total_dimension());
            if atom.equality {
                basic.add_equality(IntVec::from_values(row));
            } else {
                basic.add_inequality(IntVec::from_values(row));
            }
        }
        basic.normalize();
        Some(Self::from_basic(basic))
    }

    fn compile_formula(
        space: Space,
        visible_names: &[String],
        formula: &ParsedFormula,
    ) -> Option<Self> {
        match formula {
            ParsedFormula::True => Some(Self::universe(space)),
            ParsedFormula::False => Some(Self::empty(space)),
            ParsedFormula::Compare(op, left, right) => {
                let mut result = Self::empty(space.clone());
                for atoms in comparison_clauses(*op, left.clone(), right.clone()) {
                    result =
                        result.union(Self::compile_atoms(space.clone(), visible_names, atoms)?);
                }
                Some(result)
            }
            ParsedFormula::And(values) => {
                let mut result = Self::universe(space.clone());
                for value in values {
                    result = result.intersect(Self::compile_formula(
                        space.clone(),
                        visible_names,
                        value,
                    )?);
                }
                Some(result)
            }
            ParsedFormula::Or(values) => {
                let mut result = Self::empty(space.clone());
                for value in values {
                    result =
                        result.union(Self::compile_formula(space.clone(), visible_names, value)?);
                }
                Some(result)
            }
            ParsedFormula::Not(value) => {
                Some(Self::compile_formula(space, visible_names, value)?.complement())
            }
            ParsedFormula::Exists(names, value) => {
                if names.iter().any(|name| visible_names.contains(name)) {
                    return None;
                }
                let existential_dim = if space.is_set() {
                    SpaceDim::Set
                } else {
                    SpaceDim::Out
                };
                let existential_position = space.dim(existential_dim);
                let mut names_with_existentials = visible_names.to_vec();
                names_with_existentials.extend(names.iter().cloned());
                let relation = Self::compile_formula(
                    space.clone().add_dims(existential_dim, names.len()),
                    &names_with_existentials,
                    value,
                )?;
                Some(
                    relation
                        .project_out(existential_dim, existential_position, names.len())
                        .reset_space(space),
                )
            }
        }
    }

    /// Compile context-free parser syntax once into native basic-map storage.
    ///
    /// `visible_names` follows coefficient order: parameters, then set
    /// dimensions or input and output dimensions.
    pub(crate) fn compile_parsed(
        space: Space,
        visible_names: &[String],
        formula: &ParsedFormula,
    ) -> Option<Self> {
        if visible_names.len() != space.total_dim() {
            return None;
        }
        Self::compile_formula(space, visible_names, formula)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Context;

    fn int_vec(values: &[i32]) -> IntVec {
        IntVec::from_values(values.iter().copied().map(Integer::from))
    }

    fn interval(context: &Context, lower: i32, upper: i32) -> RelationData {
        let mut part = BasicMapData::universe(Space::set(context, 0, 1));
        part.add_inequality(int_vec(&[-lower, 1]));
        part.add_inequality(int_vec(&[upper, -1]));
        RelationData::from_basic(part)
    }

    fn contains(relation: &RelationData, point: &[i32]) -> bool {
        relation.parts.iter().any(|part| {
            let mut fixed = part.clone();
            for (variable, value) in point.iter().copied().enumerate() {
                let mut equality = vec![Integer::from(0); 1 + fixed.total_dimension()];
                equality[0] = Integer::from(-value);
                equality[1 + variable] = Integer::from(1);
                fixed.add_equality(IntVec::from_values(equality));
            }
            !fixed.is_empty_exact()
        })
    }

    #[test]
    fn union_intersection_and_difference_are_exact() {
        let context = Context::new();
        let union = interval(&context, 0, 2).union(interval(&context, 4, 6));
        let clipped = union.clone().intersect(interval(&context, 1, 5));
        let difference = clipped.subtract(interval(&context, 2, 4));
        for value in -1..=7 {
            let expected = value == 1 || value == 5;
            assert_eq!(contains(&difference, &[value]), expected);
        }
    }

    #[test]
    fn subset_equality_disjointness_and_complement_use_integer_semantics() {
        let context = Context::new();
        let small = interval(&context, 1, 2);
        let large = interval(&context, 0, 3);
        assert!(small.is_subset(&large));
        assert!(!large.is_subset(&small));
        assert!(small.is_equal(&small.clone()));
        assert!(small.is_disjoint(&interval(&context, 4, 5)));
        let complement = small.complement();
        for value in -1..=4 {
            assert_eq!(contains(&complement, &[value]), !(1..=2).contains(&value));
        }
    }

    #[test]
    fn union_map_composition_distributes_over_parts() {
        let context = Context::new();
        let map_space = Space::map(&context, 0, 1, 1);
        let mut plus_one = BasicMapData::universe(map_space.clone());
        plus_one.add_equality(int_vec(&[-1, -1, 1]));
        let mut plus_two = BasicMapData::universe(map_space.clone());
        plus_two.add_equality(int_vec(&[-2, -1, 1]));
        let alternatives =
            RelationData::from_basic(plus_one).union(RelationData::from_basic(plus_two));
        let mut double = BasicMapData::universe(map_space);
        double.add_equality(int_vec(&[0, -2, 1]));
        let composed = alternatives.apply_range(RelationData::from_basic(double));
        assert!(contains(&composed, &[3, 8]));
        assert!(contains(&composed, &[3, 10]));
        assert!(!contains(&composed, &[3, 9]));
    }

    #[test]
    fn formula_compiler_handles_disjunction_strict_bounds_and_floors() {
        let context = Context::new();
        let variable = ParsedExpr::var("s0");
        let interval = ParsedFormula::And(vec![
            ParsedFormula::Compare(CompareOp::Ge, variable.clone(), ParsedExpr::integer(0)),
            ParsedFormula::Compare(CompareOp::Lt, variable.clone(), ParsedExpr::integer(3)),
        ]);
        let floor = ParsedFormula::Compare(
            CompareOp::Eq,
            ParsedExpr::FloorDiv(Box::new(variable), Box::new(ParsedExpr::integer(2))),
            ParsedExpr::integer(3),
        );
        let formula = ParsedFormula::Or(vec![interval, floor]);
        let relation = RelationData::compile_parsed(
            Space::set(&context, 0, 1),
            &[String::from("s0")],
            &formula,
        )
        .expect("supported Presburger formula");
        for value in -1..=8 {
            assert_eq!(
                contains(&relation, &[value]),
                (0..3).contains(&value) || (6..8).contains(&value),
                "membership mismatch at {value}: {relation:#?}"
            );
        }
    }

    #[test]
    fn formula_compiler_preserves_existential_congruences() {
        let context = Context::new();
        let formula = ParsedFormula::Exists(
            vec![String::from("e")],
            Box::new(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var("s0"),
                ParsedExpr::Mul(
                    Box::new(ParsedExpr::integer(2)),
                    Box::new(ParsedExpr::var("e")),
                ),
            )),
        );
        let relation = RelationData::compile_parsed(
            Space::set(&context, 0, 1),
            &[String::from("s0")],
            &formula,
        )
        .expect("supported existential Presburger formula");
        for value in -4..=4 {
            assert_eq!(contains(&relation, &[value]), value % 2 == 0);
        }

        let odd = RelationData::compile_parsed(
            Space::set(&context, 0, 1),
            &[String::from("s0")],
            &ParsedFormula::Not(Box::new(formula)),
        )
        .expect("complemented existential Presburger formula");
        for value in -4..=4 {
            assert_eq!(contains(&odd, &[value]), value % 2 != 0);
        }
    }

    #[test]
    fn coalescing_merges_adjacent_but_not_gapped_integer_intervals() {
        let context = Context::new();
        let adjacent = interval(&context, 0, 2).union(interval(&context, 3, 5));
        let coalesced = adjacent.clone().coalesce();
        assert_eq!(coalesced.parts().len(), 1);
        assert!(coalesced.is_equal(&adjacent));

        let gapped = interval(&context, 0, 2).union(interval(&context, 4, 5));
        let coalesced = gapped.clone().coalesce();
        assert_eq!(coalesced.parts().len(), 2);
        assert!(coalesced.is_equal(&gapped));
    }

    fn point2(context: &Context, x: i32, y: i32) -> RelationData {
        let mut point = BasicMapData::universe(Space::set(context, 0, 2));
        point.add_equality(int_vec(&[-x, 1, 0]));
        point.add_equality(int_vec(&[-y, 0, 1]));
        RelationData::from_basic(point)
    }

    #[test]
    fn affine_hull_finds_equations_not_present_in_input_parts() {
        let context = Context::new();
        let diagonal = point2(&context, 0, 0).union(point2(&context, 1, 1));
        let hull = RelationData::from_basic(diagonal.affine_hull());
        assert!(contains(&hull, &[3, 3]));
        assert!(contains(&hull, &[-2, -2]));
        assert!(!contains(&hull, &[0, 1]));

        let plane = diagonal.union(point2(&context, 0, 1));
        let hull = RelationData::from_basic(plane.affine_hull());
        assert!(contains(&hull, &[7, -4]));
    }

    #[test]
    fn simple_hull_keeps_every_shared_facet() {
        let context = Context::new();
        let union = interval(&context, 0, 2).union(interval(&context, 4, 5));
        let hull = RelationData::from_basic(union.simple_hull());
        for value in -1..=6 {
            assert_eq!(contains(&hull, &[value]), (0..=5).contains(&value));
        }
    }

    #[test]
    fn lifted_point_hull_handles_arbitrary_dimension() {
        let context = Context::new();
        let space = Space::set(&context, 0, 3);
        let points: Vec<Vec<Integer>> = vec![
            vec![0.into(), 0.into(), 0.into()],
            vec![1.into(), 0.into(), 0.into()],
            vec![0.into(), 1.into(), 0.into()],
            vec![0.into(), 0.into(), 1.into()],
        ];
        let relation = points
            .iter()
            .fold(RelationData::empty(space.clone()), |relation, point| {
                let mut basic = BasicMapData::universe(space.clone());
                for (position, value) in point.iter().enumerate() {
                    let mut equality = vec![Integer::from(0); 4];
                    equality[0] = -value.clone();
                    equality[1 + position] = Integer::from(1);
                    basic.add_equality(IntVec::from_values(equality));
                }
                relation.union(RelationData::from_basic(basic))
            });
        let hull =
            RelationData::from_basic(relation.convex_hull_polyhedra().expect("finite point hull"));
        assert!(contains(&hull, &[0, 0, 0]));
        assert!(contains(&hull, &[1, 0, 0]));
        assert!(!contains(&hull, &[1, 1, 0]));
        assert!(!contains(&hull, &[-1, 0, 0]));
    }

    #[test]
    fn stride_search_handles_infinite_congruence_classes() {
        let context = Context::new();
        let formula = ParsedFormula::Exists(
            vec![String::from("half")],
            Box::new(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var("s0"),
                ParsedExpr::Add(
                    Box::new(ParsedExpr::integer(1)),
                    Box::new(ParsedExpr::Mul(
                        Box::new(ParsedExpr::integer(2)),
                        Box::new(ParsedExpr::var("half")),
                    )),
                ),
            )),
        );
        let odd = RelationData::compile_parsed(
            Space::set(&context, 0, 1),
            &[String::from("s0")],
            &formula,
        )
        .expect("odd congruence");
        let (offset, stride) = odd.coordinate_stride(0);
        assert_eq!(stride, 2);
        assert_eq!(offset.mod_u(2), 1);

        let fixed = point2(&context, 7, -3);
        assert_eq!(fixed.coordinate_stride(0), (7.into(), 0.into()));
    }

    #[test]
    fn lifted_polyhedral_hull_combines_unbounded_recession_cones() {
        let context = Context::new();
        let space = Space::set(&context, 0, 2);
        let mut x_ray = BasicMapData::universe(space.clone());
        x_ray.add_equality(int_vec(&[0, 0, 1]));
        x_ray.add_inequality(int_vec(&[0, 1, 0]));
        let mut y_ray = BasicMapData::universe(space);
        y_ray.add_equality(int_vec(&[0, 1, 0]));
        y_ray.add_inequality(int_vec(&[0, 0, 1]));
        let rays = RelationData::from_basic(x_ray).union(RelationData::from_basic(y_ray));
        let hull = RelationData::from_basic(rays.convex_hull_polyhedra().expect("polyhedral hull"));
        assert!(contains(&hull, &[3, 4]));
        assert!(contains(&hull, &[0, 0]));
        assert!(!contains(&hull, &[-1, 2]));
        assert!(!contains(&hull, &[2, -1]));
    }

    #[test]
    fn lexicographic_optimization_handles_unbounded_sets() {
        let context = Context::new();
        let mut wedge = BasicMapData::universe(Space::set(&context, 0, 2));
        wedge.add_inequality(int_vec(&[0, 1, 0]));
        wedge.add_inequality(int_vec(&[0, -1, 1]));
        let minimum = RelationData::from_basic(wedge).lex_extreme(&[0, 1], 0, true);
        assert!(contains(&minimum, &[0, 0]));
        assert!(!contains(&minimum, &[0, 1]));

        let mut line = BasicMapData::universe(Space::set(&context, 0, 1));
        line.add_inequality(int_vec(&[0, 1]));
        let maximum = RelationData::from_basic(line).lex_extreme(&[0], 0, false);
        assert!(maximum.is_empty());
    }
}
