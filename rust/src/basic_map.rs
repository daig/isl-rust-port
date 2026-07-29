use crate::int::{
    IntMatrix, IntVec, eliminate_seq, first_non_zero, gcd_slice, last_non_zero, merge_div_matrices,
    negate_seq, normalize_seq,
};
use crate::sample::integer_sample;
use crate::tableau::{RationalLpResult, Tableau};
use crate::{LocalSpace, Space, SpaceDim};
use rug::Integer;
use rug::ops::DivRounding;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct BasicMapFlags {
    pub(crate) final_: bool,
    pub(crate) empty: bool,
    pub(crate) no_implicit: bool,
    pub(crate) no_redundant: bool,
    pub(crate) rational: bool,
    pub(crate) sorted: bool,
    pub(crate) normalized_divs: bool,
    pub(crate) all_equalities: bool,
    pub(crate) reduced_coefficients: bool,
}

/// Native representation of an isl basic map/basic set.
///
/// Equality and inequality rows have layout
/// `[constant, params, inputs, outputs, divs]`.  A row denotes `= 0` or
/// `>= 0`, respectively.  Division rows have layout
/// `[denominator, constant, params, inputs, outputs, divs]` and denote
/// `d = floor((constant + coefficients * variables) / denominator)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BasicMapData {
    space: Space,
    equalities: IntMatrix,
    inequalities: IntMatrix,
    divisions: IntMatrix,
    sample: Option<IntVec>,
    flags: BasicMapFlags,
}

impl BasicMapData {
    pub(crate) fn universe(space: Space) -> Self {
        let base = space.total_dim();
        Self {
            space,
            equalities: IntMatrix::zero(0, 1 + base),
            inequalities: IntMatrix::zero(0, 1 + base),
            divisions: IntMatrix::zero(0, 2 + base),
            sample: None,
            flags: BasicMapFlags::default(),
        }
    }

    pub(crate) fn empty(space: Space) -> Self {
        let mut result = Self::universe(space);
        result.set_empty();
        result
    }

    pub(crate) fn from_local_space(local_space: LocalSpace) -> Self {
        let space = local_space.space().clone();
        let divisions = local_space.div_matrix().clone();
        let total = space.total_dim() + divisions.rows();
        let mut result = Self {
            space,
            equalities: IntMatrix::zero(0, 1 + total),
            inequalities: IntMatrix::zero(0, 1 + total),
            divisions,
            sample: None,
            flags: BasicMapFlags::default(),
        };
        for division in 0..result.division_count() {
            if !result.division_is_marked_unknown(division) {
                result.add_division_constraints(division);
            }
        }
        result
    }

    pub(crate) fn space(&self) -> &Space {
        &self.space
    }

    pub(crate) fn reset_space(&mut self, space: Space) {
        self.space.ctx().assert_same(space.ctx());
        assert_eq!(
            self.space.total_dim(),
            space.total_dim(),
            "replacement space has incompatible dimensions"
        );
        self.space = space;
        self.assert_invariants();
    }

    pub(crate) fn remap_visible(self, space: Space, visible_map: &[usize]) -> Self {
        self.space.ctx().assert_same(space.ctx());
        assert_eq!(
            visible_map.len(),
            self.space.total_dim(),
            "visible remapping has incompatible source dimensions"
        );
        let target_base = space.total_dim();
        assert!(
            visible_map.iter().all(|&target| target < target_base),
            "visible remapping target is out of bounds"
        );
        if self.flags.empty {
            let mut empty = Self::empty(space);
            empty.flags.rational = self.flags.rational;
            return empty;
        }
        let divisions = self.division_count();
        let target_variables = target_base + divisions;
        let mut variable_map = visible_map.to_vec();
        variable_map.extend((0..divisions).map(|division| target_base + division));
        let remap_rows = |matrix: &IntMatrix| {
            if matrix.rows() == 0 {
                IntMatrix::zero(0, 1 + target_variables)
            } else {
                IntMatrix::from_rows((0..matrix.rows()).map(|row| {
                    Self::remap_constraint(matrix.row(row), &variable_map, target_variables)
                }))
            }
        };
        let mut remapped_divisions = IntMatrix::zero(divisions, 2 + target_variables);
        for division in 0..divisions {
            let source = self.divisions.row(division);
            remapped_divisions[(division, 0)] = source[0].clone();
            remapped_divisions[(division, 1)] = source[1].clone();
            for (source_variable, &target) in variable_map.iter().enumerate() {
                remapped_divisions[(division, 2 + target)] += &source[2 + source_variable];
            }
        }
        let equalities = remap_rows(&self.equalities);
        let inequalities = remap_rows(&self.inequalities);
        let mut result = Self {
            space,
            equalities,
            inequalities,
            divisions: remapped_divisions,
            sample: None,
            flags: BasicMapFlags {
                rational: self.flags.rational,
                ..BasicMapFlags::default()
            },
        };
        result.normalize();
        result
    }

    pub(crate) fn flags(&self) -> BasicMapFlags {
        self.flags
    }

    pub(crate) fn equalities(&self) -> &IntMatrix {
        &self.equalities
    }

    pub(crate) fn inequalities(&self) -> &IntMatrix {
        &self.inequalities
    }

    pub(crate) fn divisions(&self) -> &IntMatrix {
        &self.divisions
    }

    pub(crate) fn equality_count(&self) -> usize {
        self.equalities.rows()
    }

    pub(crate) fn inequality_count(&self) -> usize {
        self.inequalities.rows()
    }

    pub(crate) fn remove_equality(&mut self, position: usize) {
        assert!(
            position < self.equality_count(),
            "equality position is out of bounds"
        );
        self.equalities.drop_rows(position, 1);
        self.invalidate_after_change();
    }

    pub(crate) fn remove_inequality(&mut self, position: usize) {
        assert!(
            position < self.inequality_count(),
            "inequality position is out of bounds"
        );
        self.inequalities.drop_rows(position, 1);
        self.invalidate_after_change();
    }

    /// Substitute one affine equality into every stored row using a
    /// positive scaling factor.  This is the integer row operation used by
    /// the gist path after extracting equalities that hold throughout the
    /// context.  `equality` has the constraint layout
    /// `[constant, visible coefficients...]` and must not involve locals.
    pub(crate) fn gist_substitute_equality(&mut self, equality: &[Integer]) -> bool {
        let visible = self.space.total_dim();
        assert_eq!(
            equality.len(),
            1 + visible,
            "gist equality has incompatible dimensions"
        );
        let Some(pivot) = (0..visible).find(|&position| equality[1 + position] != 0) else {
            return false;
        };
        let pivot_coefficient = equality[1 + pivot].clone();
        let factor = pivot_coefficient.clone().abs();
        let positive = pivot_coefficient > 0;

        for matrix in [&mut self.equalities, &mut self.inequalities] {
            for row_index in 0..matrix.rows() {
                let coefficient = matrix.row(row_index)[1 + pivot].clone();
                if coefficient == 0 {
                    continue;
                }
                let row = matrix.row_mut(row_index);
                for column in 0..row.len() {
                    row[column] *= &factor;
                    if column < equality.len() {
                        if positive {
                            row[column] -= &coefficient * &equality[column];
                        } else {
                            row[column] += &coefficient * &equality[column];
                        }
                    }
                }
            }
        }

        for row_index in 0..self.divisions.rows() {
            let coefficient = self.divisions.row(row_index)[2 + pivot].clone();
            if coefficient == 0 {
                continue;
            }
            let row = self.divisions.row_mut(row_index);
            row[0] *= &factor;
            for column in 1..row.len() {
                row[column] *= &factor;
                let equality_column = column - 1;
                if equality_column < equality.len() {
                    if positive {
                        row[column] -= &coefficient * &equality[equality_column];
                    } else {
                        row[column] += &coefficient * &equality[equality_column];
                    }
                }
            }
        }

        self.invalidate_after_change();
        self.normalize();
        true
    }

    pub(crate) fn division_count(&self) -> usize {
        self.divisions.rows()
    }

    pub(crate) fn total_dimension(&self) -> usize {
        self.space.total_dim() + self.division_count()
    }

    fn assert_invariants(&self) {
        let total = self.total_dimension();
        debug_assert_eq!(self.equalities.columns(), 1 + total);
        debug_assert_eq!(self.inequalities.columns(), 1 + total);
        debug_assert_eq!(self.divisions.columns(), 2 + total);
    }

    pub(crate) fn local_space(&self) -> LocalSpace {
        LocalSpace::from_divs(self.space.clone(), self.divisions.clone())
    }

    /// Homogeneous recession cone with the first `fixed_visible` coordinates
    /// held at zero.  Parameters are fixed when testing fiber unboundedness.
    pub(crate) fn recession_cone(&self, fixed_visible: usize) -> Self {
        assert!(fixed_visible <= self.space.total_dim());
        let mut cone = self.clone();
        for row in 0..cone.equalities.rows() {
            cone.equalities[(row, 0)] = Integer::from(0);
        }
        for row in 0..cone.inequalities.rows() {
            cone.inequalities[(row, 0)] = Integer::from(0);
        }
        for row in 0..cone.divisions.rows() {
            cone.divisions[(row, 1)] = Integer::from(0);
        }
        for position in 0..fixed_visible {
            let mut equality = vec![Integer::from(0); 1 + cone.total_dimension()];
            equality[1 + position] = Integer::from(1);
            cone.add_equality(IntVec::from_values(equality));
        }
        cone.flags.empty = false;
        cone.flags.no_redundant = false;
        cone.flags.normalized_divs = false;
        cone
    }
    fn expand_constraint_matrix(
        matrix: &IntMatrix,
        base: usize,
        expansion: &[usize],
        expanded_divisions: usize,
    ) -> IntMatrix {
        let columns = 1 + base + expanded_divisions;
        if matrix.rows() == 0 {
            return IntMatrix::zero(0, columns);
        }
        IntMatrix::from_rows((0..matrix.rows()).map(|row| {
            let mut expanded = vec![Integer::from(0); columns];
            expanded[..1 + base].clone_from_slice(&matrix.row(row)[..1 + base]);
            for (division, &target) in expansion.iter().enumerate() {
                expanded[1 + base + target] += &matrix[(row, 1 + base + division)];
            }
            expanded
        }))
    }

    pub(crate) fn intersect(mut self, mut other: Self) -> Self {
        self.space.ctx().assert_same(other.space.ctx());
        assert_eq!(self.space, other.space, "basic map spaces do not match");
        assert_eq!(
            self.flags.rational, other.flags.rational,
            "rational and integer basic maps cannot be intersected"
        );
        if self.flags.empty {
            return self;
        }
        if other.flags.empty {
            return other;
        }
        self.order_divisions();
        other.order_divisions();
        let base = self.space.total_dim();
        let (divisions, left_expansion, right_expansion) =
            merge_div_matrices(&self.divisions, &other.divisions);
        let division_count = divisions.rows();
        let left_equalities =
            Self::expand_constraint_matrix(&self.equalities, base, &left_expansion, division_count);
        let right_equalities = Self::expand_constraint_matrix(
            &other.equalities,
            base,
            &right_expansion,
            division_count,
        );
        let left_inequalities = Self::expand_constraint_matrix(
            &self.inequalities,
            base,
            &left_expansion,
            division_count,
        );
        let right_inequalities = Self::expand_constraint_matrix(
            &other.inequalities,
            base,
            &right_expansion,
            division_count,
        );
        let mut result = Self {
            space: self.space,
            equalities: left_equalities.concatenate_rows(&right_equalities),
            inequalities: left_inequalities.concatenate_rows(&right_inequalities),
            divisions,
            sample: None,
            flags: BasicMapFlags {
                rational: self.flags.rational,
                ..BasicMapFlags::default()
            },
        };
        result.normalize();
        result
    }

    pub(crate) fn is_empty_exact(&self) -> bool {
        if self.flags.empty {
            return true;
        }
        if self.flags.rational {
            Tableau::from_basic_map(self).is_empty()
        } else {
            integer_sample(self).is_none()
        }
    }

    pub(crate) fn known_division_inequalities(&self) -> Vec<Vec<Integer>> {
        let total = self.total_dimension();
        let base = self.space.total_dim();
        let mut constraints = Vec::with_capacity(2 * self.division_count());
        for division in 0..self.division_count() {
            let definition = self.divisions.row(division);
            let denominator = &definition[0];
            if denominator == &0 {
                continue;
            }
            assert!(
                denominator > &0,
                "local division denominator must be positive"
            );
            let mut lower = definition[1..2 + total].to_vec();
            lower[1 + base + division] -= denominator;
            let mut upper = lower.iter().map(|value| -value.clone()).collect::<Vec<_>>();
            upper[0] += denominator.clone() - 1;
            constraints.push(lower);
            constraints.push(upper);
        }
        constraints
    }

    fn definition_domain(&self) -> Self {
        let mut domain = Self::from_local_space(self.local_space());
        domain.set_rational(self.flags.rational);
        domain
    }

    fn inequality_piece(&self, inequality: Vec<Integer>) -> Self {
        let mut piece = self.definition_domain();
        piece.add_inequality(IntVec::from_values(inequality));
        piece
    }

    fn constraint_inequalities(&self) -> Vec<Vec<Integer>> {
        let mut constraints =
            Vec::with_capacity(2 * self.equality_count() + self.inequality_count());
        for equality in 0..self.equality_count() {
            let row = self.equalities.row(equality).to_vec();
            constraints.push(row.clone());
            constraints.push(row.into_iter().map(|value| -value).collect());
        }
        constraints
            .extend((0..self.inequality_count()).map(|row| self.inequalities.row(row).to_vec()));
        constraints
    }

    /// Subtract a basic map with known local divisions, returning a disjoint
    /// union of basic maps.
    pub(crate) fn subtract_known(self, other: &Self) -> Vec<Self> {
        assert_eq!(self.space, other.space, "basic map spaces do not match");
        if self.is_empty_exact() {
            return Vec::new();
        }
        let mut other = other.clone();
        other.normalize();
        assert!(
            other.divisions_known(),
            "subtraction requires explicit local division expressions"
        );

        let mut prefix = self.intersect(other.definition_domain());
        if prefix.is_empty_exact() {
            return Vec::new();
        }
        let mut difference = Vec::new();
        for constraint in other.constraint_inequalities() {
            let mut opposite = constraint
                .iter()
                .map(|value| -value.clone())
                .collect::<Vec<_>>();
            opposite[0] -= 1;
            let branch = prefix.clone().intersect(other.inequality_piece(opposite));
            if !branch.is_empty_exact() {
                difference.push(branch);
            }
            prefix = prefix.intersect(other.inequality_piece(constraint));
            if prefix.is_empty_exact() {
                break;
            }
        }
        difference
    }
    fn remap_constraint(
        row: &[Integer],
        variable_map: &[usize],
        target_variables: usize,
    ) -> Vec<Integer> {
        let mut remapped = vec![Integer::from(0); 1 + target_variables];
        remapped[0] = row[0].clone();
        for (source, &target) in variable_map.iter().enumerate() {
            remapped[1 + target] += &row[1 + source];
        }
        remapped
    }

    fn combine_remapped(
        left: &Self,
        right: &Self,
        space: Space,
        left_map: &[usize],
        right_map: &[usize],
        target_divisions: usize,
    ) -> Self {
        let target_base = space.total_dim();
        let target_variables = target_base + target_divisions;
        assert_eq!(left_map.len(), left.total_dimension());
        assert_eq!(right_map.len(), right.total_dimension());
        assert!(
            left_map
                .iter()
                .chain(right_map)
                .all(|&target| { target < target_variables })
        );
        let equalities = (0..left.equality_count())
            .map(|row| Self::remap_constraint(left.equalities.row(row), left_map, target_variables))
            .chain((0..right.equality_count()).map(|row| {
                Self::remap_constraint(right.equalities.row(row), right_map, target_variables)
            }))
            .collect::<Vec<_>>();
        let inequalities = (0..left.inequality_count())
            .map(|row| {
                Self::remap_constraint(left.inequalities.row(row), left_map, target_variables)
            })
            .chain((0..right.inequality_count()).map(|row| {
                Self::remap_constraint(right.inequalities.row(row), right_map, target_variables)
            }))
            .collect::<Vec<_>>();
        let mut divisions = IntMatrix::zero(target_divisions, 2 + target_variables);
        for (source, map) in [(left, left_map), (right, right_map)] {
            let source_base = source.space.total_dim();
            for division in 0..source.division_count() {
                let target_variable = map[source_base + division];
                assert!(
                    target_variable >= target_base,
                    "source division mapped to a visible variable"
                );
                let target_division = target_variable - target_base;
                let source_row = source.divisions.row(division);
                divisions[(target_division, 0)] = source_row[0].clone();
                divisions[(target_division, 1)] = source_row[1].clone();
                for (source_variable, &target) in map.iter().enumerate() {
                    divisions[(target_division, 2 + target)] += &source_row[2 + source_variable];
                }
            }
        }
        let mut result = Self {
            space,
            equalities: if equalities.is_empty() {
                IntMatrix::zero(0, 1 + target_variables)
            } else {
                IntMatrix::from_rows(equalities)
            },
            inequalities: if inequalities.is_empty() {
                IntMatrix::zero(0, 1 + target_variables)
            } else {
                IntMatrix::from_rows(inequalities)
            },
            divisions,
            sample: None,
            flags: BasicMapFlags {
                rational: left.flags.rational,
                ..BasicMapFlags::default()
            },
        };
        assert_eq!(
            left.flags.rational, right.flags.rational,
            "rational and integer relations cannot be combined"
        );
        result.normalize();
        result
    }

    pub(crate) fn reverse(mut self) -> Self {
        assert!(self.space.is_map(), "reverse requires a map space");
        let params = self.space.dim(SpaceDim::Param);
        let inputs = self.space.dim(SpaceDim::In);
        let outputs = self.space.dim(SpaceDim::Out);
        let mut order = (0..params).collect::<Vec<_>>();
        order.extend(params + inputs..params + inputs + outputs);
        order.extend(params..params + inputs);
        self.reorder_base_variables(&order);
        self.space = self.space.reverse();
        self
    }

    pub(crate) fn domain(mut self) -> Self {
        assert!(self.space.is_map(), "domain requires a map space");
        let domain_space = self.space.domain();
        let outputs = self.space.dim(SpaceDim::Out);
        if !self.try_project_out_unit(SpaceDim::Out, 0, outputs) {
            self.project_out(SpaceDim::Out, 0, outputs);
        }
        self.space = domain_space;
        self.assert_invariants();
        self
    }

    pub(crate) fn range(mut self) -> Self {
        assert!(self.space.is_map(), "range requires a map space");
        let range_space = self.space.range();
        let inputs = self.space.dim(SpaceDim::In);
        if !self.try_project_out_unit(SpaceDim::In, 0, inputs) {
            self.project_out(SpaceDim::In, 0, inputs);
        }
        self.space = range_space;
        self.assert_invariants();
        self
    }

    pub(crate) fn apply_range(self, other: Self) -> Self {
        assert!(self.space.is_map() && other.space.is_map());
        let target_space = self.space.clone().join(other.space.clone());
        let params = self.space.dim(SpaceDim::Param);
        let inputs = self.space.dim(SpaceDim::In);
        let middle = self.space.dim(SpaceDim::Out);
        let outputs = other.space.dim(SpaceDim::Out);
        assert_eq!(middle, other.space.dim(SpaceDim::In));

        // `isl_basic_map_apply_range` forms the conjunction over the shared
        // tuple and then existentially projects that tuple.  Keep the shared
        // variables visible until after conjunction so unit pivots can be
        // eliminated directly instead of becoming opaque unknown divisions.
        let lifted_space = Space::map(self.space.ctx(), params, inputs, middle + outputs);
        let lifted_base = lifted_space.total_dim();
        let target_divisions = self.division_count() + other.division_count();

        let mut left_map = Vec::with_capacity(self.total_dimension());
        left_map.extend(0..params);
        left_map.extend(params..params + inputs);
        left_map.extend(params + inputs..params + inputs + middle);
        left_map.extend(lifted_base..lifted_base + self.division_count());

        let mut right_map = Vec::with_capacity(other.total_dimension());
        right_map.extend(0..params);
        right_map.extend(params + inputs..params + inputs + middle);
        right_map.extend(params + inputs + middle..params + inputs + middle + outputs);
        right_map.extend(lifted_base + self.division_count()..lifted_base + target_divisions);
        let mut result = Self::combine_remapped(
            &self,
            &other,
            lifted_space,
            &left_map,
            &right_map,
            target_divisions,
        );
        if !result.try_project_out_unit(SpaceDim::Out, 0, middle) {
            result.project_out(SpaceDim::Out, 0, middle);
        }
        result.reset_space(target_space);
        result
    }

    pub(crate) fn product(self, other: Self) -> Self {
        let target_space = self.space.clone().product(other.space.clone());
        let params = self.space.dim(SpaceDim::Param);
        let left_base = self.space.total_dim();
        let right_base = other.space.total_dim();
        let target_base = target_space.total_dim();
        let target_divisions = self.division_count() + other.division_count();
        let mut left_map = Vec::with_capacity(self.total_dimension());
        let mut right_map = Vec::with_capacity(other.total_dimension());
        left_map.extend(0..params);
        right_map.extend(0..params);
        if self.space.is_set() {
            let left_set = self.space.dim(SpaceDim::Set);
            let right_set = other.space.dim(SpaceDim::Set);
            left_map.extend(params..params + left_set);
            right_map.extend(params + left_set..params + left_set + right_set);
        } else {
            let left_in = self.space.dim(SpaceDim::In);
            let left_out = self.space.dim(SpaceDim::Out);
            let right_in = other.space.dim(SpaceDim::In);
            let right_out = other.space.dim(SpaceDim::Out);
            left_map.extend(params..params + left_in);
            left_map.extend(params + left_in + right_in..params + left_in + right_in + left_out);
            right_map.extend(params + left_in..params + left_in + right_in);
            right_map.extend(
                params + left_in + right_in + left_out
                    ..params + left_in + right_in + left_out + right_out,
            );
        }
        left_map.extend(target_base..target_base + self.division_count());
        right_map.extend(target_base + self.division_count()..target_base + target_divisions);
        debug_assert_eq!(left_map.len(), left_base + self.division_count());
        debug_assert_eq!(right_map.len(), right_base + other.division_count());
        Self::combine_remapped(
            &self,
            &other,
            target_space,
            &left_map,
            &right_map,
            target_divisions,
        )
    }

    pub(crate) fn set_rational(&mut self, rational: bool) {
        self.flags.rational = rational;
        self.invalidate_after_change();
    }

    pub(crate) fn add_equality(&mut self, equality: IntVec) -> usize {
        assert_eq!(
            equality.len(),
            1 + self.total_dimension(),
            "equality has incompatible dimensions"
        );
        let row = self.equalities.rows();
        self.equalities.insert_zero_rows(row, 1);
        self.equalities
            .row_mut(row)
            .clone_from_slice(equality.as_slice());
        self.invalidate_after_change();
        row
    }

    pub(crate) fn add_inequality(&mut self, inequality: IntVec) -> usize {
        assert_eq!(
            inequality.len(),
            1 + self.total_dimension(),
            "inequality has incompatible dimensions"
        );
        let row = self.inequalities.rows();
        self.inequalities.insert_zero_rows(row, 1);
        self.inequalities
            .row_mut(row)
            .clone_from_slice(inequality.as_slice());
        self.invalidate_after_change();
        row
    }

    pub(crate) fn add_unknown_division(&mut self) -> usize {
        let division = self.division_count();
        let base = self.space.total_dim();
        self.equalities.insert_zero_columns(1 + base + division, 1);
        self.inequalities
            .insert_zero_columns(1 + base + division, 1);
        self.divisions.insert_zero_columns(2 + base + division, 1);
        self.divisions.insert_zero_rows(division, 1);
        self.invalidate_after_change();
        self.assert_invariants();
        division
    }

    pub(crate) fn add_division(&mut self, definition: IntVec) -> usize {
        assert_eq!(
            definition.len(),
            2 + self.total_dimension(),
            "division definition has incompatible dimensions"
        );
        let old_columns = self.divisions.columns();
        let division = self.add_unknown_division();
        for column in 0..old_columns {
            self.divisions[(division, column)] = definition[column].clone();
        }
        division
    }

    pub(crate) fn add_division_with_constraints(&mut self, definition: IntVec) -> usize {
        let division = self.add_division(definition);
        if !self.division_is_marked_unknown(division) {
            self.add_division_constraints(division);
        }
        division
    }

    pub(crate) fn division_is_marked_unknown(&self, division: usize) -> bool {
        assert!(
            division < self.division_count(),
            "division position is out of bounds"
        );
        self.divisions[(division, 0)] == 0
    }
    pub(crate) fn division_is_known(&self, division: usize) -> bool {
        fn known(map: &BasicMapData, division: usize, visiting: &mut [bool]) -> bool {
            if map.division_is_marked_unknown(division) || visiting[division] {
                return false;
            }
            visiting[division] = true;
            let base = map.space.total_dim();
            let result = (0..map.division_count()).all(|dependency| {
                map.divisions[(division, 2 + base + dependency)] == 0
                    || known(map, dependency, visiting)
            });
            visiting[division] = false;
            result
        }

        assert!(
            division < self.division_count(),
            "division position is out of bounds"
        );
        known(self, division, &mut vec![false; self.division_count()])
    }

    pub(crate) fn divisions_known(&self) -> bool {
        (0..self.division_count()).all(|division| self.division_is_known(division))
    }

    pub(crate) fn add_division_constraints(&mut self, division: usize) {
        assert!(
            division < self.division_count(),
            "division position is out of bounds"
        );
        assert!(
            !self.division_is_marked_unknown(division),
            "unknown division has no defining constraints"
        );
        let total = self.total_dimension();
        let variable_position = self.space.total_dim() + division;
        let definition = self.divisions.row(division).to_vec();
        let denominator = definition[0].clone();
        assert!(denominator > 0, "division denominator must be positive");

        let mut upper = definition[1..2 + total].to_vec();
        upper[1 + variable_position] = -denominator.clone();
        self.add_inequality(IntVec::from_values(upper));

        let mut lower = definition[1..2 + total]
            .iter()
            .map(|value| -value.clone())
            .collect::<Vec<_>>();
        lower[1 + variable_position] = denominator.clone();
        lower[0] += denominator;
        lower[0] -= 1;
        self.add_inequality(IntVec::from_values(lower));
    }

    pub(crate) fn set_empty(&mut self) {
        let columns = 1 + self.space.total_dim();
        self.divisions = IntMatrix::zero(0, 1 + columns);
        self.inequalities = IntMatrix::zero(0, columns);
        self.equalities = IntMatrix::zero(1, columns);
        self.equalities[(0, 0)] = Integer::from(1);
        self.sample = None;
        self.flags = BasicMapFlags {
            final_: true,
            empty: true,
            ..BasicMapFlags::default()
        };
        self.assert_invariants();
    }

    pub(crate) fn is_plain_empty(&self) -> bool {
        self.flags.empty
    }

    pub(crate) fn is_plain_universe(&self) -> bool {
        !self.flags.empty && self.equality_count() == 0 && self.inequality_count() == 0
    }

    fn invalidate_after_change(&mut self) {
        self.sample = None;
        self.flags.final_ = false;
        self.flags.no_implicit = false;
        self.flags.no_redundant = false;
        self.flags.sorted = false;
        self.flags.normalized_divs = false;
        self.flags.all_equalities = false;
        self.flags.reduced_coefficients = false;
    }

    fn variable_offset(&self, dim: SpaceDim) -> usize {
        match dim {
            SpaceDim::Param => 0,
            SpaceDim::Set => {
                assert!(self.space.is_set(), "set dimensions require a set space");
                self.space.dim(SpaceDim::Param)
            }
            SpaceDim::In => {
                assert!(self.space.is_map(), "input dimensions require a map space");
                self.space.dim(SpaceDim::Param)
            }
            SpaceDim::Out => {
                assert!(self.space.is_map(), "output dimensions require a map space");
                self.space.dim(SpaceDim::Param) + self.space.dim(SpaceDim::In)
            }
        }
    }

    fn dimension_count(&self, dim: SpaceDim) -> usize {
        match dim {
            SpaceDim::Param => self.space.dim(SpaceDim::Param),
            SpaceDim::Set => {
                assert!(self.space.is_set(), "set dimensions require a set space");
                self.space.dim(SpaceDim::Set)
            }
            SpaceDim::In => {
                assert!(self.space.is_map(), "input dimensions require a map space");
                self.space.dim(SpaceDim::In)
            }
            SpaceDim::Out => {
                assert!(self.space.is_map(), "output dimensions require a map space");
                self.space.dim(SpaceDim::Out)
            }
        }
    }

    pub(crate) fn insert_dimensions(&mut self, dim: SpaceDim, position: usize, count: usize) {
        assert!(
            position <= self.dimension_count(dim),
            "dimension position is out of bounds"
        );
        let variable_position = self.variable_offset(dim) + position;
        self.equalities
            .insert_zero_columns(1 + variable_position, count);
        self.inequalities
            .insert_zero_columns(1 + variable_position, count);
        self.divisions
            .insert_zero_columns(2 + variable_position, count);
        self.space = self.space.clone().insert_dims(dim, position, count);
        self.invalidate_after_change();
        self.assert_invariants();
    }

    pub(crate) fn drop_dimensions(&mut self, dim: SpaceDim, position: usize, count: usize) {
        assert!(
            position + count <= self.dimension_count(dim),
            "dimension range is out of bounds"
        );
        let variable_position = self.variable_offset(dim) + position;
        self.equalities.drop_columns(1 + variable_position, count);
        self.inequalities.drop_columns(1 + variable_position, count);
        self.divisions.drop_columns(2 + variable_position, count);
        self.space = self
            .space
            .clone()
            .drop_dims(dim, position..position + count);
        self.invalidate_after_change();
        self.assert_invariants();
    }
    fn mark_dependent_divisions_unknown(&mut self, variable: usize) {
        let divisions = self.division_count();
        for division in 0..divisions {
            if self.division_is_marked_unknown(division)
                || self.divisions[(division, 2 + variable)] == 0
            {
                continue;
            }
            self.add_division_constraints(division);
            for value in self.divisions.row_mut(division) {
                *value = Integer::from(0);
            }
        }
    }

    /// Eliminate variables from rational constraints using exact
    /// Fourier-Motzkin elimination.  Variable columns remain in place.
    fn eliminate_rational_variables(&mut self, first: usize, count: usize) {
        assert!(first + count <= self.space.total_dim());
        for variable in (first..first + count).rev() {
            self.mark_dependent_divisions_unknown(variable);
            let equality =
                (0..self.equality_count()).find(|row| self.equalities[(*row, 1 + variable)] != 0);
            if let Some(pivot) = equality {
                let source = self.equalities.row(pivot).to_vec();
                for row in 0..self.equality_count() {
                    if row == pivot || self.equalities[(row, 1 + variable)] == 0 {
                        continue;
                    }
                    eliminate_seq(self.equalities.row_mut(row), &source, 1 + variable);
                    normalize_seq(self.equalities.row_mut(row));
                }
                for row in 0..self.inequality_count() {
                    if self.inequalities[(row, 1 + variable)] == 0 {
                        continue;
                    }
                    eliminate_seq(self.inequalities.row_mut(row), &source, 1 + variable);
                }
                self.equalities.drop_rows(pivot, 1);
            } else {
                let columns = self.inequalities.columns();
                let mut independent = Vec::new();
                let mut lower = Vec::new();
                let mut upper = Vec::new();
                for row in 0..self.inequality_count() {
                    let values = self.inequalities.row(row).to_vec();
                    match values[1 + variable].cmp(&Integer::from(0)) {
                        std::cmp::Ordering::Less => upper.push(values),
                        std::cmp::Ordering::Equal => independent.push(values),
                        std::cmp::Ordering::Greater => lower.push(values),
                    }
                }
                for lower_bound in &lower {
                    for upper_bound in &upper {
                        let mut combined = lower_bound.clone();
                        eliminate_seq(&mut combined, upper_bound, 1 + variable);
                        independent.push(combined);
                    }
                }
                self.inequalities = if independent.is_empty() {
                    IntMatrix::zero(0, columns)
                } else {
                    IntMatrix::from_rows(independent)
                };
            }
            self.normalize_constraints();
            if self.flags.empty {
                break;
            }
            self.gauss();
        }
        self.invalidate_after_change();
    }

    fn reorder_base_variables(&mut self, base_order: &[usize]) {
        let base = self.space.total_dim();
        assert_eq!(base_order.len(), base, "base permutation has wrong length");
        let mut seen = vec![false; base];
        for &variable in base_order {
            assert!(variable < base, "base permutation is out of bounds");
            assert!(!seen[variable], "base permutation contains duplicates");
            seen[variable] = true;
        }
        let division_count = self.division_count();
        let mut variable_order = base_order.to_vec();
        variable_order.extend(base..base + division_count);
        let mut constraint_order = vec![0];
        constraint_order.extend(variable_order.iter().map(|column| 1 + column));
        self.equalities.reorder_columns(&constraint_order);
        self.inequalities.reorder_columns(&constraint_order);
        let mut division_order = vec![0, 1];
        division_order.extend(variable_order.iter().map(|column| 2 + column));
        self.divisions.reorder_columns(&division_order);
        self.sample = None;
        self.invalidate_after_change();
    }

    fn move_base_range_to_divs(&mut self, first: usize, count: usize) {
        let base = self.space.total_dim();
        assert!(first + count <= base);
        if count == 0 {
            return;
        }
        let mut base_order = (0..first).collect::<Vec<_>>();
        base_order.extend(first + count..base);
        base_order.extend(first..first + count);
        self.reorder_base_variables(&base_order);
        self.divisions.insert_zero_rows(0, count);
        self.sample = None;
        self.flags.normalized_divs = false;
        self.invalidate_after_change();
    }

    /// Eliminate integer dimensions through Fourier-Motzkin only when every
    /// eliminated variable has a unit equality pivot or exclusively unit
    /// inequality coefficients.  Under this guard, every rational witness can
    /// be rounded to an integer witness, so no existential local is needed.
    pub(crate) fn try_project_out_unit(
        &mut self,
        dim: SpaceDim,
        position: usize,
        count: usize,
    ) -> bool {
        assert!(
            position + count <= self.dimension_count(dim),
            "dimension range is out of bounds"
        );
        let mut projected = self.clone();
        for offset in (0..count).rev() {
            let variable = projected.variable_offset(dim) + position + offset;
            if (0..projected.division_count())
                .any(|division| projected.divisions[(division, 2 + variable)] != 0)
            {
                return false;
            }
            let equality_pivot = (0..projected.equality_count()).find_map(|row| {
                let value = &projected.equalities[(row, 1 + variable)];
                (value != &0).then(|| value.clone().abs())
            });
            let exact = equality_pivot.as_ref().is_some_and(|value| value == &1)
                || (equality_pivot.is_none()
                    && (0..projected.inequality_count()).all(|row| {
                        let value = projected.inequalities[(row, 1 + variable)].clone().abs();
                        value == 0 || value == 1
                    }));
            if !exact {
                return false;
            }
            projected.eliminate_rational_variables(variable, 1);
            projected.drop_dimensions(dim, position + offset, 1);
        }
        *self = projected;
        true
    }

    /// Project local divisions over the rationals to obtain a visible
    /// polyhedral hull.  This is used only to derive finite AST loop headers;
    /// exact membership guards and integer strides remain on the original
    /// Presburger relation.
    pub(crate) fn rational_visible_hull(&self) -> Self {
        assert!(self.space.is_set(), "visible division hull requires a set");
        if self.division_count() == 0 {
            return self.clone();
        }
        let original_space = self.space.clone();
        let visible_set = original_space.dim(SpaceDim::Set);
        let mut hull = Self::universe(
            original_space
                .clone()
                .add_dims(SpaceDim::Set, self.division_count()),
        );
        hull.set_rational(true);
        for row in 0..self.equality_count() {
            hull.add_equality(IntVec::from_values(self.equalities.row(row).to_vec()));
        }
        for row in 0..self.inequality_count() {
            hull.add_inequality(IntVec::from_values(self.inequalities.row(row).to_vec()));
        }
        for row in self.known_division_inequalities() {
            hull.add_inequality(IntVec::from_values(row));
        }
        hull.project_out(SpaceDim::Set, visible_set, self.division_count());
        hull.reset_space(original_space);
        hull.normalize();
        hull
    }

    /// Existentially project dimensions while retaining an exact Presburger
    /// representation.  Integer dimensions become unknown local divisions;
    /// rational dimensions are removed through Fourier-Motzkin elimination.
    pub(crate) fn project_out(&mut self, dim: SpaceDim, position: usize, count: usize) {
        assert!(
            position + count <= self.dimension_count(dim),
            "dimension range is out of bounds"
        );
        if count == 0 {
            return;
        }
        let first = self.variable_offset(dim) + position;
        if self.flags.rational {
            self.eliminate_rational_variables(first, count);
            self.drop_dimensions(dim, position, count);
        } else {
            self.move_base_range_to_divs(first, count);
            self.space = self
                .space
                .clone()
                .drop_dims(dim, position..position + count);
            self.assert_invariants();
        }
    }

    /// Eliminate dimensions from constraints without changing the space.
    pub(crate) fn eliminate_dimensions(&mut self, dim: SpaceDim, position: usize, count: usize) {
        assert!(
            position + count <= self.dimension_count(dim),
            "dimension range is out of bounds"
        );
        if count == 0 {
            return;
        }
        let first = self.variable_offset(dim) + position;
        if self.flags.rational {
            self.eliminate_rational_variables(first, count);
            return;
        }
        let original_space = self.space.clone();
        self.project_out(dim, position, count);
        self.insert_dimensions(dim, position, count);
        self.space = original_space;
        self.assert_invariants();
    }

    pub(crate) fn swap_divisions(&mut self, left: usize, right: usize) {
        assert!(
            left < self.division_count() && right < self.division_count(),
            "division position is out of bounds"
        );
        if left == right {
            return;
        }
        let base = self.space.total_dim();
        self.equalities
            .swap_columns(1 + base + left, 1 + base + right);
        self.inequalities
            .swap_columns(1 + base + left, 1 + base + right);
        self.divisions
            .swap_columns(2 + base + left, 2 + base + right);
        self.divisions.swap_rows(left, right);
        self.flags.normalized_divs = false;
        self.invalidate_after_change();
    }

    pub(crate) fn order_divisions(&mut self) {
        let base = self.space.total_dim();
        let mut division = 0;
        while division < self.division_count() {
            if self.division_is_marked_unknown(division) {
                division += 1;
                continue;
            }
            let dependencies = &self.divisions.row(division)
                [2 + base + division..2 + base + self.division_count()];
            let Some(offset) = first_non_zero(dependencies) else {
                division += 1;
                continue;
            };
            assert_ne!(offset, 0, "integer division depends on itself");
            self.swap_divisions(division, division + offset);
            if division > 0 {
                division -= 1;
            }
        }
    }

    pub(crate) fn normalize_constraints(&mut self) -> bool {
        if self.flags.empty {
            return false;
        }
        let mut changed = false;
        let mut equality = self.equality_count();
        while equality > 0 {
            equality -= 1;
            let gcd = gcd_slice(&self.equalities.row(equality)[1..]);
            if gcd == 0 {
                if self.equalities[(equality, 0)] != 0 {
                    self.set_empty();
                    return true;
                }
                self.equalities.drop_rows(equality, 1);
                changed = true;
                continue;
            }
            let gcd = if self.flags.rational {
                gcd.gcd(&self.equalities[(equality, 0)])
            } else {
                gcd
            };
            if gcd == 1 {
                continue;
            }
            if !self.equalities[(equality, 0)].is_divisible(&gcd) {
                self.set_empty();
                return true;
            }
            for value in self.equalities.row_mut(equality) {
                *value /= &gcd;
            }
            changed = true;
        }

        let mut inequality = self.inequality_count();
        while inequality > 0 {
            inequality -= 1;
            let gcd = gcd_slice(&self.inequalities.row(inequality)[1..]);
            if gcd == 0 {
                if self.inequalities[(inequality, 0)] < 0 {
                    self.set_empty();
                    return true;
                }
                self.inequalities.drop_rows(inequality, 1);
                changed = true;
                continue;
            }
            let gcd = if self.flags.rational {
                gcd.gcd(&self.inequalities[(inequality, 0)])
            } else {
                gcd
            };
            if gcd == 1 {
                continue;
            }
            let constant = self.inequalities[(inequality, 0)]
                .clone()
                .div_floor(gcd.clone());
            self.inequalities[(inequality, 0)] = constant;
            for value in &mut self.inequalities.row_mut(inequality)[1..] {
                assert!(value.is_divisible(&gcd));
                *value /= &gcd;
            }
            changed = true;
        }
        if changed {
            self.invalidate_after_change();
        }
        changed
    }

    pub(crate) fn normalize_division_expressions(&mut self) -> bool {
        let total = self.total_dimension();
        let mut changed = false;
        for division in 0..self.division_count() {
            if self.division_is_marked_unknown(division) {
                continue;
            }
            let mut gcd = gcd_slice(&self.divisions.row(division)[2..2 + total]);
            gcd.gcd_mut(&self.divisions[(division, 0)]);
            if gcd == 0 || gcd == 1 {
                continue;
            }
            self.divisions[(division, 1)] =
                self.divisions[(division, 1)].clone().div_floor(gcd.clone());
            self.divisions[(division, 0)] /= &gcd;
            for value in &mut self.divisions.row_mut(division)[2..2 + total] {
                assert!(value.is_divisible(&gcd));
                *value /= &gcd;
            }
            changed = true;
        }
        if changed {
            self.invalidate_after_change();
            self.flags.normalized_divs = true;
        }
        changed
    }

    fn eliminate_variable_using_equality(
        &mut self,
        position: usize,
        equality_index: usize,
    ) -> bool {
        let total = self.total_dimension();
        assert!(position < total, "variable position is out of bounds");
        assert!(
            equality_index < self.equality_count(),
            "equality position is out of bounds"
        );
        let source = self.equalities.row(equality_index).to_vec();
        assert_ne!(source[1 + position], 0, "pivot coefficient is zero");
        let base = self.space.total_dim();
        let last_division = last_non_zero(&source[1 + base..]);
        let mut changed = false;

        for equality in 0..self.equality_count() {
            if equality == equality_index || self.equalities[(equality, 1 + position)] == 0 {
                continue;
            }
            eliminate_seq(self.equalities.row_mut(equality), &source, 1 + position);
            normalize_seq(self.equalities.row_mut(equality));
            changed = true;
        }
        for inequality in 0..self.inequality_count() {
            if self.inequalities[(inequality, 1 + position)] == 0 {
                continue;
            }
            eliminate_seq(self.inequalities.row_mut(inequality), &source, 1 + position);
            normalize_seq(self.inequalities.row_mut(inequality));
            changed = true;
        }
        for division in 0..self.division_count() {
            if self.division_is_marked_unknown(division)
                || self.divisions[(division, 2 + position)] == 0
            {
                continue;
            }
            if last_division.is_none_or(|last| last < division) {
                let mut body = self.divisions.row(division)[1..].to_vec();
                let factor = eliminate_seq(&mut body, &source, 1 + position);
                self.divisions[(division, 0)] *= factor;
                self.divisions.row_mut(division)[1..].clone_from_slice(&body);
                self.normalize_one_division(division);
            } else {
                for value in self.divisions.row_mut(division) {
                    *value = Integer::from(0);
                }
            }
            changed = true;
        }
        changed
    }

    fn normalize_one_division(&mut self, division: usize) {
        if self.division_is_marked_unknown(division) {
            return;
        }
        let total = self.total_dimension();
        let mut gcd = gcd_slice(&self.divisions.row(division)[2..2 + total]);
        gcd.gcd_mut(&self.divisions[(division, 0)]);
        if gcd == 0 || gcd == 1 {
            return;
        }
        self.divisions[(division, 1)] =
            self.divisions[(division, 1)].clone().div_floor(gcd.clone());
        self.divisions[(division, 0)] /= &gcd;
        for value in &mut self.divisions.row_mut(division)[2..2 + total] {
            *value /= &gcd;
        }
    }

    fn set_division_from_equality(&mut self, division: usize, equality: usize) -> bool {
        if !self.division_is_marked_unknown(division) {
            return false;
        }
        let base = self.space.total_dim();
        for dependency in 0..division {
            if self.equalities[(equality, 1 + base + dependency)] != 0
                && self.division_is_marked_unknown(dependency)
            {
                return false;
            }
        }
        let total = self.total_dimension();
        let equality_row = self.equalities.row(equality).to_vec();
        for position in 0..1 + total {
            self.divisions[(division, 1 + position)] = -equality_row[position].clone();
        }
        self.divisions[(division, 2 + base + division)] = Integer::from(0);
        self.divisions[(division, 0)] = equality_row[1 + base + division].clone();
        true
    }

    /// Put equality constraints in isl's reverse row-echelon form and use
    /// them to eliminate their pivots from all other rows.
    pub(crate) fn gauss(&mut self) -> bool {
        if self.flags.empty {
            return false;
        }
        self.order_divisions();
        let total = self.total_dimension();
        let base = self.space.total_dim();
        let mut last_variable = total.checked_sub(1);
        let mut done = 0;
        let mut changed = false;
        while done < self.equality_count() {
            let Some(mut variable) = last_variable else {
                break;
            };
            let pivot = loop {
                if let Some(row) = (done..self.equality_count())
                    .find(|row| self.equalities[(*row, 1 + variable)] != 0)
                {
                    break Some(row);
                }
                if variable == 0 {
                    break None;
                }
                variable -= 1;
            };
            let Some(pivot) = pivot else {
                break;
            };
            last_variable = variable.checked_sub(1);
            if pivot != done {
                self.equalities.swap_rows(pivot, done);
                changed = true;
            }
            if self.equalities[(done, 1 + variable)] < 0 {
                negate_seq(self.equalities.row_mut(done));
                changed = true;
            }
            changed |= self.eliminate_variable_using_equality(variable, done);
            if variable >= base {
                changed |= self.set_division_from_equality(variable - base, done);
            }
            done += 1;
        }

        if done < self.equality_count() {
            if (done..self.equality_count()).any(|row| self.equalities[(row, 0)] != 0) {
                self.set_empty();
                return true;
            }
            self.equalities
                .drop_rows(done, self.equality_count() - done);
            changed = true;
        }
        if changed {
            self.invalidate_after_change();
        }
        self.assert_invariants();
        changed
    }

    pub(crate) fn normalize(&mut self) -> bool {
        let mut changed = self.normalize_constraints();
        if self.flags.empty {
            return changed;
        }
        changed |= self.normalize_division_expressions();
        changed |= self.gauss();
        changed
    }

    pub(crate) fn implies_inequality(&self, row: &[Integer]) -> bool {
        assert_eq!(row.len(), 1 + self.total_dimension());
        if self.is_empty_exact() {
            return true;
        }
        if self.flags.rational {
            let mut tableau = Tableau::from_basic_map(self);
            return match tableau.minimize(row) {
                RationalLpResult::Empty => true,
                RationalLpResult::Unbounded => false,
                RationalLpResult::Optimal(value) => value >= 0,
            };
        }
        let mut violation = row.iter().map(|value| -value.clone()).collect::<Vec<_>>();
        violation[0] -= 1;
        let mut probe = self.clone();
        probe.add_inequality(IntVec::from_values(violation));
        probe.is_empty_exact()
    }

    pub(crate) fn implies_equality(&self, row: &[Integer]) -> bool {
        if !self.implies_inequality(row) {
            return false;
        }
        let negated = row.iter().map(|value| -value.clone()).collect::<Vec<_>>();
        self.implies_inequality(&negated)
    }

    pub(crate) fn detect_equalities(&mut self) -> bool {
        self.normalize();
        if self.flags.empty {
            return false;
        }
        let mut changed = false;
        let mut inequality = self.inequality_count();
        while inequality > 0 {
            inequality -= 1;
            let row = self.inequalities.row(inequality).to_vec();
            let negated = row.iter().map(|value| -value.clone()).collect::<Vec<_>>();
            if !self.implies_inequality(&negated) {
                continue;
            }
            self.inequalities.drop_rows(inequality, 1);
            self.add_equality(IntVec::from_values(row));
            changed = true;
        }
        if changed {
            self.normalize();
        }
        self.flags.no_implicit = true;
        changed
    }

    pub(crate) fn remove_redundancies(&mut self) -> bool {
        self.normalize();
        if self.flags.empty {
            return false;
        }
        let mut changed = self.detect_equalities();
        let mut inequality = self.inequality_count();
        while inequality > 0 {
            inequality -= 1;
            let row = self.inequalities.row(inequality).to_vec();
            let mut without = self.clone();
            without.inequalities.drop_rows(inequality, 1);
            without.invalidate_after_change();
            if !without.implies_inequality(&row) {
                continue;
            }
            self.inequalities.drop_rows(inequality, 1);
            self.invalidate_after_change();
            changed = true;
        }
        self.flags.no_redundant = true;
        self.assert_invariants();
        changed
    }

    pub(crate) fn common_constraint_hull(&self, other: &Self) -> Option<Self> {
        if self.space != other.space
            || self.flags.rational != other.flags.rational
            || self.divisions != other.divisions
        {
            return None;
        }
        let mut candidate = Self::from_local_space(self.local_space());
        candidate.set_rational(self.flags.rational);
        let mut equalities = Vec::<Vec<Integer>>::new();
        for row in (0..self.equality_count())
            .map(|row| self.equalities.row(row))
            .chain((0..other.equality_count()).map(|row| other.equalities.row(row)))
        {
            if !equalities.iter().any(|known| known == row)
                && self.implies_equality(row)
                && other.implies_equality(row)
            {
                equalities.push(row.to_vec());
            }
        }
        for row in equalities {
            candidate.add_equality(IntVec::from_values(row));
        }
        let mut inequalities = Vec::<Vec<Integer>>::new();
        for row in (0..self.inequality_count())
            .map(|row| self.inequalities.row(row))
            .chain((0..other.inequality_count()).map(|row| other.inequalities.row(row)))
        {
            if !inequalities.iter().any(|known| known == row)
                && self.implies_inequality(row)
                && other.implies_inequality(row)
            {
                inequalities.push(row.to_vec());
            }
        }
        for row in inequalities {
            candidate.add_inequality(IntVec::from_values(row));
        }
        candidate.remove_redundancies();
        Some(candidate)
    }

    /// Port of the opposite-bound division detection in
    /// `isl_map_simplify.c:check_for_div_constraints`.
    ///
    /// If two inequalities are opposite outside their constants and their
    /// constant sum is smaller than a positive coefficient `d` of an unknown
    /// local, then the positive-coefficient row is the lower floor bound and
    /// determines that local exactly.
    fn recover_divisions_from_bounds(&mut self) -> bool {
        let base = self.space.total_dim();
        let mut changed = false;
        loop {
            let mut recovered = None;
            'pairs: for left in 0..self.inequality_count() {
                for right in left + 1..self.inequality_count() {
                    let left_row = self.inequalities.row(left);
                    let right_row = self.inequalities.row(right);
                    if left_row[1..]
                        .iter()
                        .zip(&right_row[1..])
                        .any(|(left, right)| left != &-right.clone())
                    {
                        continue;
                    }
                    let constant_sum = left_row[0].clone() + &right_row[0];
                    for division in 0..self.division_count() {
                        if self.divisions[(division, 0)] != 0 {
                            continue;
                        }
                        let column = 1 + base + division;
                        let bound = if left_row[column] > 0 {
                            left_row
                        } else if right_row[column] > 0 {
                            right_row
                        } else {
                            continue;
                        };
                        let denominator = bound[column].clone();
                        if constant_sum >= denominator {
                            continue;
                        }
                        let refers_to_unknown = (0..self.division_count()).any(|other| {
                            other != division
                                && bound[1 + base + other] != 0
                                && self.divisions[(other, 0)] == 0
                        });
                        let creates_cycle = (0..self.division_count()).any(|other| {
                            other != division
                                && self.divisions[(other, 0)] != 0
                                && self.divisions[(other, 2 + base + division)] != 0
                        });
                        if refers_to_unknown || creates_cycle {
                            continue;
                        }
                        recovered = Some((division, bound.to_vec()));
                        break 'pairs;
                    }
                }
            }
            let Some((division, bound)) = recovered else {
                break;
            };
            let denominator = bound[1 + base + division].clone();
            for (position, coefficient) in bound.iter().enumerate() {
                self.divisions[(division, 1 + position)] = -coefficient.clone();
            }
            self.divisions[(division, 0)] = denominator.clone();
            self.divisions[(division, 1)] += denominator - 1;
            self.divisions[(division, 2 + base + division)] = Integer::from(0);
            changed = true;
        }
        changed
    }

    pub(crate) fn compute_divisions(&mut self) -> bool {
        let mut changed = self.normalize();
        changed |= self.recover_divisions_from_bounds();
        if changed {
            self.normalize();
        }
        let base = self.space.total_dim();
        let mut division = self.division_count();
        while division > 0 {
            division -= 1;
            let constraint_column = 1 + base + division;
            let definition_column = 2 + base + division;
            let used = (0..self.equality_count())
                .any(|row| self.equalities[(row, constraint_column)] != 0)
                || (0..self.inequality_count())
                    .any(|row| self.inequalities[(row, constraint_column)] != 0)
                || (0..self.division_count())
                    .any(|row| row != division && self.divisions[(row, definition_column)] != 0);
            if used {
                continue;
            }
            self.equalities.drop_columns(constraint_column, 1);
            self.inequalities.drop_columns(constraint_column, 1);
            self.divisions.drop_columns(definition_column, 1);
            self.divisions.drop_rows(division, 1);
            changed = true;
        }
        if changed {
            self.invalidate_after_change();
            self.normalize();
        }
        self.assert_invariants();
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Context;
    use crate::sample::integer_sample;

    fn int_vec(values: &[i32]) -> IntVec {
        IntVec::from_values(values.iter().copied().map(Integer::from))
    }

    fn row(values: &[i32]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    fn matrix(rows: &[&[i32]]) -> IntMatrix {
        IntMatrix::from_rows(rows.iter().map(|values| row(values)))
    }

    #[test]
    fn local_space_conversion_adds_exact_floor_constraints() {
        let ctx = Context::new();
        let local = LocalSpace::new(Space::set(&ctx, 0, 1)).add_div(int_vec(&[3, 2, 5]));
        let map = BasicMapData::from_local_space(local);
        assert_eq!(map.divisions(), &matrix(&[&[3, 2, 5, 0]]));
        assert_eq!(map.inequalities(), &matrix(&[&[2, 5, -3], &[0, -5, 3]]));
        assert!(map.division_is_known(0));
        assert_eq!(map.local_space().div_row(0), row(&[3, 2, 5, 0]));
    }

    #[test]
    fn integer_constraint_normalization_detects_contradictions_and_tightens() {
        let ctx = Context::new();
        let mut impossible = BasicMapData::universe(Space::set(&ctx, 0, 1));
        impossible.add_equality(int_vec(&[1, 2]));
        assert!(impossible.normalize_constraints());
        assert!(impossible.is_plain_empty());
        assert_eq!(impossible.equalities(), &matrix(&[&[1, 0]]));

        let mut inequality = BasicMapData::universe(Space::set(&ctx, 0, 1));
        inequality.add_inequality(int_vec(&[-1, 2]));
        inequality.normalize_constraints();
        assert_eq!(inequality.inequalities(), &matrix(&[&[-1, 1]]));

        let mut rational = BasicMapData::universe(Space::set(&ctx, 0, 1));
        rational.set_rational(true);
        rational.add_equality(int_vec(&[2, 4]));
        rational.normalize_constraints();
        assert!(!rational.is_plain_empty());
        assert_eq!(rational.equalities(), &matrix(&[&[1, 2]]));
    }

    #[test]
    fn division_expression_normalization_uses_floor_constant_rounding() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::set(&ctx, 0, 1));
        map.add_division(int_vec(&[4, 3, 6]));
        assert!(map.normalize_division_expressions());
        assert_eq!(map.divisions(), &matrix(&[&[2, 1, 3, 0]]));
        assert!(map.flags().normalized_divs);
    }

    #[test]
    fn gauss_builds_reverse_echelon_form_and_detects_empty_rows() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::set(&ctx, 0, 2));
        map.add_equality(int_vec(&[0, 1, 1]));
        map.add_equality(int_vec(&[0, 1, -1]));
        assert!(map.gauss());
        assert_eq!(map.equalities(), &matrix(&[&[0, 0, 1], &[0, 1, 0]]));

        let mut impossible = BasicMapData::universe(Space::set(&ctx, 0, 2));
        impossible.add_equality(int_vec(&[0, 1, 2]));
        impossible.add_equality(int_vec(&[3, 1, 2]));
        impossible.gauss();
        assert!(impossible.is_plain_empty());
    }

    #[test]
    fn division_ordering_moves_dependencies_before_users() {
        let ctx = Context::new();
        let divisions = matrix(&[&[2, 0, 1, 0, 1], &[2, 0, 1, 0, 0]]);
        let local = LocalSpace::from_divs(Space::set(&ctx, 0, 1), divisions);
        let mut map = BasicMapData::from_local_space(local);
        map.order_divisions();
        assert_eq!(
            map.divisions(),
            &matrix(&[&[2, 0, 1, 0, 0], &[2, 0, 1, 1, 0],])
        );
        assert!(map.division_is_known(0));
        assert!(map.division_is_known(1));
    }

    #[test]
    fn dimension_edits_update_every_row_layout() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::map(&ctx, 1, 1, 1));
        map.add_equality(int_vec(&[7, 2, 3, 5]));
        map.add_inequality(int_vec(&[11, 13, 17, 19]));
        map.add_division(int_vec(&[2, 23, 29, 31, 37]));
        map.insert_dimensions(SpaceDim::In, 0, 1);
        assert_eq!(map.equalities().row(0), row(&[7, 2, 0, 3, 5, 0]));
        assert_eq!(map.inequalities().row(0), row(&[11, 13, 0, 17, 19, 0]));
        assert_eq!(map.divisions().row(0), row(&[2, 23, 29, 0, 31, 37, 0]));
        map.drop_dimensions(SpaceDim::In, 0, 1);
        assert_eq!(map.equalities().row(0), row(&[7, 2, 3, 5, 0]));
    }
    #[test]
    fn integer_projection_relabels_dimensions_as_existential_divs() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::set(&ctx, 0, 2));
        map.add_equality(int_vec(&[0, 1, -2]));
        map.project_out(SpaceDim::Set, 1, 1);
        assert_eq!(map.space().dim(SpaceDim::Set), 1);
        assert_eq!(map.division_count(), 1);
        assert!(map.division_is_marked_unknown(0));
        assert_eq!(map.equalities(), &matrix(&[&[0, 1, -2]]));

        let mut odd = map.clone();
        odd.add_equality(int_vec(&[-1, 1, 0]));
        assert!(integer_sample(&odd).is_none());

        let mut even = map;
        even.add_equality(int_vec(&[-2, 1, 0]));
        assert!(integer_sample(&even).is_some());
    }

    #[test]
    fn integer_projection_moves_across_map_tuple_boundaries() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::map(&ctx, 0, 2, 1));
        map.add_equality(int_vec(&[0, 2, 3, 5]));
        map.project_out(SpaceDim::In, 0, 1);
        assert_eq!(map.space().dim(SpaceDim::In), 1);
        assert_eq!(map.space().dim(SpaceDim::Out), 1);
        assert_eq!(map.equalities(), &matrix(&[&[0, 3, 5, 2]]));
        assert_eq!(map.divisions(), &IntMatrix::zero(1, 5));
    }

    #[test]
    fn rational_projection_uses_fourier_motzkin_exactly() {
        let ctx = Context::new();
        let mut universe = BasicMapData::universe(Space::set(&ctx, 0, 2));
        universe.set_rational(true);
        universe.add_equality(int_vec(&[0, 1, -2]));
        universe.project_out(SpaceDim::Set, 1, 1);
        assert!(universe.is_plain_universe());
        assert_eq!(universe.space().dim(SpaceDim::Set), 1);

        let mut empty = BasicMapData::universe(Space::set(&ctx, 0, 2));
        empty.set_rational(true);
        empty.add_inequality(int_vec(&[-1, 0, 1]));
        empty.add_inequality(int_vec(&[0, 0, -1]));
        empty.project_out(SpaceDim::Set, 1, 1);
        assert!(empty.is_plain_empty());
    }

    #[test]
    fn integer_elimination_preserves_space_and_exact_congruence() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::set(&ctx, 0, 2));
        map.add_equality(int_vec(&[0, 1, -2]));
        map.eliminate_dimensions(SpaceDim::Set, 1, 1);
        assert_eq!(map.space().dim(SpaceDim::Set), 2);
        assert_eq!(map.division_count(), 1);

        let mut odd = map;
        odd.add_equality(int_vec(&[-1, 1, 0, 0]));
        assert!(integer_sample(&odd).is_none());
    }

    fn contains_fixed_value(pieces: &[BasicMapData], value: i32) -> bool {
        pieces.iter().any(|piece| {
            let mut fixed = piece.clone();
            let mut equality = vec![Integer::from(0); 1 + fixed.total_dimension()];
            equality[0] = Integer::from(-value);
            equality[1] = Integer::from(1);
            fixed.add_equality(IntVec::from_values(equality));
            !fixed.is_empty_exact()
        })
    }

    #[test]
    fn basic_map_intersection_merges_local_divisions() {
        let ctx = Context::new();
        let local = LocalSpace::new(Space::set(&ctx, 0, 1)).add_div(int_vec(&[2, 0, 1]));
        let mut left = BasicMapData::from_local_space(local.clone());
        left.add_inequality(int_vec(&[0, 1, 0]));
        let mut right = BasicMapData::from_local_space(local);
        right.add_inequality(int_vec(&[1, -1, 2]));
        let intersection = left.intersect(right);
        assert_eq!(intersection.division_count(), 1);
        assert!(!intersection.is_empty_exact());

        let mut contradiction = BasicMapData::universe(Space::set(&ctx, 0, 1));
        contradiction.add_inequality(int_vec(&[-1, -1]));
        let mut nonnegative = BasicMapData::universe(Space::set(&ctx, 0, 1));
        nonnegative.add_inequality(int_vec(&[0, 1]));
        assert!(nonnegative.intersect(contradiction).is_empty_exact());
    }

    #[test]
    fn known_division_subtraction_preserves_congruences() {
        let ctx = Context::new();
        let universe = BasicMapData::universe(Space::set(&ctx, 0, 1));
        let mut even = BasicMapData::universe(Space::set(&ctx, 0, 2));
        even.add_equality(int_vec(&[0, 1, -2]));
        even.project_out(SpaceDim::Set, 1, 1);
        even.normalize();
        assert!(even.divisions_known());

        let odd = universe.subtract_known(&even);
        for value in -4..=4 {
            assert_eq!(contains_fixed_value(&odd, value), value % 2 != 0);
        }
    }

    #[test]
    fn subtraction_splits_integer_interval_into_disjoint_pieces() {
        let ctx = Context::new();
        let mut outer = BasicMapData::universe(Space::set(&ctx, 0, 1));
        outer.add_inequality(int_vec(&[0, 1]));
        outer.add_inequality(int_vec(&[5, -1]));
        let mut inner = BasicMapData::universe(Space::set(&ctx, 0, 1));
        inner.add_inequality(int_vec(&[-2, 1]));
        inner.add_inequality(int_vec(&[3, -1]));
        let difference = outer.subtract_known(&inner);
        for value in -1..=6 {
            let expected = (0..=5).contains(&value) && !(2..=3).contains(&value);
            assert_eq!(contains_fixed_value(&difference, value), expected);
        }
    }

    fn fix_variables(map: &BasicMapData, assignments: &[(usize, i32)]) -> BasicMapData {
        let mut fixed = map.clone();
        for &(variable, value) in assignments {
            let mut equality = vec![Integer::from(0); 1 + fixed.total_dimension()];
            equality[0] = Integer::from(-value);
            equality[1 + variable] = Integer::from(1);
            fixed.add_equality(IntVec::from_values(equality));
        }
        fixed
    }

    #[test]
    fn map_domain_range_and_reverse_preserve_relations() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::map(&ctx, 0, 1, 1));
        map.add_equality(int_vec(&[-1, -1, 1]));
        map.add_inequality(int_vec(&[0, 1, 0]));

        let domain = map.clone().domain();
        assert!(!fix_variables(&domain, &[(0, 0)]).is_empty_exact());
        assert!(fix_variables(&domain, &[(0, -1)]).is_empty_exact());

        let range = map.clone().range();
        assert!(!fix_variables(&range, &[(0, 1)]).is_empty_exact());
        assert!(fix_variables(&range, &[(0, 0)]).is_empty_exact());

        let reverse = map.reverse();
        assert!(!fix_variables(&reverse, &[(0, 4), (1, 3)]).is_empty_exact());
        assert!(fix_variables(&reverse, &[(0, 3), (1, 4)]).is_empty_exact());
    }

    #[test]
    fn map_composition_quantifies_shared_tuple_exactly() {
        let ctx = Context::new();
        let mut increment = BasicMapData::universe(Space::map(&ctx, 0, 1, 1));
        increment.add_equality(int_vec(&[-1, -1, 1]));
        let mut double = BasicMapData::universe(Space::map(&ctx, 0, 1, 1));
        double.add_equality(int_vec(&[0, -2, 1]));
        let composition = increment.apply_range(double);
        assert_eq!(composition.space().dim(SpaceDim::In), 1);
        assert_eq!(composition.space().dim(SpaceDim::Out), 1);
        assert!(!fix_variables(&composition, &[(0, 3), (1, 8)]).is_empty_exact());
        assert!(fix_variables(&composition, &[(0, 3), (1, 7)]).is_empty_exact());
    }

    #[test]
    fn relation_products_keep_both_factors() {
        let ctx = Context::new();
        let mut left = BasicMapData::universe(Space::set(&ctx, 0, 1));
        left.add_equality(int_vec(&[-2, 1]));
        let mut right = BasicMapData::universe(Space::set(&ctx, 0, 1));
        right.add_equality(int_vec(&[3, 1]));
        let product = left.product(right);
        assert_eq!(product.space().dim(SpaceDim::Set), 2);
        assert!(!fix_variables(&product, &[(0, 2), (1, -3)]).is_empty_exact());
        assert!(fix_variables(&product, &[(0, -3), (1, 2)]).is_empty_exact());
    }

    #[test]
    fn redundancy_detection_uses_exact_implication() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::set(&ctx, 0, 1));
        map.add_inequality(int_vec(&[0, 1]));
        map.add_inequality(int_vec(&[1, 1]));
        map.add_inequality(int_vec(&[5, -1]));
        assert!(map.remove_redundancies());
        assert_eq!(map.inequality_count(), 2);
        assert!(map.implies_inequality(&row(&[1, 1])));
    }

    #[test]
    fn implicit_equalities_move_out_of_inequality_storage() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::set(&ctx, 0, 1));
        map.add_inequality(int_vec(&[0, 1]));
        map.add_inequality(int_vec(&[0, -1]));
        assert!(map.detect_equalities());
        assert_eq!(map.equality_count(), 1);
        assert_eq!(map.inequality_count(), 0);
        assert!(!fix_variables(&map, &[(0, 0)]).is_empty_exact());
        assert!(fix_variables(&map, &[(0, 1)]).is_empty_exact());
    }

    #[test]
    fn unused_existential_divisions_are_removed() {
        let ctx = Context::new();
        let mut map = BasicMapData::universe(Space::set(&ctx, 0, 1));
        map.add_unknown_division();
        assert!(map.compute_divisions());
        assert_eq!(map.division_count(), 0);
    }
}
