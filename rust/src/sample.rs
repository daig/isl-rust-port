use crate::basic_map::BasicMapData;
use crate::int::{IntMatrix, IntVec};
use crate::tableau::{RationalLpResult, Tableau};
use rug::ops::DivRounding;
use rug::{Integer, Rational};

/// Constraint-only representation used by the integer sampler.
///
/// Local divisions are ordinary integer coordinates here.  Their defining
/// inequalities are already present in `BasicMapData`, so no special-case
/// arithmetic is needed during sampling.
#[derive(Clone, Debug)]
struct IntegerPolyhedron {
    variable_count: usize,
    equalities: Vec<Vec<Integer>>,
    inequalities: Vec<Vec<Integer>>,
}

impl IntegerPolyhedron {
    fn from_basic_map(map: &BasicMapData) -> Self {
        let mut inequalities = (0..map.inequality_count())
            .map(|row| map.inequalities().row(row).to_vec())
            .collect::<Vec<_>>();
        inequalities.extend(map.known_division_inequalities());
        Self {
            variable_count: map.total_dimension(),
            equalities: (0..map.equality_count())
                .map(|row| map.equalities().row(row).to_vec())
                .collect(),
            inequalities,
        }
    }

    fn tableau(&self) -> Tableau {
        Tableau::from_constraints(
            self.variable_count,
            &self.equalities,
            &self.inequalities,
            true,
        )
    }

    fn recession_cone(&self) -> Self {
        let homogeneous = |row: &[Integer]| {
            let mut result = row.to_vec();
            result[0] = Integer::from(0);
            result
        };
        Self {
            variable_count: self.variable_count,
            equalities: self.equalities.iter().map(|row| homogeneous(row)).collect(),
            inequalities: self
                .inequalities
                .iter()
                .map(|row| homogeneous(row))
                .collect(),
        }
    }

    /// Return all linear forms that vanish on the recession cone.
    ///
    /// An inequality `a d >= 0` is implicit equality exactly when the
    /// homogeneous cone does not intersect `a d >= 1`.  Homogeneity makes
    /// this a complete test: any direction with `a d > 0` can be scaled to
    /// one with `a d >= 1`.
    fn recession_equalities(&self) -> Vec<Vec<Integer>> {
        let cone = self.recession_cone();
        let base = cone.tableau();
        let mut equalities = cone
            .equalities
            .iter()
            .map(|row| row[1..].to_vec())
            .collect::<Vec<_>>();
        for inequality in &cone.inequalities {
            if inequality[1..].iter().all(|coefficient| coefficient == &0) {
                continue;
            }
            let mut probe = base.clone();
            let mut positive = inequality.clone();
            positive[0] = Integer::from(-1);
            probe.add_inequality(&positive);
            if probe.is_empty() {
                equalities.push(inequality[1..].to_vec());
            }
        }
        equalities
    }

    fn transform(&self, transform: &IntMatrix) -> Self {
        assert_eq!(transform.rows(), self.variable_count);
        assert_eq!(transform.columns(), self.variable_count);
        let transform_row = |row: &[Integer]| {
            let mut result = vec![Integer::from(0); 1 + self.variable_count];
            result[0] = row[0].clone();
            for column in 0..self.variable_count {
                for source in 0..self.variable_count {
                    let mut term = row[1 + source].clone();
                    term *= &transform[(source, column)];
                    result[1 + column] += term;
                }
            }
            result
        };
        Self {
            variable_count: self.variable_count,
            equalities: self
                .equalities
                .iter()
                .map(|row| transform_row(row))
                .collect(),
            inequalities: self
                .inequalities
                .iter()
                .map(|row| transform_row(row))
                .collect(),
        }
    }

    /// Project onto the first `bounded_count` transformed coordinates.
    ///
    /// Once all recession-cone equalities have been exposed and moved to
    /// the first coordinates, constraints involving any remaining coordinate
    /// cannot contribute a constraint to this projection.  This is the same
    /// bounded projection used by `isl_basic_set_sample_with_cone`.
    fn bounded_projection(&self, bounded_count: usize) -> Self {
        assert!(bounded_count <= self.variable_count);
        let keep = |row: &&Vec<Integer>| {
            row[1 + bounded_count..]
                .iter()
                .all(|coefficient| coefficient == &0)
        };
        let truncate = |row: &Vec<Integer>| row[..1 + bounded_count].to_vec();
        Self {
            variable_count: bounded_count,
            equalities: self.equalities.iter().filter(keep).map(truncate).collect(),
            inequalities: self
                .inequalities
                .iter()
                .filter(keep)
                .map(truncate)
                .collect(),
        }
    }

    fn plug_bounded(&self, bounded: &[Integer]) -> Self {
        assert!(bounded.len() <= self.variable_count);
        let remaining = self.variable_count - bounded.len();
        let plug = |row: &[Integer]| {
            let mut result = Vec::with_capacity(1 + remaining);
            let mut constant = row[0].clone();
            for (coefficient, value) in row[1..1 + bounded.len()].iter().zip(bounded) {
                let mut term = coefficient.clone();
                term *= value;
                constant += term;
            }
            result.push(constant);
            result.extend_from_slice(&row[1 + bounded.len()..]);
            result
        };
        Self {
            variable_count: remaining,
            equalities: self.equalities.iter().map(|row| plug(row)).collect(),
            inequalities: self.inequalities.iter().map(|row| plug(row)).collect(),
        }
    }

    fn contains(&self, point: &[Integer]) -> bool {
        if point.len() != self.variable_count {
            return false;
        }
        self.equalities
            .iter()
            .all(|row| evaluate_integer(row, point) == 0)
            && self
                .inequalities
                .iter()
                .all(|row| evaluate_integer(row, point) >= 0)
    }
}

fn evaluate_integer(row: &[Integer], point: &[Integer]) -> Integer {
    let mut value = row[0].clone();
    for (coefficient, coordinate) in row[1..].iter().zip(point) {
        let mut term = coefficient.clone();
        term *= coordinate;
        value += term;
    }
    value
}

fn ceil(value: &Rational) -> Integer {
    value.numer().clone().div_ceil(value.denom().clone())
}

fn floor(value: &Rational) -> Integer {
    value.numer().clone().div_floor(value.denom().clone())
}

/// Branch on a fractional coordinate of a bounded rational polyhedron.
/// Each branch excludes the current fractional slab.  Boundedness therefore
/// makes the search tree finite without imposing an implementation-defined
/// coordinate limit.
fn bounded_integer_sample(tableau: Tableau) -> Option<Vec<Integer>> {
    if tableau.is_empty() {
        return None;
    }
    if let Some(sample) = tableau.integer_sample() {
        return Some(sample);
    }
    let rational_sample = tableau.sample();
    let (variable, value) = rational_sample
        .iter()
        .enumerate()
        .find(|(_, value)| value.denom() != &1)
        .expect("non-integral tableau has no fractional coordinate");
    let lower_integer = floor(value);
    let upper_integer = ceil(value);

    let mut lower_half = tableau.clone();
    let mut upper_bound = vec![Integer::from(0); 1 + tableau.variable_count()];
    upper_bound[0] = lower_integer;
    upper_bound[1 + variable] = Integer::from(-1);
    lower_half.add_inequality(&upper_bound);
    if let Some(sample) = bounded_integer_sample(lower_half) {
        return Some(sample);
    }

    let mut upper_half = tableau;
    let mut lower_bound = vec![Integer::from(0); 1 + upper_half.variable_count()];
    lower_bound[0] = -upper_integer;
    lower_bound[1 + variable] = Integer::from(1);
    upper_half.add_inequality(&lower_bound);
    bounded_integer_sample(upper_half)
}

fn equality_matrix(equalities: &[Vec<Integer>], columns: usize) -> IntMatrix {
    if equalities.is_empty() {
        return IntMatrix::zero(0, columns);
    }
    IntMatrix::from_rows(equalities.iter().cloned())
}

/// Find an integer point in a polyhedron whose recession cone is
/// full-dimensional.
///
/// A rational point `v` defines the contained affine cone `v + C`.  Shift
/// each cone constraint far enough that the unit cube at any feasible point
/// lies in `v + C`; then the coordinate-wise ceiling of a rational sample is
/// an integer point in the original polyhedron.  This is the construction in
/// `isl_sample.c:753-869`.
fn full_dimensional_sample(polyhedron: &IntegerPolyhedron) -> Option<Vec<Integer>> {
    if polyhedron.variable_count == 0 {
        return polyhedron.contains(&[]).then(Vec::new);
    }
    let tableau = polyhedron.tableau();
    if tableau.is_empty() {
        return None;
    }
    if let Some(sample) = tableau.integer_sample() {
        return Some(sample);
    }
    let rational = tableau.sample();
    let cone = polyhedron.recession_cone();
    debug_assert!(
        cone.equalities
            .iter()
            .all(|row| { row[1..].iter().all(|coefficient| coefficient == &0) })
    );

    let mut shifted = IntegerPolyhedron {
        variable_count: polyhedron.variable_count,
        equalities: Vec::new(),
        inequalities: Vec::with_capacity(cone.inequalities.len()),
    };
    for inequality in &cone.inequalities {
        let mut inner = Rational::from((0, 1));
        let mut negative_sum = Integer::from(0);
        for (coefficient, coordinate) in inequality[1..].iter().zip(&rational) {
            inner += Rational::from(coefficient) * coordinate;
            if coefficient < &0 {
                negative_sum += coefficient;
            }
        }
        let mut row = Vec::with_capacity(1 + polyhedron.variable_count);
        row.push(negative_sum - ceil(&inner));
        row.extend_from_slice(&inequality[1..]);
        shifted.inequalities.push(row);
    }
    let shifted_tableau = shifted.tableau();
    if shifted_tableau.is_empty() {
        return None;
    }
    let sample = shifted_tableau
        .sample()
        .iter()
        .map(ceil)
        .collect::<Vec<_>>();
    debug_assert!(polyhedron.contains(&sample));
    Some(sample)
}

/// Exact integer sample of a native basic map.
///
/// This follows isl's bounded/unbounded decomposition: expose equalities of
/// the recession cone, use a unimodular Hermite transform to place bounded
/// directions first, solve the bounded projection by finite branch-and-bound,
/// and round inside the remaining full-dimensional affine cone.
pub(crate) fn integer_sample(map: &BasicMapData) -> Option<IntVec> {
    let mut normalized = map.clone();
    normalized.normalize();
    if normalized.is_plain_empty() {
        return None;
    }
    let polyhedron = IntegerPolyhedron::from_basic_map(&normalized);
    let initial = polyhedron.tableau();
    if initial.is_empty() {
        return None;
    }
    if let Some(sample) = initial.integer_sample() {
        return Some(IntVec::from_values(sample));
    }

    let recession_equalities = polyhedron.recession_equalities();
    let equality_matrix = equality_matrix(&recession_equalities, polyhedron.variable_count);
    let bounded_count = equality_matrix.rank();
    let decomposition = equality_matrix.left_hermite(false, true, false);
    let transform = decomposition
        .right
        .expect("Hermite right transform was requested");
    debug_assert!((bounded_count..polyhedron.variable_count).all(|column| {
        (0..decomposition.form.rows()).all(|row| decomposition.form[(row, column)] == 0)
    }));

    let transformed = polyhedron.transform(&transform);
    let bounded = transformed.bounded_projection(bounded_count);
    let bounded_sample = bounded_integer_sample(bounded.tableau())?;
    debug_assert!(bounded.contains(&bounded_sample));

    let residual = transformed.plug_bounded(&bounded_sample);
    let residual_sample = full_dimensional_sample(&residual)?;
    let mut transformed_sample = bounded_sample;
    transformed_sample.extend(residual_sample);
    debug_assert!(transformed.contains(&transformed_sample));

    let transformed_vector = IntVec::from_values(transformed_sample);
    let sample = transform.multiply_vec(&transformed_vector);
    debug_assert!(polyhedron.contains(sample.as_slice()));
    Some(sample)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum IntegerLpResult {
    Empty,
    Unbounded,
    Optimal { value: Integer, sample: IntVec },
}

/// Minimize an integral affine objective over the integer points of `map`.
///
/// The rational optimum supplies an exact lower bound.  Integer feasibility
/// then narrows the finite interval between that bound and any integer sample.
/// A rationally unbounded objective is integer-unbounded whenever the integer
/// set is nonempty because a rational recession direction can be scaled to an
/// integral direction.
pub(crate) fn minimize_integer(map: &BasicMapData, objective: &[Integer]) -> IntegerLpResult {
    assert_eq!(
        objective.len(),
        1 + map.total_dimension(),
        "ILP objective has incompatible dimensions"
    );
    let Some(mut best_sample) = integer_sample(map) else {
        return IntegerLpResult::Empty;
    };
    let mut relaxation = Tableau::from_basic_map(map);
    let mut lower = match relaxation.minimize(objective) {
        RationalLpResult::Empty => return IntegerLpResult::Empty,
        RationalLpResult::Unbounded => return IntegerLpResult::Unbounded,
        RationalLpResult::Optimal(value) => ceil(&value),
    };
    let mut upper = evaluate_integer(objective, best_sample.as_slice());

    while lower < upper {
        let mut midpoint = lower.clone();
        midpoint += &upper;
        midpoint = midpoint.div_floor(Integer::from(2));

        let mut restricted = map.clone();
        let mut bound = objective
            .iter()
            .map(|coefficient| -coefficient.clone())
            .collect::<Vec<_>>();
        bound[0] += &midpoint;
        restricted.add_inequality(IntVec::from_values(bound));
        if let Some(sample) = integer_sample(&restricted) {
            upper = evaluate_integer(objective, sample.as_slice());
            best_sample = sample;
        } else {
            lower = midpoint + 1;
        }
    }
    debug_assert_eq!(evaluate_integer(objective, best_sample.as_slice()), lower);
    IntegerLpResult::Optimal {
        value: lower,
        sample: best_sample,
    }
}

pub(crate) fn maximize_integer(map: &BasicMapData, objective: &[Integer]) -> IntegerLpResult {
    let negated = objective
        .iter()
        .map(|coefficient| -coefficient.clone())
        .collect::<Vec<_>>();
    match minimize_integer(map, &negated) {
        IntegerLpResult::Optimal { value, sample } => IntegerLpResult::Optimal {
            value: -value,
            sample,
        },
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Context, Space};

    fn int_vec(values: &[i32]) -> IntVec {
        IntVec::from_values(values.iter().copied().map(Integer::from))
    }

    fn map(variable_count: usize) -> BasicMapData {
        let context = Context::new();
        BasicMapData::universe(Space::set(&context, 0, variable_count))
    }

    fn assert_sample(map: &BasicMapData, sample: &IntVec) {
        let polyhedron = IntegerPolyhedron::from_basic_map(map);
        assert!(polyhedron.contains(sample.as_slice()));
    }

    #[test]
    fn bounded_fractional_equality_has_no_integer_sample() {
        let mut map = map(1);
        map.add_equality(int_vec(&[-1, 2]));
        assert!(integer_sample(&map).is_none());
    }

    #[test]
    fn bounded_branching_finds_lattice_point() {
        let mut map = map(2);
        map.add_inequality(int_vec(&[-1, 2, 0]));
        map.add_inequality(int_vec(&[-1, 0, 2]));
        map.add_inequality(int_vec(&[5, -1, -1]));
        let sample = integer_sample(&map).expect("bounded triangle has integer points");
        assert_sample(&map, &sample);
    }

    #[test]
    fn unbounded_fractional_strip_is_integer_empty() {
        let mut map = map(2);
        map.add_inequality(int_vec(&[-1, 5, -5]));
        map.add_inequality(int_vec(&[4, -5, 5]));
        assert!(integer_sample(&map).is_none());
    }

    #[test]
    fn unbounded_affine_lattice_is_sampled() {
        let mut map = map(2);
        map.add_equality(int_vec(&[-1, 1, -2]));
        let sample = integer_sample(&map).expect("affine lattice is nonempty");
        assert_sample(&map, &sample);
    }

    #[test]
    fn incompatible_unbounded_affine_lattice_is_empty() {
        let mut map = map(2);
        map.add_equality(int_vec(&[-1, 2, -4]));
        assert!(integer_sample(&map).is_none());
    }

    #[test]
    fn full_dimensional_cone_rounding_returns_valid_point() {
        let mut map = map(2);
        map.add_inequality(int_vec(&[-1, 2, -2]));
        map.add_inequality(int_vec(&[-1, 0, 3]));
        let sample = integer_sample(&map).expect("unbounded wedge has integer points");
        assert_sample(&map, &sample);
    }
    #[test]
    fn integer_optimization_closes_rational_integrality_gap() {
        let mut map = map(1);
        map.add_inequality(int_vec(&[-1, 2]));
        map.add_inequality(int_vec(&[5, -1]));
        let objective = line_objective(&[0, 1]);
        let IntegerLpResult::Optimal { value, sample } = minimize_integer(&map, &objective) else {
            panic!("bounded integer minimum was not returned");
        };
        assert_eq!(value, 1);
        assert_eq!(sample.as_slice(), &[Integer::from(1)]);
        assert_eq!(
            maximize_integer(&map, &objective),
            IntegerLpResult::Optimal {
                value: Integer::from(5),
                sample: IntVec::from_values([Integer::from(5)]),
            }
        );
    }

    #[test]
    fn integer_optimization_reports_empty_and_unbounded() {
        let mut empty = map(1);
        empty.add_equality(int_vec(&[-1, 2]));
        assert_eq!(
            minimize_integer(&empty, &line_objective(&[0, 1])),
            IntegerLpResult::Empty
        );

        let mut unbounded = map(1);
        unbounded.add_inequality(int_vec(&[0, 1]));
        assert_eq!(
            maximize_integer(&unbounded, &line_objective(&[0, 1])),
            IntegerLpResult::Unbounded
        );
    }

    fn line_objective(values: &[i32]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    #[test]
    fn bounded_small_systems_match_exhaustive_lattice_search() {
        for equality in [false, true] {
            for constant in -2..=2 {
                for x_coefficient in -2..=2 {
                    for y_coefficient in -2..=2 {
                        let mut system = map(2);
                        system.add_inequality(int_vec(&[2, 1, 0]));
                        system.add_inequality(int_vec(&[2, -1, 0]));
                        system.add_inequality(int_vec(&[2, 0, 1]));
                        system.add_inequality(int_vec(&[2, 0, -1]));
                        let row = int_vec(&[constant, x_coefficient, y_coefficient]);
                        if equality {
                            system.add_equality(row);
                        } else {
                            system.add_inequality(row);
                        }

                        let expected = (-2..=2).any(|x| {
                            (-2..=2).any(|y| {
                                let value = constant + x_coefficient * x + y_coefficient * y;
                                if equality { value == 0 } else { value >= 0 }
                            })
                        });
                        let sample = integer_sample(&system);
                        assert_eq!(
                            sample.is_some(),
                            expected,
                            "mismatch for equality={equality}, row=[{constant}, {x_coefficient}, {y_coefficient}]"
                        );
                        if let Some(sample) = sample {
                            assert_sample(&system, &sample);
                        }
                    }
                }
            }
        }
    }
}
