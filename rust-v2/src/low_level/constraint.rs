//! Standalone exact affine constraints.

use std::cmp::Ordering;
use std::fmt;
use std::fmt::Write as _;
use std::ops::{Bound, Range, RangeBounds};

use crate::aff::Aff;
use crate::private::coeff::DenseMatrix;
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::int::Integer;
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::{
    ConstraintDim, Context, Dyn, IntoVal, LocalSpace, LocalSpaceDim, Space, TupleSpec, Val,
};

/// Whether a constraint is an equality or a nonnegative inequality.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ConstraintKind {
    Equality,
    Inequality,
}

/// One equality or nonnegative inequality over a local space.
#[must_use]
pub struct Constraint {
    handle: CowHandle<ConstraintData>,
}

struct ConstraintData {
    kind: ConstraintKind,
    local_space: LocalSpace,
    coefficients: DenseMatrix,
}

impl CloneForWrite for ConstraintData {
    fn clone_for_write(&self) -> Self {
        Self {
            kind: self.kind,
            local_space: self.local_space.clone(),
            coefficients: self.coefficients.clone(),
        }
    }
}

impl Constraint {
    /// Constructs the zero equality over `space`.
    pub fn equality(space: LocalSpace) -> Constraint {
        Self::zero(ConstraintKind::Equality, space)
    }

    /// Constructs the zero nonnegative inequality over `space`.
    pub fn inequality(space: LocalSpace) -> Constraint {
        Self::zero(ConstraintKind::Inequality, space)
    }

    pub(crate) fn from_row(
        kind: ConstraintKind,
        local_space: LocalSpace,
        row: &[Integer],
    ) -> Constraint {
        assert_eq!(
            row.len(),
            local_space.layout().constraint_cols(),
            "constraint row does not match local space"
        );
        Self {
            handle: CowHandle::new(ConstraintData {
                kind,
                local_space,
                coefficients: DenseMatrix::from_data(1, row.len(), row.to_vec()),
            }),
        }
    }

    pub(crate) fn kind(&self) -> ConstraintKind {
        self.data().kind
    }

    pub(crate) fn row(&self) -> &[Integer] {
        self.data().coefficients.row(0)
    }

    pub(crate) fn write_expression<W: fmt::Write + ?Sized>(
        &self,
        sink: &mut FormatSink<'_, W>,
    ) -> fmt::Result {
        crate::aff::structural::write_linear_affine_expression(
            &self.aff(),
            self.dim(ConstraintDim::Div),
            sink,
        )?;
        sink.write_str(if self.is_equality() { " = 0" } else { " >= 0" })
    }

    /// Returns the retaining context.
    pub fn ctx(&self) -> &Context {
        self.data().local_space.ctx()
    }

    /// Writes the C `isl_constraint_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns whether this is an equality.
    pub fn is_equality(&self) -> bool {
        self.data().kind == ConstraintKind::Equality
    }

    /// Returns the selected dimension count.
    pub fn dim(&self, dim: ConstraintDim) -> usize {
        self.range(dim).len()
    }

    /// Returns the total ordinary and local-division dimension count.
    pub fn total_dim(&self) -> usize {
        self.row().len() - 1
    }

    /// Returns one exact integral coefficient.
    pub fn coefficient(&self, dim: ConstraintDim, pos: usize) -> Val {
        let column = self.column(dim, pos);
        crate::low_level::vec::integer_to_val(self.ctx(), &self.row()[column])
    }

    /// Returns the exact integral constant.
    pub fn constant(&self) -> Val {
        crate::low_level::vec::integer_to_val(self.ctx(), &self.row()[0])
    }

    /// Replaces one coefficient with an exact integer.
    pub fn set_coefficient(
        mut self,
        dim: ConstraintDim,
        pos: usize,
        value: impl IntoVal,
    ) -> Constraint {
        let column = self.column(dim, pos);
        let value = value.into_val(self.ctx());
        let value = crate::low_level::vec::integer_from_val(self.ctx(), value);
        self.handle
            .make_mut()
            .coefficients
            .set_element(0, column, &value);
        self
    }

    /// Replaces the constant with an exact integer.
    pub fn set_constant(mut self, value: impl IntoVal) -> Constraint {
        let value = value.into_val(self.ctx());
        let value = crate::low_level::vec::integer_from_val(self.ctx(), value);
        self.handle
            .make_mut()
            .coefficients
            .set_element(0, 0, &value);
        self
    }

    /// Returns one stored ordinary dimension name.
    pub fn dim_name(&self, dim: ConstraintDim, pos: usize) -> Option<&str> {
        match self.local_dim(dim) {
            LocalSpaceDim::Div => {
                assert!(pos < self.dim(dim), "constraint dimension is out of bounds");
                None
            }
            dim => self.data().local_space.dim_name(dim, pos),
        }
    }

    /// Returns whether the selected dimensions occur directly or through active divisions.
    pub fn involves_dims(&self, dim: ConstraintDim, range: impl RangeBounds<usize>) -> bool {
        let range = normalize_range(range, self.dim(dim));
        let columns = self.range(dim);
        if self.row()[columns.start + range.start..columns.start + range.end]
            .iter()
            .any(|value| !value.is_zero())
        {
            return true;
        }
        let mut active = vec![false; self.dim(ConstraintDim::Div)];
        for div in (0..active.len()).rev() {
            let coefficient = &self.row()[self.range(ConstraintDim::Div).start + div];
            active[div] |= !coefficient.is_zero();
            if active[div] {
                let definition = self.data().local_space.division_table().row(div);
                for earlier in 0..div {
                    if !definition[self.range(ConstraintDim::Div).start + 1 + earlier].is_zero() {
                        active[earlier] = true;
                    }
                }
            }
        }
        active.into_iter().enumerate().any(|(div, active)| {
            active && {
                let definition = self.data().local_space.division_table().row(div);
                definition[columns.start + 1 + range.start..columns.start + 1 + range.end]
                    .iter()
                    .any(|value| !value.is_zero())
            }
        })
    }

    /// Returns an owned clone of the local space.
    pub fn local_space(&self) -> LocalSpace {
        self.data().local_space.clone()
    }

    /// Returns an owned clone of the ambient space.
    pub fn space(&self) -> Space {
        self.data().local_space.space()
    }

    /// Returns the constraint expression `f` from `f = 0` or `f >= 0`.
    pub fn aff(&self) -> Aff<Dyn> {
        let mut row = Vec::with_capacity(self.row().len() + 1);
        row.push(Integer::one());
        row.extend_from_slice(self.row());
        let local_space = if self.data().local_space.is_set() {
            self.data().local_space.clone()
        } else {
            self.data().local_space.clone().wrap()
        };
        Aff::from_local_row(local_space, row)
    }

    /// Solves this set-shaped constraint for one dimension.
    pub fn bound(&self, dim: ConstraintDim, pos: usize) -> Aff<Dyn> {
        assert!(
            self.data().local_space.is_set(),
            "constraint bounds require a set-shaped local space"
        );
        let column = self.column(dim, pos);
        let coefficient = self.row()[column].clone();
        assert!(
            !coefficient.is_zero(),
            "constraint does not define a bound on the selected dimension"
        );
        let mut row = Vec::with_capacity(self.row().len() + 1);
        let mut denominator = coefficient.clone();
        if denominator.sign() == Ordering::Less {
            denominator.neg_assign();
            row.push(denominator);
            row.extend_from_slice(self.row());
        } else {
            row.push(denominator);
            row.extend(self.row().iter().map(|value| {
                let mut value = value.clone();
                value.neg_assign();
                value
            }));
        }
        row[column + 1].assign_i64(0);
        Aff::from_local_row_normalized(self.data().local_space.clone(), row)
    }

    /// Returns one local division as an affine expression.
    pub fn div(&self, pos: usize) -> Aff<Dyn> {
        if self.data().local_space.is_set() {
            self.data().local_space.div(pos)
        } else {
            self.data().local_space.clone().wrap().div(pos)
        }
    }

    /// Returns whether this is one of the two defining floor inequalities.
    pub fn is_div_constraint(&self) -> bool {
        if self.is_equality() {
            return false;
        }
        let divs = self.range(ConstraintDim::Div);
        for div in 0..divs.len() {
            let definition = self.data().local_space.division_table().row(div);
            if definition[0].is_zero() {
                continue;
            }
            let coefficient = &self.row()[divs.start + div];
            if coefficient.is_zero() {
                continue;
            }
            let positive = coefficient == &definition[0];
            let negative = {
                let mut value = definition[0].clone();
                value.neg_assign();
                coefficient == &value
            };
            if !positive && !negative {
                continue;
            }
            let prior_matches = self.row()[1..divs.start + div]
                .iter()
                .zip(&definition[2..divs.start + div + 1])
                .all(|(actual, expected)| {
                    if negative {
                        actual == expected
                    } else {
                        let mut negated = expected.clone();
                        negated.neg_assign();
                        actual == &negated
                    }
                });
            if !prior_matches
                || self.row()[divs.start + div + 1..]
                    .iter()
                    .any(|value| !value.is_zero())
            {
                continue;
            }
            let constant_matches = if negative {
                self.row()[0] == definition[1]
            } else {
                let mut expected = definition[0].clone();
                expected.add_i64_assign(-1);
                expected.sub_assign(&definition[1]);
                self.row()[0] == expected
            };
            if constant_matches {
                return true;
            }
        }
        false
    }

    /// Returns whether this is a syntactic lower bound on one dimension.
    pub fn is_lower_bound(&self, dim: ConstraintDim, pos: usize) -> bool {
        self.row()[self.column(dim, pos)].sign() == Ordering::Greater
    }

    /// Returns whether this is a syntactic upper bound on one dimension.
    pub fn is_upper_bound(&self, dim: ConstraintDim, pos: usize) -> bool {
        self.row()[self.column(dim, pos)].sign() == Ordering::Less
    }

    /// Negates a non-equality constraint using the integer-complement rule.
    pub fn negate(mut self) -> Constraint {
        assert!(
            !self.is_equality(),
            "an equality cannot be negated as one basic constraint"
        );
        let row = self.handle.make_mut().coefficients.row_mut(0);
        for value in row.iter_mut() {
            value.neg_assign();
        }
        row[0].add_i64_assign(-1);
        self
    }

    /// Compares local spaces, last involved dimensions, and complete rows.
    pub fn plain_cmp(&self, other: &Constraint) -> Ordering {
        self.data()
            .local_space
            .structural_cmp(&other.data().local_space)
            .then_with(|| {
                self.row()[1..]
                    .iter()
                    .rposition(|value| !value.is_zero())
                    .cmp(&other.row()[1..].iter().rposition(|value| !value.is_zero()))
            })
            .then_with(|| self.row().cmp(other.row()))
    }

    /// Compares local spaces and absolute final nonzero coefficients.
    pub fn cmp_last_non_zero(&self, other: &Constraint) -> Ordering {
        self.data()
            .local_space
            .structural_cmp(&other.data().local_space)
            .then_with(|| {
                let left = self.row()[1..].iter().rposition(|value| !value.is_zero());
                let right = other.row()[1..].iter().rposition(|value| !value.is_zero());
                left.cmp(&right).then_with(|| match (left, right) {
                    (None, None) => Ordering::Equal,
                    (Some(left), Some(right)) => {
                        self.row()[1 + left].cmp_abs(&other.row()[1 + right])
                    }
                    _ => unreachable!(),
                })
            })
    }

    /// Tests equality kind, local space, and exact coefficient row.
    pub fn is_equal(&self, other: &Constraint) -> bool {
        self.data().kind == other.data().kind
            && self.data().local_space.is_equal(&other.data().local_space)
            && self.row() == other.row()
    }

    fn zero(kind: ConstraintKind, space: LocalSpace) -> Constraint {
        let cols = space.layout().constraint_cols();
        Self {
            handle: CowHandle::new(ConstraintData {
                kind,
                local_space: space,
                coefficients: DenseMatrix::zero(1, cols),
            }),
        }
    }

    fn data(&self) -> &ConstraintData {
        self.handle.get()
    }

    fn range(&self, dim: ConstraintDim) -> Range<usize> {
        let layout = self.data().local_space.layout();
        match dim {
            ConstraintDim::Param => layout.parameters(),
            ConstraintDim::In => layout.input_or_set(),
            ConstraintDim::Out => {
                assert!(
                    self.data().local_space.space().is_map(),
                    "output dimensions require a map-shaped local space"
                );
                layout.output()
            }
            ConstraintDim::Div => layout.divisions(),
        }
    }

    fn column(&self, dim: ConstraintDim, pos: usize) -> usize {
        let range = self.range(dim);
        assert!(pos < range.len(), "constraint dimension is out of bounds");
        range.start + pos
    }

    fn local_dim(&self, dim: ConstraintDim) -> LocalSpaceDim {
        match dim {
            ConstraintDim::Param => LocalSpaceDim::Param,
            ConstraintDim::In if self.data().local_space.is_set() => LocalSpaceDim::Set,
            ConstraintDim::In => LocalSpaceDim::In,
            ConstraintDim::Out => LocalSpaceDim::Out,
            ConstraintDim::Div => LocalSpaceDim::Div,
        }
    }
}

impl Clone for Constraint {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl DefaultFormat for Constraint {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        self.data()
            .local_space
            .write_constraint(sink, |sink| self.write_expression(sink))
    }
}

impl fmt::Display for Constraint {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl fmt::Debug for Constraint {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Constraint(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

/// Constructs the equality `aff = 0`.
pub fn equality_from_aff<S: TupleSpec>(aff: Aff<S>) -> Constraint {
    Constraint::from_row(
        ConstraintKind::Equality,
        aff.domain_local_space(),
        &aff.coefficient_row()[1..],
    )
}

/// Constructs the nonnegative inequality `aff >= 0`.
pub fn inequality_from_aff<S: TupleSpec>(aff: Aff<S>) -> Constraint {
    Constraint::from_row(
        ConstraintKind::Inequality,
        aff.domain_local_space(),
        &aff.coefficient_row()[1..],
    )
}

fn normalize_range(range: impl RangeBounds<usize>, len: usize) -> Range<usize> {
    let start = match range.start_bound() {
        Bound::Unbounded => 0,
        Bound::Included(&value) => value,
        Bound::Excluded(_) => panic!("excluded range starts are not supported"),
    };
    let end = match range.end_bound() {
        Bound::Unbounded => len,
        Bound::Excluded(&value) => value,
        Bound::Included(&value) => value
            .checked_add(1)
            .expect("inclusive range end overflows usize"),
    };
    assert!(
        start <= end && end <= len,
        "dimension range is out of bounds"
    );
    start..end
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    use super::*;
    use crate::private::coeff::DenseMatrix;
    use crate::private::int::Integer;
    use crate::{Parse, Space};

    assert_not_impl_any!(Constraint: Send, Sync, PartialEq);

    fn integers(values: &[i64]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    #[test]
    fn floor_constraints_bounds_and_cow_match_integer_semantics() {
        let context = Context::new();
        let local = LocalSpace::from_divisions(
            Space::parse(&context, "{ [i] }").unwrap(),
            DenseMatrix::from_data(1, 4, integers(&[2, 1, 1, 0])),
        );
        let lower = Constraint::from_row(
            ConstraintKind::Inequality,
            local.clone(),
            &integers(&[1, 1, -2]),
        );
        let upper = Constraint::from_row(
            ConstraintKind::Inequality,
            local.clone(),
            &integers(&[0, -1, 2]),
        );
        assert!(lower.is_div_constraint());
        assert!(upper.is_div_constraint());
        assert!(lower.is_lower_bound(ConstraintDim::In, 0));
        assert!(upper.is_upper_bound(ConstraintDim::In, 0));

        let equality =
            Constraint::from_row(ConstraintKind::Equality, local, &integers(&[1, 1, -2]));
        assert!(!equality.is_div_constraint());
        assert_eq!(
            lower
                .bound(ConstraintDim::In, 0)
                .coefficient(crate::AffCoeffDim::Div, 0),
            Val::from_i64(&context, 2)
        );

        let allocations = measure(|| {
            let _ = black_box(lower.clone());
        });
        assert_eq!(allocations.count_total, 0);
        let branch = lower.clone().set_constant(7);
        assert!(!lower.handle.ptr_eq(&branch.handle));
        assert_eq!(lower.constant(), Val::one(&context));
        assert_eq!(branch.constant(), Val::from_i64(&context, 7));
        assert_eq!(
            lower.clone().negate().constant(),
            Val::from_i64(&context, -2)
        );
    }

    #[test]
    fn comparison_predicates_match_the_c_rows_exactly() {
        let context = Context::new();
        let local = LocalSpace::from(Space::parse(&context, "{ [i] }").unwrap());
        let equality = Constraint::equality(local.clone())
            .set_constant(3)
            .set_coefficient(ConstraintDim::In, 0, -2);
        let inequality = Constraint::inequality(local.clone())
            .set_constant(3)
            .set_coefficient(ConstraintDim::In, 0, -2);
        assert_eq!(equality.plain_cmp(&inequality), Ordering::Equal);
        assert!(!equality.is_equal(&inequality));

        let first_constant = Constraint::equality(local.clone()).set_constant(1);
        let second_constant = Constraint::equality(local.clone()).set_constant(5);
        assert_eq!(
            first_constant.cmp_last_non_zero(&second_constant),
            Ordering::Equal
        );
        assert_eq!(first_constant.plain_cmp(&second_constant), Ordering::Less);

        let unit = Constraint::equality(local.clone()).set_coefficient(ConstraintDim::In, 0, 1);
        assert_eq!(equality.cmp_last_non_zero(&unit), Ordering::Greater);

        let wider = Constraint::equality(LocalSpace::from(
            Space::parse(&context, "{ [i, j] }").unwrap(),
        ));
        assert_eq!(first_constant.plain_cmp(&wider), Ordering::Less);
        assert!(!first_constant.is_equal(&wider));
    }
}
