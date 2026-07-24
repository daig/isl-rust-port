//! Final affine and multi-affine representations.

use std::cmp::Ordering;
use std::marker::PhantomData;
use std::ops::{Bound, Range, RangeBounds};

use crate::low_level::IntVec;
use crate::private::coeff::DenseMatrix;
use crate::private::composite::multi::MultiData;
use crate::private::int::Integer;
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::private::typed_handle::TypedMapHandle;
use crate::space::reorder::ReorderingPlan;
use crate::{
    AffCoeffDim, Anonymous, BasicMap, BasicSet, Context, Dyn, Id, IntoIdArg, IntoName, IntoVal,
    LocalSpace, LocalSpaceDim, Map, MapDim, MapSpace, MultiVal, Pair, Point, Set, SetDim, SetSpace,
    Space, SpaceDim, SpaceTuple, TupleSpec, Val,
};

/// One exact rational quasi-affine expression over tuple `S`.
#[must_use]
pub struct Aff<S: TupleSpec = Dyn> {
    pub(crate) handle: CowHandle<AffData>,
    invariant: PhantomData<fn(S) -> S>,
}

pub(crate) struct AffData {
    local_space: LocalSpace,
    coefficients: IntVec,
}

/// A tuple of affine expressions defining a map from `D` to `R`.
#[must_use]
pub struct MultiAff<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    pub(crate) handle: TypedMapHandle<D, R, MultiData<Aff<Dyn>>>,
}

impl CloneForWrite for AffData {
    fn clone_for_write(&self) -> Self {
        Self {
            local_space: self.local_space.clone(),
            coefficients: self.coefficients.clone(),
        }
    }
}

impl<S: TupleSpec> Aff<S> {
    pub(crate) fn from_local_row(local_space: LocalSpace, row: Vec<Integer>) -> Self {
        assert!(
            local_space.is_set(),
            "affine expressions require a set-shaped local space"
        );
        let _ = SetSpace::<S>::from_valid_space(local_space.space());
        assert_eq!(
            row.len(),
            local_space.layout().division_cols(),
            "affine coefficient row does not match its local space"
        );
        let coefficients =
            IntVec::from_matrix(local_space.ctx(), DenseMatrix::from_data(1, row.len(), row));
        Self {
            handle: CowHandle::new(AffData {
                local_space,
                coefficients,
            }),
            invariant: PhantomData,
        }
    }

    pub(crate) fn from_local_row_normalized(local_space: LocalSpace, row: Vec<Integer>) -> Self {
        let mut result = Self::from_local_row(local_space, row);
        result.normalize();
        result
    }

    pub(crate) fn erase(self) -> Aff<Dyn> {
        Aff {
            handle: self.handle,
            invariant: PhantomData,
        }
    }

    pub(crate) fn retag<T: TupleSpec>(self) -> Aff<T> {
        let _ = SetSpace::<T>::from_valid_space(self.data().local_space.space());
        Aff {
            handle: self.handle,
            invariant: PhantomData,
        }
    }

    pub(crate) fn coefficient_row(&self) -> &[Integer] {
        self.data().coefficients.matrix().row(0)
    }

    pub(crate) fn local_space_ref(&self) -> &LocalSpace {
        &self.data().local_space
    }

    pub(crate) fn structural_cmp(&self, other: &Aff<S>) -> Ordering {
        self.data()
            .local_space
            .structural_cmp(&other.data().local_space)
            .then_with(|| {
                self.coefficient_row()[1..]
                    .iter()
                    .rposition(|value| !value.is_zero())
                    .cmp(
                        &other.coefficient_row()[1..]
                            .iter()
                            .rposition(|value| !value.is_zero()),
                    )
            })
            .then_with(|| self.coefficient_row().cmp(other.coefficient_row()))
    }

    pub(crate) fn align_to_local(mut self, target: LocalSpace) -> Aff<S> {
        if self.data().local_space.has_same_structure(&target) {
            return self;
        }
        let (merged, left, _) = self
            .data()
            .local_space
            .clone()
            .merge_with_expansions(target.clone());
        assert!(
            merged.has_same_structure(&target),
            "target local space does not contain all affine divisions"
        );
        self.expand_local_space(target, &left);
        self
    }

    /// Returns the retaining context.
    pub fn ctx(&self) -> &Context {
        self.data().local_space.ctx()
    }

    /// Writes the C `isl_aff_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns the selected coefficient dimension count.
    pub fn dim(&self, dim: AffCoeffDim) -> usize {
        match dim {
            AffCoeffDim::Param => self.data().local_space.dim(LocalSpaceDim::Param),
            AffCoeffDim::In => self.data().local_space.dim(LocalSpaceDim::Set),
            AffCoeffDim::Div => self.data().local_space.dim(LocalSpaceDim::Div),
        }
    }

    /// Returns the total parameter, domain, and local-division count.
    pub fn total_dim(&self) -> usize {
        self.dim(AffCoeffDim::Param) + self.dim(AffCoeffDim::In) + self.dim(AffCoeffDim::Div)
    }

    /// Returns one exact rational coefficient.
    pub fn coefficient(&self, dim: AffCoeffDim, pos: usize) -> Val {
        let column = self.column(dim, pos);
        self.value_from_numerator(&self.coefficient_row()[column])
    }

    /// Returns the sign of one exact rational coefficient.
    pub fn coefficient_sign(&self, dim: AffCoeffDim, pos: usize) -> Ordering {
        self.coefficient_row()[self.column(dim, pos)].sign()
    }

    /// Returns the exact rational constant.
    pub fn constant(&self) -> Val {
        self.value_from_numerator(&self.coefficient_row()[1])
    }

    /// Returns the positive homogeneous denominator, or NaN for a NaN expression.
    pub fn denominator(&self) -> Val {
        if self.is_nan() {
            return Val::nan(self.ctx());
        }
        crate::low_level::vec::integer_to_val(self.ctx(), &self.coefficient_row()[0])
    }

    /// Returns whether this expression is NaN.
    pub fn is_nan(&self) -> bool {
        self.coefficient_row()[0].is_zero() && self.coefficient_row()[1].is_zero()
    }

    /// Returns whether every nonconstant coefficient is zero.
    pub fn is_constant(&self) -> bool {
        self.coefficient_row()[2..].iter().all(Integer::is_zero)
    }

    /// Returns whether this is exactly zero.
    pub fn plain_is_zero(&self) -> bool {
        !self.is_nan() && self.coefficient_row()[1..].iter().all(Integer::is_zero)
    }

    /// Compares local spaces and the normalized homogeneous row.
    pub fn plain_is_equal(&self, other: &Aff<S>) -> bool {
        !self.is_nan()
            && !other.is_nan()
            && self.data().local_space.is_equal(&other.data().local_space)
            && self.coefficient_row() == other.coefficient_row()
    }

    /// Returns the affine domain as a checked set space.
    pub fn domain_space(&self) -> SetSpace<S> {
        SetSpace::from_valid_space(self.data().local_space.space())
    }

    /// Returns an owned clone of the affine domain local space.
    pub fn domain_local_space(&self) -> LocalSpace {
        self.data().local_space.clone()
    }

    /// Returns a map-shaped local space for the scalar function.
    pub fn function_local_space(&self) -> LocalSpace {
        self.data()
            .local_space
            .clone()
            .from_domain()
            .add_dims(LocalSpaceDim::Out, 1)
    }

    /// Returns the complete scalar-function space.
    pub fn space(&self) -> MapSpace<S, Anonymous> {
        let domain = self.domain_space();
        let range_space = domain
            .as_space()
            .clone()
            .params()
            .set_from_params()
            .into_space()
            .insert_dims(SpaceDim::Set, 0, 1);
        MapSpace::from_domain_and_range(domain, SetSpace::from_valid_space(range_space))
    }

    /// Returns one local division as an affine expression.
    pub fn local_div(&self, pos: usize) -> Aff<S> {
        let dynamic = self.data().local_space.div(pos);
        dynamic.retag()
    }

    /// Finds one named parameter or domain dimension.
    pub fn find_dim_by_name(&self, dim: AffCoeffDim, name: &str) -> Option<usize> {
        match dim {
            AffCoeffDim::Param => self
                .data()
                .local_space
                .find_dim_by_name(LocalSpaceDim::Param, name),
            AffCoeffDim::In => self
                .data()
                .local_space
                .find_dim_by_name(LocalSpaceDim::Set, name),
            AffCoeffDim::Div => None,
        }
    }

    /// Returns one stored dimension name.
    pub fn dim_name(&self, dim: AffCoeffDim, pos: usize) -> Option<&str> {
        match dim {
            AffCoeffDim::Param => self.data().local_space.dim_name(LocalSpaceDim::Param, pos),
            AffCoeffDim::In => self.data().local_space.dim_name(LocalSpaceDim::Set, pos),
            AffCoeffDim::Div => {
                assert!(
                    pos < self.dim(dim),
                    "local division position is out of bounds"
                );
                None
            }
        }
    }

    /// Returns whether any selected coefficient is nonzero.
    pub fn involves_dims(&self, dim: AffCoeffDim, range: impl RangeBounds<usize>) -> bool {
        let range = normalize_range(range, self.dim(dim));
        if range.is_empty() {
            return false;
        }
        let ordinary = self.dim(AffCoeffDim::Param) + self.dim(AffCoeffDim::In);
        let divisions = self.dim(AffCoeffDim::Div);
        let mut active = self.coefficient_row()[2..]
            .iter()
            .map(|coefficient| !coefficient.is_zero())
            .collect::<Vec<_>>();
        let table = self.data().local_space.division_table();
        for division in (0..divisions).rev() {
            if !active[ordinary + division] {
                continue;
            }
            for variable in 0..ordinary + division {
                if !table.element(division, 2 + variable).is_zero() {
                    active[variable] = true;
                }
            }
        }
        let start = match dim {
            AffCoeffDim::Param => 0,
            AffCoeffDim::In => self.dim(AffCoeffDim::Param),
            AffCoeffDim::Div => ordinary,
        };
        active[start + range.start..start + range.end]
            .iter()
            .any(|active| *active)
    }

    /// Returns whether this expression uses any local division.
    pub fn involves_locals(&self) -> bool {
        self.dim(AffCoeffDim::Div) != 0
    }

    /// Replaces one rational coefficient.
    pub fn set_coefficient(mut self, dim: AffCoeffDim, pos: usize, value: impl IntoVal) -> Aff<S> {
        let column = self.column(dim, pos);
        let value = value.into_val(self.ctx());
        if self.is_nan() {
            return self;
        }
        assert!(
            value.is_rational(),
            "affine coefficients must be finite rational values"
        );
        self.set_rational_column(column, value);
        self
    }

    /// Adds to one rational coefficient.
    pub fn add_coefficient(self, dim: AffCoeffDim, pos: usize, value: impl IntoVal) -> Aff<S> {
        let value = value.into_val(self.ctx());
        if value.is_zero() {
            return self;
        }
        let column = self.column(dim, pos);
        if self.is_nan() {
            return self;
        }
        assert!(
            value.is_rational(),
            "affine coefficients must be finite rational values"
        );
        let mut result = self;
        result.add_rational_column(column, value);
        result
    }

    /// Replaces the rational constant.
    pub fn set_constant(mut self, value: impl IntoVal) -> Aff<S> {
        let value = value.into_val(self.ctx());
        if self.is_nan() {
            return self;
        }
        assert!(
            value.is_rational(),
            "affine constants must be finite rational values"
        );
        self.set_rational_column(1, value);
        self
    }

    /// Adds to the rational constant.
    pub fn add_constant(self, value: impl IntoVal) -> Aff<S> {
        let value = value.into_val(self.ctx());
        if self.is_nan() || value.is_zero() {
            return self;
        }
        let mut result = self;
        if value.is_nan() {
            result.make_nan();
            return result;
        }
        assert!(
            value.is_rational(),
            "affine constants must be finite rational values or NaN"
        );
        result.add_rational_column(1, value);
        result
    }

    /// Adds another affine expression over the same domain.
    pub fn add(self, other: Aff<S>) -> Aff<S> {
        self.binary_linear(other, false)
    }

    /// Subtracts another affine expression over the same domain.
    pub fn sub(self, other: Aff<S>) -> Aff<S> {
        self.binary_linear(other, true)
    }

    /// Negates every numerator.
    pub fn neg(mut self) -> Aff<S> {
        if !self.is_nan() {
            for value in &mut self.row_mut()[1..] {
                value.neg_assign();
            }
        }
        self
    }

    /// Multiplies by an exact rational scalar.
    pub fn scale(mut self, factor: impl IntoVal) -> Aff<S> {
        let factor = factor.into_val(self.ctx());
        if self.is_nan() {
            return self;
        }
        assert!(
            factor.is_rational(),
            "affine scale factor must be a finite rational value"
        );
        let (numerator, denominator) = rational_parts(self.ctx(), factor);
        self.scale_integer(&numerator);
        self.scale_down_integer(&denominator);
        self
    }

    /// Divides by an exact nonzero rational scalar.
    pub fn scale_down(mut self, divisor: impl IntoVal) -> Aff<S> {
        let divisor = divisor.into_val(self.ctx());
        assert!(
            divisor.is_rational() && divisor.is_positive(),
            "affine scale-down factor must be a positive rational value"
        );
        if self.is_nan() || divisor.is_one() {
            return self;
        }
        let (numerator, denominator) = rational_parts(self.ctx(), divisor);
        self.scale_integer(&denominator);
        self.scale_down_integer(&numerator);
        self
    }

    /// Multiplies two affine expressions when at least one is constant.
    pub fn mul(self, other: Aff<S>) -> Aff<S> {
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        if !other.is_constant() && self.is_constant() {
            return other.mul(self);
        }
        assert!(
            other.is_constant(),
            "affine multiplication requires one constant operand"
        );
        let numerator = other.coefficient_row()[1].clone();
        let denominator = other.coefficient_row()[0].clone();
        let mut result = self;
        result.scale_integer(&numerator);
        result.scale_down_integer(&denominator);
        result
    }

    /// Divides by a constant affine expression.
    pub fn div(self, divisor: Aff<S>) -> Aff<S> {
        if self.is_nan() {
            return self;
        }
        if divisor.is_nan() {
            return divisor;
        }
        assert!(
            divisor.is_constant(),
            "affine division requires a constant divisor"
        );
        if divisor.plain_is_zero() {
            let mut result = self;
            result.make_nan();
            return result;
        }
        let mut numerator = divisor.coefficient_row()[1].clone();
        let mut denominator = divisor.coefficient_row()[0].clone();
        if numerator.sign() == Ordering::Less {
            numerator.neg_assign();
            denominator.neg_assign();
        }
        let mut result = self;
        result.scale_integer(&denominator);
        result.scale_down_integer(&numerator);
        result
    }

    /// Replaces this expression by its exact floor.
    pub fn floor(mut self) -> Aff<S> {
        if self.is_nan() || self.coefficient_row()[0].is_one() {
            return self;
        }
        if self.coefficient_row()[2..].iter().all(Integer::is_zero) {
            let denominator = self.coefficient_row()[0].clone();
            let constant = Integer::div_rem_floor(&self.coefficient_row()[1], &denominator).0;
            let row = self.row_mut();
            row[0].assign_i64(1);
            row[1].assign(&constant);
            return self;
        }

        let mut quotient = self.coefficient_row().to_vec();
        let mut division = quotient.clone();
        let denominator = division[0].clone();
        let half = Integer::div_rem_floor(&denominator, &Integer::from(2)).0;
        for column in 1..quotient.len() {
            let (mut value, mut remainder) =
                Integer::div_rem_floor(&quotient[column], &denominator);
            if remainder > half {
                remainder.sub_assign(&denominator);
                value.add_i64_assign(1);
            }
            quotient[column] = value;
            division[column] = remainder;
        }

        let old_local = self.data().local_space.clone();
        let old_divisions = old_local.division_table();
        let old_rows = old_divisions.rows();
        let old_cols = old_divisions.cols();
        let mut divisions = DenseMatrix::zero(old_rows + 1, old_cols + 1);
        for row in 0..old_rows {
            for col in 0..old_cols {
                divisions.set_element(row, col, old_divisions.element(row, col));
            }
        }
        for (col, value) in division.iter().enumerate() {
            divisions.set_element(old_rows, col, value);
        }
        let local = LocalSpace::from_divisions(old_local.space(), divisions);
        quotient.push(Integer::one());
        quotient[0].assign_i64(1);
        let data = self.handle.make_mut();
        data.local_space = local;
        data.coefficients = IntVec::from_matrix(
            data.local_space.ctx(),
            DenseMatrix::from_data(1, quotient.len(), quotient),
        );
        self.normalize();
        self
    }

    /// Replaces this expression by its exact ceiling.
    pub fn ceil(self) -> Aff<S> {
        if self.is_nan() || self.coefficient_row()[0].is_one() {
            return self;
        }
        let mut result = self;
        let denominator = result.coefficient_row()[0].clone();
        result.row_mut()[1].add_assign(&denominator);
        result.row_mut()[1].add_i64_assign(-1);
        result.floor()
    }

    /// Computes the floored remainder for a positive integral modulus.
    pub fn mod_floor(self, modulus: impl IntoVal) -> Aff<S> {
        let modulus = modulus.into_val(self.ctx());
        assert!(
            modulus.is_integer() && modulus.is_positive(),
            "affine modulus must be a positive integer"
        );
        let quotient = self.clone().scale_down(modulus.clone()).floor();
        self.sub(quotient.scale(modulus))
    }

    /// Evaluates this expression at one exact point.
    pub fn eval(self, point: Point<S>) -> Val {
        assert!(
            self.ctx().same_context(point.ctx()) && self.domain_space() == *point.space(),
            "affine expression and point have incompatible spaces"
        );
        if self.is_nan() {
            return Val::nan(self.ctx());
        }
        let mut values = Vec::with_capacity(
            self.dim(AffCoeffDim::Param) + self.dim(AffCoeffDim::In) + self.dim(AffCoeffDim::Div),
        );
        for pos in 0..self.dim(AffCoeffDim::Param) {
            values.push(point.coordinate(SetDim::Param, pos));
        }
        for pos in 0..self.dim(AffCoeffDim::In) {
            values.push(point.coordinate(SetDim::Set, pos));
        }
        let ordinary = values.len();
        for div in 0..self.dim(AffCoeffDim::Div) {
            let row = self.data().local_space.division_table().row(div);
            if row[0].is_zero() {
                return Val::nan(self.ctx());
            }
            let mut value = crate::low_level::vec::integer_to_val(self.ctx(), &row[1]);
            for (coefficient, coordinate) in row[2..2 + ordinary + div].iter().zip(values.iter()) {
                value = value
                    + crate::low_level::vec::integer_to_val(self.ctx(), coefficient)
                        * coordinate.clone();
            }
            value = (value / crate::low_level::vec::integer_to_val(self.ctx(), &row[0])).floor();
            values.push(value);
        }
        let mut result =
            crate::low_level::vec::integer_to_val(self.ctx(), &self.coefficient_row()[1]);
        for (coefficient, coordinate) in self.coefficient_row()[2..].iter().zip(values) {
            result = result
                + crate::low_level::vec::integer_to_val(self.ctx(), coefficient) * coordinate;
        }
        result / crate::low_level::vec::integer_to_val(self.ctx(), &self.coefficient_row()[0])
    }

    /// Returns the locus where two affine expressions are equal.
    pub fn eq_set(self, other: Aff<S>) -> Set<S> {
        let difference = self.sub(other);
        BasicSet::universe(difference.domain_space())
            .add_constraint(crate::low_level::equality_from_aff(difference))
            .into()
    }

    /// Returns the locus where two affine expressions differ.
    pub fn ne_set(self, other: Aff<S>) -> Set<S> {
        let difference = self.sub(other);
        difference
            .clone()
            .gt_set(Aff::zero_on_domain(difference.domain_space()))
            .union(
                difference
                    .clone()
                    .lt_set(Aff::zero_on_domain(difference.domain_space())),
            )
    }

    /// Returns the locus where `self >= other`.
    pub fn ge_set(self, other: Aff<S>) -> Set<S> {
        let difference = self.sub(other);
        BasicSet::universe(difference.domain_space())
            .add_constraint(crate::low_level::inequality_from_aff(difference))
            .into()
    }

    /// Returns the locus where `self > other` on integer points.
    pub fn gt_set(self, other: Aff<S>) -> Set<S> {
        let difference = self.sub(other);
        let domain = difference.domain_space();
        let constraint = crate::low_level::inequality_from_aff(difference);
        let constant = constraint.constant() - Val::one(constraint.ctx());
        BasicSet::universe(domain)
            .add_constraint(constraint.set_constant(constant))
            .into()
    }

    /// Returns the locus where `self <= other`.
    pub fn le_set(self, other: Aff<S>) -> Set<S> {
        other.ge_set(self)
    }

    /// Returns the locus where `self < other` on integer points.
    pub fn lt_set(self, other: Aff<S>) -> Set<S> {
        other.gt_set(self)
    }

    /// Converts one scalar affine expression to its graph.
    pub fn try_into_basic_map(self) -> Result<BasicMap<S, Anonymous>, Self> {
        if self.is_nan() {
            return Err(self);
        }
        Ok(BasicMap::<S, Anonymous>::from_affs(
            self.domain_space(),
            [self],
        ))
    }

    /// Appends anonymous parameters.
    pub fn add_params(self, n: usize) -> Aff<S> {
        let pos = self.dim(AffCoeffDim::Param);
        self.insert_params(pos, n)
    }

    /// Appends anonymous domain dimensions and weakens the tuple proof.
    pub fn add_domain_dims(self, n: usize) -> Aff<S::Weakened> {
        let pos = self.dim(AffCoeffDim::In);
        self.insert_domain_dims(pos, n)
    }

    /// Appends unknown local divisions.
    pub fn add_local_divs(self, n: usize) -> Aff<S> {
        let pos = self.dim(AffCoeffDim::Div);
        self.insert_local_divs(pos, n)
    }

    /// Inserts anonymous parameters.
    pub fn insert_params(mut self, at: usize, n: usize) -> Aff<S> {
        self.insert_dimensions(LocalSpaceDim::Param, at, n);
        self
    }

    /// Inserts anonymous domain dimensions and weakens the tuple proof.
    pub fn insert_domain_dims(mut self, at: usize, n: usize) -> Aff<S::Weakened> {
        self.insert_dimensions(LocalSpaceDim::Set, at, n);
        self.retag()
    }

    /// Inserts unknown local divisions.
    pub fn insert_local_divs(mut self, at: usize, n: usize) -> Aff<S> {
        self.insert_dimensions(LocalSpaceDim::Div, at, n);
        self
    }

    /// Removes parameters.
    pub fn drop_params(mut self, range: impl RangeBounds<usize>) -> Aff<S> {
        let range = normalize_range(range, self.dim(AffCoeffDim::Param));
        self.drop_dimensions(LocalSpaceDim::Param, range);
        self
    }

    /// Removes domain dimensions and weakens the tuple proof.
    pub fn drop_domain_dims(mut self, range: impl RangeBounds<usize>) -> Aff<S::Weakened> {
        let range = normalize_range(range, self.dim(AffCoeffDim::In));
        self.drop_dimensions(LocalSpaceDim::Set, range);
        self.retag()
    }

    /// Removes local divisions.
    pub fn drop_local_divs(mut self, range: impl RangeBounds<usize>) -> Aff<S> {
        let range = normalize_range(range, self.dim(AffCoeffDim::Div));
        self.drop_dimensions(LocalSpaceDim::Div, range);
        self
    }

    /// Moves parameters into the domain and weakens its tuple proof.
    pub fn move_params_to_domain(
        mut self,
        dst: usize,
        src: impl RangeBounds<usize>,
    ) -> Aff<S::Weakened> {
        let src = normalize_range(src, self.dim(AffCoeffDim::Param));
        self.move_dimensions(LocalSpaceDim::Set, dst, LocalSpaceDim::Param, src);
        self.retag()
    }

    /// Moves domain dimensions into the parameter list.
    pub fn move_domain_to_params(
        mut self,
        dst: usize,
        src: impl RangeBounds<usize>,
    ) -> Aff<S::Weakened> {
        let src = normalize_range(src, self.dim(AffCoeffDim::In));
        self.move_dimensions(LocalSpaceDim::Param, dst, LocalSpaceDim::Set, src);
        self.retag()
    }

    /// Reorders parameters to the named model.
    pub fn align_params(mut self, model: Space) -> Aff<S> {
        let old = self.data().local_space.space();
        let plan = ReorderingPlan::for_parameter_alignment(old.clone(), &model);
        let n_div = self.dim(AffCoeffDim::Div);
        let old_row = self.coefficient_row().to_vec();
        let mut row = vec![Integer::zero(); 2 + plan.destination_len() + n_div];
        row[0].assign(&old_row[0]);
        row[1].assign(&old_row[1]);
        for source in 0..plan.source_len() {
            row[2 + plan.destination(source)].assign(&old_row[2 + source]);
        }
        for div in 0..n_div {
            row[2 + plan.destination_len() + div].assign(&old_row[2 + plan.source_len() + div]);
        }
        let mut divisions = DenseMatrix::zero(n_div, row.len());
        for div in 0..n_div {
            let source = self.data().local_space.division_table().row(div);
            divisions.set_element(div, 0, &source[0]);
            divisions.set_element(div, 1, &source[1]);
            for ordinary in 0..plan.source_len() {
                divisions.set_element(div, 2 + plan.destination(ordinary), &source[2 + ordinary]);
            }
            for local in 0..n_div {
                divisions.set_element(
                    div,
                    2 + plan.destination_len() + local,
                    &source[2 + plan.source_len() + local],
                );
            }
        }
        let local = LocalSpace::from_divisions(plan.into_target(), divisions);
        let data = self.handle.make_mut();
        data.local_space = local;
        data.coefficients = IntVec::from_matrix(
            data.local_space.ctx(),
            DenseMatrix::from_data(1, row.len(), row),
        );
        self
    }

    /// Replaces one parameter or domain dimension identifier.
    pub fn set_dim_id<'a>(
        mut self,
        dim: AffCoeffDim,
        pos: usize,
        id: impl IntoIdArg<'a>,
    ) -> Aff<S> {
        let dim = self.metadata_dim(dim);
        let local = self.data().local_space.clone().set_dim_id(dim, pos, id);
        self.handle.make_mut().local_space = local;
        self
    }

    /// Replaces one parameter or domain dimension name.
    pub fn set_dim_name<'a>(
        mut self,
        dim: AffCoeffDim,
        pos: usize,
        name: impl IntoName<'a>,
    ) -> Aff<S> {
        let dim = self.metadata_dim(dim);
        let local = self.data().local_space.clone().set_dim_name(dim, pos, name);
        self.handle.make_mut().local_space = local;
        self
    }

    pub(crate) fn data(&self) -> &AffData {
        self.handle.get()
    }

    pub(super) fn row_mut(&mut self) -> &mut [Integer] {
        self.handle.make_mut().coefficients.matrix_mut().row_mut(0)
    }

    fn column_start(&self, dim: AffCoeffDim) -> usize {
        let layout = self.data().local_space.layout();
        match dim {
            AffCoeffDim::Param => layout.division_parameters().start,
            AffCoeffDim::In => layout.division_input_or_set().start,
            AffCoeffDim::Div => layout.division_divisions().start,
        }
    }

    fn column(&self, dim: AffCoeffDim, pos: usize) -> usize {
        assert!(
            pos < self.dim(dim),
            "affine coefficient position is out of bounds"
        );
        self.column_start(dim) + pos
    }

    fn metadata_dim(&self, dim: AffCoeffDim) -> LocalSpaceDim {
        match dim {
            AffCoeffDim::Param => LocalSpaceDim::Param,
            AffCoeffDim::In => LocalSpaceDim::Set,
            AffCoeffDim::Div => panic!("local divisions do not carry identifiers"),
        }
    }

    fn value_from_numerator(&self, numerator: &Integer) -> Val {
        if self.is_nan() {
            return Val::nan(self.ctx());
        }
        crate::low_level::vec::integer_to_val(self.ctx(), numerator)
            / crate::low_level::vec::integer_to_val(self.ctx(), &self.coefficient_row()[0])
    }

    fn set_constant_value(&mut self, value: Val) {
        if value.is_nan() {
            self.make_nan();
        } else {
            self.set_rational_column(1, value);
        }
    }

    fn set_rational_column(&mut self, column: usize, value: Val) {
        assert!(
            value.is_rational(),
            "affine coefficients must be finite rational values"
        );
        let context = self.ctx().clone();
        let (numerator, denominator) = rational_parts(&context, value);
        let old_denominator = self.coefficient_row()[0].clone();

        if old_denominator == denominator {
            self.row_mut()[column].assign(&numerator);
            return;
        }
        if denominator.is_one() {
            self.row_mut()[column].set_mul(&old_denominator, &numerator);
            return;
        }

        let row = self.row_mut();
        for coefficient in &mut row[1..] {
            coefficient.mul_assign(&denominator);
        }
        row[column].set_mul(&old_denominator, &numerator);
        row[0].mul_assign(&denominator);
        normalize_integer_row(row);
    }

    fn add_rational_column(&mut self, column: usize, value: Val) {
        assert!(
            value.is_rational(),
            "affine coefficients must be finite rational values"
        );
        let context = self.ctx().clone();
        let (numerator, denominator) = rational_parts(&context, value);
        let old_denominator = self.coefficient_row()[0].clone();

        if denominator.is_one() {
            self.row_mut()[column].add_mul(&old_denominator, &numerator);
            return;
        }
        if old_denominator == denominator {
            self.row_mut()[column].add_assign(&numerator);
            normalize_integer_row(self.row_mut());
            return;
        }

        let row = self.row_mut();
        for coefficient in &mut row[1..] {
            coefficient.mul_assign(&denominator);
        }
        row[column].add_mul(&old_denominator, &numerator);
        row[0].mul_assign(&denominator);
        normalize_integer_row(row);
    }

    pub(super) fn scale_integer(&mut self, factor: &Integer) {
        if self.is_nan() || factor.is_one() {
            return;
        }
        let denominator = self.coefficient_row()[0].clone();
        if factor.sign() == Ordering::Greater && denominator.is_divisible_by(factor) {
            self.row_mut()[0].div_exact_assign(factor);
            return;
        }

        let mut gcd = Integer::zero();
        gcd.set_gcd(&denominator, factor);
        let mut reduced_factor = factor.clone();
        reduced_factor.div_exact_assign(&gcd);
        let row = self.row_mut();
        row[0].div_exact_assign(&gcd);
        for value in &mut row[1..] {
            value.mul_assign(&reduced_factor);
        }
    }

    fn scale_down_integer(&mut self, factor: &Integer) {
        if self.is_nan() || factor.is_one() {
            return;
        }
        assert!(
            !factor.is_zero(),
            "cannot scale an affine expression down by zero"
        );

        let mut gcd = Integer::zero();
        for value in &self.coefficient_row()[1..] {
            gcd.gcd_assign(value);
        }
        gcd.gcd_assign(factor);
        let mut reduced_factor = factor.clone();
        reduced_factor.div_exact_assign(&gcd);
        let row = self.row_mut();
        for value in &mut row[1..] {
            value.div_exact_assign(&gcd);
        }
        row[0].mul_assign(&reduced_factor);
    }

    fn binary_linear(self, other: Aff<S>, subtract: bool) -> Aff<S> {
        assert!(
            self.ctx().same_context(other.ctx()),
            "affine expressions belong to different Contexts"
        );
        assert!(
            self.data().local_space.space() == other.data().local_space.space(),
            "affine expressions have incompatible domains"
        );
        if self.is_nan() {
            return self;
        }
        if other.is_nan() {
            return other;
        }
        let (mut self_, other) = self.align_local_spaces(other);
        let left_denominator = self_.coefficient_row()[0].clone();
        let right_denominator = other.coefficient_row()[0].clone();
        let mut common = Integer::zero();
        common.set_lcm(&left_denominator, &right_denominator);
        let mut left_scale = Integer::zero();
        left_scale.set_div_exact(&common, &left_denominator);
        let mut right_scale = Integer::zero();
        right_scale.set_div_exact(&common, &right_denominator);
        let right = other.coefficient_row();
        let row = self_.row_mut();
        row[0].assign(&common);
        for column in 1..row.len() {
            row[column].mul_assign(&left_scale);
            if subtract {
                row[column].sub_mul(&right[column], &right_scale);
            } else {
                row[column].add_mul(&right[column], &right_scale);
            }
        }
        self_.normalize();
        self_
    }

    fn align_local_spaces(mut self, mut other: Aff<S>) -> (Aff<S>, Aff<S>) {
        assert!(
            self.ctx().same_context(other.ctx()),
            "affine expressions belong to different Contexts"
        );
        assert!(
            self.data().local_space.space() == other.data().local_space.space(),
            "affine expressions have incompatible domains"
        );
        if self
            .data()
            .local_space
            .has_same_structure(&other.data().local_space)
        {
            return (self, other);
        }
        let (merged, left, right) = self
            .data()
            .local_space
            .clone()
            .merge_with_expansions(other.data().local_space.clone());
        self.expand_local_space(merged.clone(), &left);
        other.expand_local_space(merged, &right);
        (self, other)
    }

    fn expand_local_space(&mut self, local: LocalSpace, expansion: &[usize]) {
        let ordinary = self.dim(AffCoeffDim::Param) + self.dim(AffCoeffDim::In);
        let old = self.coefficient_row().to_vec();
        let mut row = vec![Integer::zero(); 2 + ordinary + local.dim(LocalSpaceDim::Div)];
        row[..2 + ordinary].clone_from_slice(&old[..2 + ordinary]);
        for (source, &target) in expansion.iter().enumerate() {
            row[2 + ordinary + target].assign(&old[2 + ordinary + source]);
        }
        let data = self.handle.make_mut();
        data.local_space = local;
        data.coefficients = IntVec::from_matrix(
            data.local_space.ctx(),
            DenseMatrix::from_data(1, row.len(), row),
        );
    }

    fn nan_like(&self) -> Aff<S> {
        let row = vec![Integer::zero(); self.coefficient_row().len()];
        Aff::from_local_row(self.data().local_space.clone(), row)
    }

    fn make_nan(&mut self) {
        self.row_mut().fill(Integer::zero());
    }

    fn normalize(&mut self) {
        let context = self.ctx().clone();
        let space = self.data().local_space.space();
        let ordinary = self.dim(AffCoeffDim::Param) + self.dim(AffCoeffDim::In);
        let mut row = self.coefficient_row().to_vec();
        let mut divisions = self.data().local_space.division_table().clone();

        normalize_integer_row(&mut row);
        if row[0].is_zero() {
            row.fill(Integer::zero());
        } else {
            plug_in_integral_divisions(&mut row, &mut divisions, ordinary);
            plug_in_unit_divisions(&mut divisions, ordinary);
            sort_and_merge_divisions(&mut row, &mut divisions, ordinary);
            remove_unused_divisions(&mut row, &mut divisions, ordinary);
        }

        let data = self.handle.make_mut();
        data.local_space = LocalSpace::from_divisions(space, divisions);
        data.coefficients =
            IntVec::from_matrix(&context, DenseMatrix::from_data(1, row.len(), row));
    }

    fn sort_division_order(&mut self) {
        let context = self.ctx().clone();
        let space = self.data().local_space.space();
        let ordinary = self.dim(AffCoeffDim::Param) + self.dim(AffCoeffDim::In);
        let mut row = self.coefficient_row().to_vec();
        let mut divisions = self.data().local_space.division_table().clone();
        sort_and_merge_divisions(&mut row, &mut divisions, ordinary);
        let data = self.handle.make_mut();
        data.local_space = LocalSpace::from_divisions(space, divisions);
        data.coefficients =
            IntVec::from_matrix(&context, DenseMatrix::from_data(1, row.len(), row));
    }

    fn insert_dimensions(&mut self, dim: LocalSpaceDim, pos: usize, n: usize) {
        let column = self.column_for_local(dim, pos);
        let local = self.data().local_space.clone().insert_dims(dim, pos, n);
        let row = self.data().coefficients.clone().insert_zeros(column, n);
        let data = self.handle.make_mut();
        data.local_space = local;
        data.coefficients = row;
    }

    fn drop_dimensions(&mut self, dim: LocalSpaceDim, range: Range<usize>) {
        let column = self.column_for_local(dim, range.start);
        let local = self
            .data()
            .local_space
            .clone()
            .drop_dims(dim, range.clone());
        let row = self
            .data()
            .coefficients
            .clone()
            .drop(column..column + range.len());
        let data = self.handle.make_mut();
        data.local_space = local;
        data.coefficients = row;
    }

    fn move_dimensions(
        &mut self,
        dst: LocalSpaceDim,
        dst_pos: usize,
        src: LocalSpaceDim,
        src_range: Range<usize>,
    ) {
        let dst_column = self.column_for_local(dst, dst_pos);
        let src_column = self.column_for_local(src, src_range.start);
        let n = src_range.len();
        let storage_dst = if src_column < dst_column {
            dst_column - n
        } else {
            dst_column
        };
        let space = self.data().local_space.space().move_dims(
            (space_dim(dst), dst_pos),
            (space_dim(src), src_range.start),
            n,
        );
        let mut divisions = self.data().local_space.division_table().clone();
        divisions.move_cols(storage_dst, src_column..src_column + n);
        let local = LocalSpace::from_divisions(space, divisions);
        let row = self
            .data()
            .coefficients
            .clone()
            .move_elements(storage_dst, src_column..src_column + n);
        let data = self.handle.make_mut();
        data.local_space = local;
        data.coefficients = row;
    }

    fn column_for_local(&self, dim: LocalSpaceDim, pos: usize) -> usize {
        let layout = self.data().local_space.layout();
        let range = match dim {
            LocalSpaceDim::Param => layout.division_parameters(),
            LocalSpaceDim::Set | LocalSpaceDim::In => layout.division_input_or_set(),
            LocalSpaceDim::Out => layout.division_output(),
            LocalSpaceDim::Div => layout.division_divisions(),
        };
        assert!(
            pos <= range.len(),
            "affine dimension position is out of bounds"
        );
        range.start + pos
    }
}

impl Aff<Dyn> {
    /// Parses one complete affine expression.
    pub fn parse(ctx: &Context, text: &str) -> Result<Aff<Dyn>, crate::ParseError> {
        <Self as crate::Parse>::parse(ctx, text)
    }

    /// Constructs a zero expression over a dynamic local space.
    pub fn zero_on_local_space(space: LocalSpace) -> Aff<Dyn> {
        let mut row = vec![Integer::zero(); space.layout().division_cols()];
        row[0].assign_i64(1);
        Aff::from_local_row(space, row)
    }

    /// Constructs a rational constant or NaN over a dynamic local space.
    pub fn val_on_local_space(space: LocalSpace, value: impl IntoVal) -> Aff<Dyn> {
        let value = value.into_val(space.ctx());
        let mut result = Self::zero_on_local_space(space);
        result.set_constant_value(value);
        result
    }

    /// Constructs a NaN expression over a dynamic local space.
    pub fn nan_on_local_space(space: LocalSpace) -> Aff<Dyn> {
        let row = vec![Integer::zero(); space.layout().division_cols()];
        Aff::from_local_row(space, row)
    }

    /// Constructs the selected variable over a dynamic local space.
    pub fn var_on_local_space(space: LocalSpace, dim: AffCoeffDim, pos: usize) -> Aff<Dyn> {
        let mut result = Self::zero_on_local_space(space);
        let column = result.column(dim, pos);
        result.row_mut()[column].assign_i64(1);
        result
    }

    /// Constructs a zero expression over a typed domain.
    pub fn zero_on_domain<D: TupleSpec>(space: SetSpace<D>) -> Aff<D> {
        Self::zero_on_local_space(LocalSpace::from(space.into_space())).retag()
    }

    /// Constructs a rational constant or NaN over a typed domain.
    pub fn val_on_domain<D: TupleSpec>(space: SetSpace<D>, value: impl IntoVal) -> Aff<D> {
        Self::val_on_local_space(LocalSpace::from(space.into_space()), value).retag()
    }

    /// Constructs NaN over a typed domain.
    pub fn nan_on_domain<D: TupleSpec>(space: SetSpace<D>) -> Aff<D> {
        Self::nan_on_local_space(LocalSpace::from(space.into_space())).retag()
    }

    /// Constructs the coefficient-one affine parameter selected by identifier.
    pub fn param_on_domain<'a, D: TupleSpec>(space: SetSpace<D>, id: impl IntoIdArg<'a>) -> Aff<D> {
        let id = id.into_id_arg().resolve(space.as_space().ctx());
        let position = space
            .as_space()
            .find_dim_by_id(SpaceDim::Param, &id)
            .expect("parameter identifier does not occur in the domain");
        Self::var_on_local_space(
            LocalSpace::from(space.into_space()),
            AffCoeffDim::Param,
            position,
        )
        .retag()
    }

    /// Replaces the dynamic domain tuple identifier.
    pub fn set_domain_tuple_id<'a>(mut self, id: impl IntoIdArg<'a>) -> Aff<Dyn> {
        let local = self
            .data()
            .local_space
            .clone()
            .set_tuple_id(SpaceTuple::Set, id);
        self.handle.make_mut().local_space = local;
        self
    }

    fn with_domain_space(mut self, space: Space) -> Aff<Dyn> {
        assert!(
            space.is_set(),
            "affine replacement domain must be set-shaped"
        );
        let local =
            LocalSpace::from_divisions(space, self.data().local_space.division_table().clone());
        self.handle.make_mut().local_space = local;
        self
    }
}

impl<A: TupleSpec, B: TupleSpec> Aff<Pair<A, B>> {
    /// Reverses a wrapped domain tuple.
    pub fn domain_reverse(self) -> Aff<Pair<B, A>> {
        let old_space = self.data().local_space.space();
        let params = old_space.dim(SpaceDim::Param);
        let total = old_space.dim(SpaceDim::Set);
        let a = SetSpace::<Pair<A, B>>::from_valid_space(old_space.clone())
            .factor_domain()
            .as_space()
            .dim(SpaceDim::Set);
        let b = total - a;
        let divisions = self.dim(AffCoeffDim::Div);
        let order = (0..params)
            .chain(params + a..params + a + b)
            .chain(params..params + a)
            .collect::<Vec<_>>();
        let old_row = self.coefficient_row();
        let mut row = vec![Integer::zero(); old_row.len()];
        row[0].assign(&old_row[0]);
        row[1].assign(&old_row[1]);
        for (target, source) in order.iter().copied().enumerate() {
            row[2 + target].assign(&old_row[2 + source]);
        }
        for div in 0..divisions {
            row[2 + params + total + div].assign(&old_row[2 + params + total + div]);
        }
        let old_divisions = self.data().local_space.division_table();
        let mut table = DenseMatrix::zero(divisions, old_divisions.cols());
        for div in 0..divisions {
            table.set_element(div, 0, old_divisions.element(div, 0));
            table.set_element(div, 1, old_divisions.element(div, 1));
            for (target, source) in order.iter().copied().enumerate() {
                table.set_element(div, 2 + target, old_divisions.element(div, 2 + source));
            }
            for local in 0..divisions {
                table.set_element(
                    div,
                    2 + params + total + local,
                    old_divisions.element(div, 2 + params + total + local),
                );
            }
        }
        let local = LocalSpace::from_divisions(old_space.wrapped_reverse(), table);
        let mut result = Aff::<Pair<B, A>>::from_local_row(local, row);
        result.sort_division_order();
        result
    }
}

impl<D: TupleSpec, R: TupleSpec> MultiAff<D, R> {
    pub(crate) fn retag<A: TupleSpec, B: TupleSpec>(self) -> MultiAff<A, B> {
        let (space, payload) = self.handle.into_parts();
        MultiAff {
            handle: TypedMapHandle::from_parts(
                MapSpace::from_valid_space(space.into_space()),
                payload,
                validate_multi_aff,
            ),
        }
    }

    /// Constructs a tuple of affine expressions with the given complete map space.
    pub fn from_components(
        space: MapSpace<D, R>,
        values: impl IntoIterator<Item = Aff<D>>,
    ) -> MultiAff<D, R> {
        let domain = space.clone().domain();
        let values = values
            .into_iter()
            .map(|value| {
                assert!(
                    value.ctx().same_context(space.as_space().ctx())
                        && value.domain_space() == domain,
                    "multi-affine component has an incompatible domain"
                );
                value.erase()
            })
            .collect::<Vec<_>>();
        assert_eq!(
            values.len(),
            space.as_space().dim(SpaceDim::Out),
            "multi-affine component count does not match the range tuple"
        );
        let mut local = LocalSpace::from(domain.clone().into_space());
        for value in &values {
            local = local.merge_scoped(value.domain_local_space());
        }
        let values = values
            .into_iter()
            .map(|value| value.align_to_local(local.clone()))
            .collect();
        MultiAff {
            handle: TypedMapHandle::new_checked(space, MultiData::new(values), validate_multi_aff),
        }
    }

    /// Returns the affine expression at one range position.
    pub fn component(&self, pos: usize) -> Aff<D> {
        assert!(
            pos < self.handle.payload().elements().len(),
            "multi-affine component position is out of bounds"
        );
        self.handle.payload().elements()[pos].clone().retag()
    }

    /// Iterates through the affine result components.
    pub fn components(&self) -> impl ExactSizeIterator<Item = Aff<D>> + '_ {
        self.handle
            .payload()
            .elements()
            .iter()
            .cloned()
            .map(Aff::retag)
    }

    /// Returns the checked domain space.
    pub fn domain_space(&self) -> SetSpace<D> {
        self.handle.space().clone().domain()
    }

    /// Returns one dimension identifier.
    pub fn dim_id(&self, dim: MapDim, pos: usize) -> Option<Id> {
        self.handle
            .space()
            .as_space()
            .dim_id(map_space_dim(dim), pos)
    }

    /// Finds a dimension by identifier.
    pub fn find_dim_by_id(&self, dim: MapDim, id: &Id) -> Option<usize> {
        self.handle
            .space()
            .as_space()
            .find_dim_by_id(map_space_dim(dim), id)
    }

    /// Finds a dimension by name.
    pub fn find_dim_by_name(&self, dim: MapDim, name: &str) -> Option<usize> {
        self.handle
            .space()
            .as_space()
            .find_dim_by_name(map_space_dim(dim), name)
    }

    /// Returns one endpoint tuple identifier.
    pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<Id> {
        self.handle.space().as_space().tuple_id(tuple)
    }

    /// Returns one endpoint tuple name.
    pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.handle.space().as_space().tuple_name(tuple)
    }

    /// Returns the range tuple identifier.
    pub fn range_tuple_id(&self) -> Option<Id> {
        self.tuple_id(SpaceTuple::Out)
    }

    /// Returns whether an endpoint tuple has an identifier.
    pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool {
        self.handle.space().as_space().has_tuple_id(tuple)
    }

    /// Returns whether the range tuple has an identifier.
    pub fn has_range_tuple_id(&self) -> bool {
        self.has_tuple_id(SpaceTuple::Out)
    }

    /// Returns the vector of component constants.
    pub fn constant(&self) -> MultiVal<R> {
        let range = self
            .handle
            .space()
            .clone()
            .range()
            .into_space()
            .project_out_all_params();
        MultiVal::from_iter(
            SetSpace::from_valid_space(range),
            self.handle.payload().elements().iter().map(Aff::constant),
        )
    }

    /// Returns whether any component involves selected domain dimensions.
    pub fn involves_dims(&self, dim: MapDim, range: impl RangeBounds<usize>) -> bool {
        let len = self.handle.space().as_space().dim(map_space_dim(dim));
        let range = normalize_range(range, len);
        match dim {
            MapDim::Param => self
                .handle
                .payload()
                .elements()
                .iter()
                .any(|value| value.involves_dims(AffCoeffDim::Param, range.clone())),
            MapDim::In => self
                .handle
                .payload()
                .elements()
                .iter()
                .any(|value| value.involves_dims(AffCoeffDim::In, range.clone())),
            MapDim::Out => {
                panic!("multi-affine output dimensions cannot be involved dimensions")
            }
        }
    }

    /// Returns whether any component uses local divisions.
    pub fn involves_locals(&self) -> bool {
        self.handle
            .payload()
            .elements()
            .iter()
            .any(Aff::involves_locals)
    }

    /// Adds another multi-affine expression componentwise.
    pub fn add(self, other: MultiAff<D, R>) -> MultiAff<D, R> {
        self.binary(other, Aff::add)
    }

    /// Subtracts another multi-affine expression componentwise.
    pub fn sub(self, other: MultiAff<D, R>) -> MultiAff<D, R> {
        self.binary(other, Aff::sub)
    }

    /// Negates every result component.
    pub fn neg(self) -> MultiAff<D, R> {
        self.map_components(Aff::neg)
    }

    /// Floors every result component.
    pub fn floor(self) -> MultiAff<D, R> {
        self.map_components(Aff::floor)
    }

    /// Adds one scalar constant to every result component.
    pub fn add_constant(self, value: impl IntoVal) -> MultiAff<D, R> {
        let value = value.into_val(self.handle.space().as_space().ctx());
        self.map_components(|component| component.add_constant(value.clone()))
    }

    /// Adds one independently selected constant to each result component.
    pub fn add_constant_multi(self, values: MultiVal<R>) -> MultiAff<D, R> {
        self.zip_values(values, Aff::add_constant)
    }

    /// Multiplies every component by one scalar.
    pub fn scale(self, factor: impl IntoVal) -> MultiAff<D, R> {
        let factor = factor.into_val(self.handle.space().as_space().ctx());
        self.map_components(|component| component.scale(factor.clone()))
    }

    /// Multiplies each component by its corresponding scalar.
    pub fn scale_multi(self, factors: MultiVal<R>) -> MultiAff<D, R> {
        self.zip_values(factors, Aff::scale)
    }

    /// Divides every component by one scalar.
    pub fn scale_down(self, divisor: impl IntoVal) -> MultiAff<D, R> {
        let divisor = divisor.into_val(self.handle.space().as_space().ctx());
        self.map_components(|component| component.scale_down(divisor.clone()))
    }

    /// Divides each component by its corresponding scalar.
    pub fn scale_down_multi(self, divisors: MultiVal<R>) -> MultiAff<D, R> {
        self.zip_values(divisors, Aff::scale_down)
    }

    /// Replaces one result component.
    pub fn set_component(self, pos: usize, value: Aff<D>) -> MultiAff<D, R> {
        let result = self.align_params(value.domain_space().into_space());
        let value = value.align_params(result.domain_space().into_space());
        assert!(
            value.domain_space() == result.domain_space(),
            "replacement component has an incompatible domain"
        );
        assert!(
            pos < result.handle.payload().elements().len(),
            "multi-affine component position is out of bounds"
        );
        let (space, payload) = result.handle.into_parts();
        let mut values = payload.get().elements().to_vec();
        values[pos] = value.erase();
        MultiAff::from_components(space, values.into_iter().map(Aff::retag))
    }

    /// Appends anonymous parameters.
    pub fn add_params(self, n: usize) -> MultiAff<D, R> {
        let at = self.handle.space().as_space().dim(SpaceDim::Param);
        self.insert_params(at, n)
    }

    /// Appends anonymous domain dimensions.
    pub fn add_domain_dims(self, n: usize) -> MultiAff<D::Weakened, R> {
        let at = self.handle.space().as_space().dim(SpaceDim::In);
        self.insert_domain_dims(at, n)
    }

    /// Inserts anonymous parameters.
    pub fn insert_params(self, at: usize, n: usize) -> MultiAff<D, R> {
        self.transform_domain(
            |value| value.insert_params(at, n),
            |space| {
                MapSpace::from_valid_space(space.as_space().clone().insert_dims(
                    SpaceDim::Param,
                    at,
                    n,
                ))
            },
        )
    }

    /// Inserts anonymous domain dimensions.
    pub fn insert_domain_dims(self, at: usize, n: usize) -> MultiAff<D::Weakened, R> {
        self.transform_domain(
            |value| value.insert_domain_dims(at, n),
            |space| {
                MapSpace::from_valid_space(space.as_space().clone().insert_dims(
                    SpaceDim::In,
                    at,
                    n,
                ))
            },
        )
    }

    /// Drops parameters.
    pub fn drop_params(self, range: impl RangeBounds<usize>) -> MultiAff<D, R> {
        let range = normalize_range(range, self.handle.space().as_space().dim(SpaceDim::Param));
        self.transform_domain(
            |value| value.drop_params(range.clone()),
            |space| {
                MapSpace::from_valid_space(
                    space
                        .as_space()
                        .clone()
                        .drop_dims(SpaceDim::Param, range.clone()),
                )
            },
        )
    }

    /// Drops domain dimensions.
    pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> MultiAff<D::Weakened, R> {
        let range = normalize_range(range, self.handle.space().as_space().dim(SpaceDim::In));
        self.transform_domain(
            |value| value.drop_domain_dims(range.clone()),
            |space| {
                MapSpace::from_valid_space(
                    space
                        .as_space()
                        .clone()
                        .drop_dims(SpaceDim::In, range.clone()),
                )
            },
        )
    }

    /// Drops result components and weakens the range tuple proof.
    pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> MultiAff<D, R::Weakened> {
        let range = normalize_range(range, self.handle.space().as_space().dim(SpaceDim::Out));
        let (space, mut payload) = self.handle.into_parts();
        payload.make_mut().elements_mut().drain(range.clone());
        let space =
            MapSpace::from_valid_space(space.as_space().clone().drop_dims(SpaceDim::Out, range));
        MultiAff {
            handle: TypedMapHandle::from_parts(space, payload, validate_multi_aff),
        }
    }

    /// Moves parameters into the domain.
    pub fn move_params_to_domain(
        self,
        dst: usize,
        src: impl RangeBounds<usize>,
    ) -> MultiAff<D::Weakened, R> {
        let src = normalize_range(src, self.handle.space().as_space().dim(SpaceDim::Param));
        self.transform_domain(
            |value| value.move_params_to_domain(dst, src.clone()),
            |space| {
                MapSpace::from_valid_space(space.as_space().clone().move_dims(
                    (SpaceDim::In, dst),
                    (SpaceDim::Param, src.start),
                    src.len(),
                ))
            },
        )
    }

    /// Moves domain dimensions into the parameter list.
    pub fn move_domain_to_params(
        self,
        dst: usize,
        src: impl RangeBounds<usize>,
    ) -> MultiAff<D::Weakened, R> {
        let src = normalize_range(src, self.handle.space().as_space().dim(SpaceDim::In));
        self.transform_domain(
            |value| value.move_domain_to_params(dst, src.clone()),
            |space| {
                MapSpace::from_valid_space(space.as_space().clone().move_dims(
                    (SpaceDim::Param, dst),
                    (SpaceDim::In, src.start),
                    src.len(),
                ))
            },
        )
    }

    /// Reorders parameters to the named model.
    pub fn align_params(self, model: Space) -> MultiAff<D, R> {
        if self.handle.space().as_space().has_equal_params(&model) {
            return self;
        }
        self.transform_domain(
            |value| value.align_params(model.clone()),
            |space| {
                let mut target = space.as_space().clone().align_params(&model);
                for pos in 0..target.dim(SpaceDim::Out) {
                    target = target.reset_dim_id(SpaceDim::Out, pos);
                }
                MapSpace::from_valid_space(target)
            },
        )
    }

    /// Replaces one dimension identifier.
    pub fn set_dim_id<'a>(self, dim: MapDim, pos: usize, id: impl IntoIdArg<'a>) -> MultiAff<D, R> {
        let id = id
            .into_id_arg()
            .resolve(self.handle.space().as_space().ctx());
        self.set_dimension_metadata(dim, pos, id)
    }

    /// Replaces one dimension name.
    pub fn set_dim_name<'a>(
        self,
        dim: MapDim,
        pos: usize,
        name: impl IntoName<'a>,
    ) -> MultiAff<D, R> {
        let id = Id::new(
            self.handle.space().as_space().ctx(),
            name.into_name().as_ref(),
        );
        self.set_dimension_metadata(dim, pos, id)
    }

    /// Compares spaces and all normalized component rows.
    pub fn structural_cmp(&self, other: &MultiAff<D, R>) -> Ordering {
        self.handle
            .space()
            .as_space()
            .structural_cmp(other.handle.space().as_space())
            .then_with(|| {
                self.handle
                    .payload()
                    .elements()
                    .iter()
                    .zip(other.handle.payload().elements())
                    .map(|(left, right)| left.structural_cmp(right))
                    .find(|ordering| *ordering != Ordering::Equal)
                    .unwrap_or_else(|| {
                        self.handle
                            .payload()
                            .elements()
                            .len()
                            .cmp(&other.handle.payload().elements().len())
                    })
            })
    }

    /// Converts an integral multi-affine expression to one basic graph.
    pub fn try_into_basic_map(self) -> Result<BasicMap<D, R>, Self> {
        let (space, payload) = self.handle.into_parts();
        let values = payload.get().elements().to_vec();
        match BasicMap::from_aff_components(space.clone(), values) {
            Ok(map) => Ok(map),
            Err(_) => Err(MultiAff {
                handle: TypedMapHandle::from_parts(space, payload, validate_multi_aff),
            }),
        }
    }

    /// Converts an integral multi-affine expression to a one-piece map.
    pub fn try_into_map(self) -> Result<Map<D, R>, Self> {
        self.try_into_basic_map().map(Map::from)
    }

    fn binary(
        self,
        other: MultiAff<D, R>,
        operation: fn(Aff<Dyn>, Aff<Dyn>) -> Aff<Dyn>,
    ) -> MultiAff<D, R> {
        let left = self.align_params(other.handle.space().as_space().clone());
        let right = other.align_params(left.handle.space().as_space().clone());
        assert!(
            left.handle.space() == right.handle.space(),
            "multi-affine operands have incompatible spaces"
        );
        let (space, left_payload) = left.handle.into_parts();
        let (_, right_payload) = right.handle.into_parts();
        let values = left_payload
            .get()
            .elements()
            .iter()
            .cloned()
            .zip(right_payload.get().elements().iter().cloned())
            .map(|(left, right)| operation(left, right))
            .map(Aff::retag);
        MultiAff::from_components(space, values)
    }

    fn map_components(self, mut operation: impl FnMut(Aff<Dyn>) -> Aff<Dyn>) -> MultiAff<D, R> {
        let (space, payload) = self.handle.into_parts();
        let values = payload
            .get()
            .elements()
            .iter()
            .cloned()
            .map(&mut operation)
            .collect();
        MultiAff {
            handle: TypedMapHandle::new_checked(space, MultiData::new(values), validate_multi_aff),
        }
    }

    fn zip_values(
        self,
        values: MultiVal<R>,
        mut operation: impl FnMut(Aff<Dyn>, Val) -> Aff<Dyn>,
    ) -> MultiAff<D, R> {
        let value_space = values.checked_set_space();
        let range = self.handle.space().clone().range();
        assert!(
            value_space
                .as_space()
                .ctx()
                .same_context(range.as_space().ctx())
                && value_space.as_space().tuple_is_equal(
                    crate::SpaceTuple::Set,
                    range.as_space(),
                    crate::SpaceTuple::Set,
                ),
            "multi value has an incompatible result space"
        );
        let scalars = values.values().to_vec();
        let (space, payload) = self.handle.into_parts();
        let values = payload
            .get()
            .elements()
            .iter()
            .cloned()
            .zip(scalars)
            .map(|(component, scalar)| operation(component, scalar))
            .collect();
        MultiAff {
            handle: TypedMapHandle::new_checked(space, MultiData::new(values), validate_multi_aff),
        }
    }

    fn transform_domain<A: TupleSpec>(
        self,
        mut transform_value: impl FnMut(Aff<Dyn>) -> Aff<Dyn>,
        transform_space: impl FnOnce(&MapSpace<D, R>) -> MapSpace<A, R>,
    ) -> MultiAff<A, R> {
        let (space, payload) = self.handle.into_parts();
        let target = transform_space(&space);
        let values = payload
            .get()
            .elements()
            .iter()
            .cloned()
            .map(&mut transform_value)
            .collect();
        MultiAff {
            handle: TypedMapHandle::new_checked(target, MultiData::new(values), validate_multi_aff),
        }
    }

    fn set_dimension_metadata(self, dim: MapDim, pos: usize, id: Id) -> MultiAff<D, R> {
        let (space, payload) = self.handle.into_parts();
        let target_space = space
            .as_space()
            .clone()
            .set_dim_id(map_space_dim(dim), pos, &id);
        let target = MapSpace::from_valid_space(target_space);
        let values = if dim == MapDim::Out {
            payload.get().elements().to_vec()
        } else {
            let domain = target.clone().domain().into_space();
            payload
                .get()
                .elements()
                .iter()
                .cloned()
                .map(|value| value.with_domain_space(domain.clone()))
                .collect()
        };
        MultiAff {
            handle: TypedMapHandle::new_checked(target, MultiData::new(values), validate_multi_aff),
        }
    }
}

impl<S: TupleSpec> From<Aff<S>> for MultiAff<S, Anonymous> {
    fn from(value: Aff<S>) -> Self {
        let domain = value.domain_space();
        let params = domain.as_space().clone().params().set_from_params();
        let range = SetSpace::<Anonymous>::from_valid_space(params.into_space().insert_dims(
            SpaceDim::Set,
            0,
            1,
        ));
        MultiAff::from_components(MapSpace::from_domain_and_range(domain, range), [value])
    }
}

impl<S: TupleSpec> MultiAff<S, S::Weakened> {
    /// Constructs the coordinate projection that removes `range`.
    pub fn project_out(
        space: SetSpace<S>,
        range: impl RangeBounds<usize>,
    ) -> MultiAff<S, S::Weakened> {
        let range = normalize_range(range, space.as_space().dim(SpaceDim::Set));
        let output_arity = space.as_space().dim(SpaceDim::Set) - range.len();
        let output = SetSpace::from_valid_space(
            space
                .as_space()
                .clone()
                .params()
                .set_from_params()
                .into_space()
                .insert_dims(SpaceDim::Set, 0, output_arity),
        );
        let values = (0..space.as_space().dim(SpaceDim::Set))
            .filter(|pos| !range.contains(pos))
            .map(|pos| {
                Aff::var_on_local_space(
                    LocalSpace::from(space.clone().into_space()),
                    AffCoeffDim::In,
                    pos,
                )
                .retag()
            })
            .collect::<Vec<_>>();
        MultiAff::from_components(MapSpace::from_domain_and_range(space, output), values)
    }
}

impl<A: TupleSpec, B: TupleSpec, R: TupleSpec> MultiAff<Pair<A, B>, R> {
    /// Reverses a wrapped domain tuple.
    pub fn domain_reverse(self) -> MultiAff<Pair<B, A>, R> {
        let (space, payload) = self.handle.into_parts();
        let mut target = space.domain_reverse().into_space();
        for pos in 0..target.dim(SpaceDim::Out) {
            target = target.reset_dim_id(SpaceDim::Out, pos);
        }
        let target = MapSpace::from_valid_space(target);
        let values = payload
            .get()
            .elements()
            .iter()
            .cloned()
            .map(|value| value.retag::<Pair<A, B>>().domain_reverse().erase())
            .collect();
        MultiAff {
            handle: TypedMapHandle::new_checked(target, MultiData::new(values), validate_multi_aff),
        }
    }
}

impl<R: TupleSpec> MultiAff<Dyn, R> {
    /// Removes the dynamic domain tuple identifier.
    pub fn reset_domain_tuple_id(self) -> MultiAff<Dyn, R> {
        self.set_tuple_metadata(SpaceTuple::In, None)
    }

    /// Replaces the dynamic domain tuple identifier.
    pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> MultiAff<Dyn, R> {
        let id = id
            .into_id_arg()
            .resolve(self.handle.space().as_space().ctx());
        self.set_tuple_metadata(SpaceTuple::In, Some(id))
    }

    /// Replaces the dynamic domain tuple name.
    pub fn set_domain_tuple_name<'a>(self, name: impl IntoName<'a>) -> MultiAff<Dyn, R> {
        let id = Id::new(
            self.handle.space().as_space().ctx(),
            name.into_name().as_ref(),
        );
        self.set_tuple_metadata(SpaceTuple::In, Some(id))
    }
}

impl<D: TupleSpec> MultiAff<D, Dyn> {
    /// Removes the dynamic range tuple identifier.
    pub fn reset_range_tuple_id(self) -> MultiAff<D, Dyn> {
        self.set_tuple_metadata(SpaceTuple::Out, None)
    }

    /// Replaces the dynamic range tuple identifier.
    pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> MultiAff<D, Dyn> {
        let id = id
            .into_id_arg()
            .resolve(self.handle.space().as_space().ctx());
        self.set_tuple_metadata(SpaceTuple::Out, Some(id))
    }

    /// Replaces the dynamic range tuple name.
    pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> MultiAff<D, Dyn> {
        let id = Id::new(
            self.handle.space().as_space().ctx(),
            name.into_name().as_ref(),
        );
        self.set_tuple_metadata(SpaceTuple::Out, Some(id))
    }
}

impl MultiAff<Dyn, Dyn> {
    /// Replaces payload-bearing identifiers by name-only identifiers.
    pub fn reset_user(self) -> MultiAff<Dyn, Dyn> {
        let (space, payload) = self.handle.into_parts();
        let target = MapSpace::from_valid_space(space.as_space().clone().reset_user());
        let domain = target.clone().domain().into_space();
        let values = payload
            .get()
            .elements()
            .iter()
            .cloned()
            .map(|value| value.with_domain_space(domain.clone()))
            .collect();
        MultiAff {
            handle: TypedMapHandle::new_checked(target, MultiData::new(values), validate_multi_aff),
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> MultiAff<D, R> {
    fn set_tuple_metadata(self, tuple: SpaceTuple, id: Option<Id>) -> MultiAff<D, R> {
        let (space, payload) = self.handle.into_parts();
        let target_space = match id.as_ref() {
            Some(id) => space.as_space().clone().set_tuple_id(tuple, id),
            None => space.as_space().clone().reset_tuple_id(tuple),
        };
        let target = MapSpace::from_valid_space(target_space);
        let values = if tuple == SpaceTuple::Out {
            payload.get().elements().to_vec()
        } else {
            let domain = target.clone().domain().into_space();
            payload
                .get()
                .elements()
                .iter()
                .cloned()
                .map(|value| value.with_domain_space(domain.clone()))
                .collect()
        };
        MultiAff {
            handle: TypedMapHandle::new_checked(target, MultiData::new(values), validate_multi_aff),
        }
    }
}

impl<S: TupleSpec> Clone for Aff<S> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
            invariant: PhantomData,
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> Clone for MultiAff<D, R> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

fn normalize_integer_row(row: &mut [Integer]) {
    let mut gcd = Integer::zero();
    for value in row.iter() {
        gcd.gcd_assign(value);
    }
    if !gcd.is_zero() && !gcd.is_one() {
        for value in row {
            value.div_exact_assign(&gcd);
        }
    }
}

fn substitute_integer_expression(
    row: &mut [Integer],
    coefficient_column: usize,
    substitute: &[Integer],
) {
    assert!(
        coefficient_column > 0 && coefficient_column < row.len() && substitute.len() <= row.len(),
        "integer-expression substitution layout mismatch"
    );
    let coefficient = row[coefficient_column].clone();
    row[coefficient_column].assign_i64(0);
    let denominator = substitute[0].clone();
    for column in 1..substitute.len() {
        let original = row[column].clone();
        row[column].set_mul(&denominator, &original);
        row[column].add_mul(&coefficient, &substitute[column]);
    }
    for value in &mut row[substitute.len()..] {
        value.mul_assign(&denominator);
    }
    row[0].mul_assign(&denominator);
}

fn normalize_division_row(row: &mut [Integer]) {
    let mut gcd = Integer::zero();
    for value in &row[2..] {
        gcd.gcd_assign(value);
    }
    gcd.gcd_assign(&row[0]);
    if gcd.is_zero() || gcd.is_one() {
        return;
    }
    for value in &mut row[2..] {
        value.div_exact_assign(&gcd);
    }
    row[0].div_exact_assign(&gcd);
    row[1] = Integer::div_rem_floor(&row[1], &gcd).0;
}

fn plug_in_integral_divisions(
    expression: &mut [Integer],
    divisions: &mut DenseMatrix,
    ordinary: usize,
) {
    for division in 0..divisions.rows() {
        if !divisions.element(division, 0).is_one() {
            continue;
        }
        let substitute = divisions.row(division).to_vec();
        let coefficient_column = 2 + ordinary + division;
        for later in division + 1..divisions.rows() {
            if divisions.element(later, coefficient_column).is_zero() {
                continue;
            }
            substitute_integer_expression(
                divisions.row_mut(later),
                coefficient_column,
                &substitute,
            );
            normalize_division_row(divisions.row_mut(later));
        }
        substitute_integer_expression(expression, coefficient_column, &substitute);
    }
}

fn plug_in_unit_divisions(divisions: &mut DenseMatrix, ordinary: usize) {
    for division in 1..divisions.rows() {
        for earlier in 0..division {
            let coefficient_column = 2 + ordinary + earlier;
            if !divisions.element(division, coefficient_column).is_one() {
                continue;
            }
            let substitute = divisions.row(earlier).to_vec();
            substitute_integer_expression(
                divisions.row_mut(division),
                coefficient_column,
                &substitute,
            );
            normalize_division_row(divisions.row_mut(division));
        }
    }
}

fn compare_division_rows(divisions: &DenseMatrix, left: usize, right: usize) -> Ordering {
    let base = divisions.cols() - divisions.rows();
    let left_row = divisions.row(left);
    let right_row = divisions.row(right);
    let left_last = if left_row[0].is_zero() {
        base + left
    } else {
        left_row
            .iter()
            .rposition(|value| !value.is_zero())
            .unwrap_or(0)
    };
    let right_last = if right_row[0].is_zero() {
        base + right
    } else {
        right_row
            .iter()
            .rposition(|value| !value.is_zero())
            .unwrap_or(0)
    };
    left_last
        .cmp(&right_last)
        .then_with(|| left_row.cmp(right_row))
}

fn sort_and_merge_divisions(
    expression: &mut [Integer],
    divisions: &mut DenseMatrix,
    ordinary: usize,
) {
    for insertion in 1..divisions.rows() {
        let mut position = insertion;
        while position > 0 {
            match compare_division_rows(divisions, position - 1, position) {
                Ordering::Less => break,
                Ordering::Equal => {
                    let left = 2 + ordinary + position - 1;
                    let right = 2 + ordinary + position;
                    let merged = expression[right].clone();
                    expression[left].add_assign(&merged);
                    expression[right].assign_i64(0);
                }
                Ordering::Greater => {
                    divisions.swap_cols(2 + ordinary + position - 1, 2 + ordinary + position);
                    divisions.swap_rows(position - 1, position);
                    expression.swap(2 + ordinary + position - 1, 2 + ordinary + position);
                }
            }
            position -= 1;
        }
    }
}

fn remove_unused_divisions(
    expression: &mut Vec<Integer>,
    divisions: &mut DenseMatrix,
    ordinary: usize,
) {
    let count = divisions.rows();
    let mut active = expression[2..]
        .iter()
        .map(|coefficient| !coefficient.is_zero())
        .collect::<Vec<_>>();
    loop {
        let mut changed = false;
        for division in 0..count {
            if !active[ordinary + division] {
                continue;
            }
            for dependency in 0..ordinary + count {
                if active[dependency] || divisions.element(division, 2 + dependency).is_zero() {
                    continue;
                }
                active[dependency] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for division in (0..count).rev() {
        if active[ordinary + division] {
            continue;
        }
        let column = 2 + ordinary + division;
        expression.remove(column);
        divisions.drop_rows(division..division + 1);
        divisions.drop_cols(column..column + 1);
    }
}

fn rational_parts(context: &Context, value: Val) -> (Integer, Integer) {
    assert!(value.is_rational(), "expected a finite rational value");
    let denominator_value = value
        .denominator()
        .expect("rational value must have a denominator");
    let numerator_value = value * denominator_value.clone();
    (
        crate::low_level::vec::integer_from_val(context, numerator_value),
        crate::low_level::vec::integer_from_val(context, denominator_value),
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

fn space_dim(dim: LocalSpaceDim) -> SpaceDim {
    match dim {
        LocalSpaceDim::Param => SpaceDim::Param,
        LocalSpaceDim::Set => SpaceDim::Set,
        LocalSpaceDim::In => SpaceDim::In,
        LocalSpaceDim::Out => SpaceDim::Out,
        LocalSpaceDim::Div => panic!("local divisions are not ordinary dimensions"),
    }
}

fn map_space_dim(dim: MapDim) -> SpaceDim {
    match dim {
        MapDim::Param => SpaceDim::Param,
        MapDim::In => SpaceDim::In,
        MapDim::Out => SpaceDim::Out,
    }
}

fn validate_multi_aff<D: TupleSpec, R: TupleSpec>(
    space: &MapSpace<D, R>,
    data: &MultiData<Aff<Dyn>>,
) {
    assert_eq!(
        data.elements().len(),
        space.as_space().dim(SpaceDim::Out),
        "multi-affine component count does not match its range"
    );
    let domain = space.clone().domain().erase();
    for component in data.elements() {
        assert!(
            component.ctx().same_context(space.as_space().ctx())
                && component.domain_space() == domain,
            "multi-affine component domain does not match its map space"
        );
    }
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    use super::*;
    use crate::{Parse, Set, Space};

    assert_not_impl_any!(Aff<Dyn>: Send, Sync, PartialEq);
    assert_not_impl_any!(MultiAff<Dyn, Dyn>: Send, Sync, PartialEq);

    #[test]
    fn nan_mutation_dependency_and_scale_contracts_match_c() {
        let context = Context::new();
        let domain = SetSpace::<Dyn>::from_valid_space(Space::parse(&context, "{ [i] }").unwrap());
        let nan = Aff::nan_on_domain(domain.clone());
        assert!(nan.denominator().is_nan());
        assert!(!nan.plain_is_equal(&nan));
        assert!(nan.clone().set_constant(7).is_nan());
        assert!(nan.clone().set_coefficient(AffCoeffDim::In, 0, 9).is_nan());
        assert!(
            nan.clone()
                .add_coefficient(AffCoeffDim::In, 0, Val::nan(&context))
                .is_nan()
        );

        let zero = Aff::zero_on_domain(domain);
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                zero.clone().set_constant(Val::nan(&context))
            }))
            .is_err()
        );
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                zero.clone()
                    .set_coefficient(AffCoeffDim::In, 0, Val::nan(&context))
            }))
            .is_err()
        );
        assert!(catch_unwind(AssertUnwindSafe(|| zero.clone().scale_down(0))).is_err());
        assert!(catch_unwind(AssertUnwindSafe(|| zero.clone().scale_down(-1))).is_err());

        let with_unused_local = zero.add_local_divs(1);
        assert!(with_unused_local.involves_locals());
        assert!(!with_unused_local.involves_dims(AffCoeffDim::Div, ..));

        let dependent = Aff::parse(&context, "{ [i] -> [(floor(i/2))] }").unwrap();
        assert!(dependent.involves_dims(AffCoeffDim::In, 0..1));
    }

    #[test]
    fn affine_rows_are_normalized_cow_and_strict_loci_use_integer_numerators() {
        let context = Context::new();
        let aff = Aff::parse(&context, "{ [i] -> [((3i + 1)/2)] }").unwrap();
        assert_eq!(aff.denominator(), Val::from_i64(&context, 2));
        assert_eq!(aff.constant(), Val::parse(&context, "1/2").unwrap());
        assert_eq!(
            aff.coefficient(AffCoeffDim::In, 0),
            Val::parse(&context, "3/2").unwrap()
        );

        let allocations = measure(|| {
            let _ = black_box(aff.clone());
        });
        assert_eq!(allocations.count_total, 0);
        let branch = aff.clone().add_constant(1);
        assert!(!aff.handle.ptr_eq(&branch.handle));
        assert_eq!(aff.constant(), Val::parse(&context, "1/2").unwrap());

        let half = Aff::parse(&context, "{ [i] -> [(i/2)] }").unwrap();
        let zero = Aff::zero_on_domain(half.domain_space());
        let strict = half.gt_set(zero);
        let expected = Set::parse(&context, "{ [i] : i >= 1 }").unwrap();
        assert!(strict.plain_is_equal(&expected));
    }

    #[test]
    fn floor_and_division_normalization_follow_the_c_algorithm() {
        let context = Context::new();
        let constant = Aff::parse(&context, "{ [i] -> [(1/2)] }").unwrap();
        assert_eq!(constant.floor().to_string(), "{ [i] -> [(0)] }");

        let half = Aff::parse(&context, "{ [i] -> [(i/2)] }").unwrap();
        let floored = half.floor();
        let expected = Aff::parse(&context, "{ [i] -> [(floor(i/2))] }").unwrap();
        assert!(floored.plain_is_equal(&expected));

        let cancelled = expected.clone().sub(expected);
        assert_eq!(cancelled.dim(AffCoeffDim::Div), 0);
        assert_eq!(cancelled.to_string(), "{ [i] -> [(0)] }");

        let nested = Aff::parse(&context, "{ [i] -> [(floor((1 + floor(i/2))/3))] }").unwrap();
        let flattened = Aff::parse(&context, "{ [i] -> [(floor((i + 2)/6))] }").unwrap();
        assert!(nested.plain_is_equal(&flattened));
        assert_eq!(nested.dim(AffCoeffDim::Div), 1);
    }

    #[test]
    fn local_division_alignment_and_multi_aff_cycle_are_complete() {
        let context = Context::new();
        let first = Aff::parse(&context, "{ [i] -> [(floor(i/2))] }").unwrap();
        let second = Aff::parse(&context, "{ [i] -> [(floor((i + 1)/3))] }").unwrap();
        let domain = first.domain_space();
        let range = SetSpace::<Anonymous>::from_valid_space(
            domain
                .as_space()
                .clone()
                .params()
                .set_from_params()
                .into_space()
                .insert_dims(SpaceDim::Set, 0, 2),
        );
        let space = MapSpace::from_domain_and_range(domain, range);
        let multi = MultiAff::from_components(space, [first, second]);
        let allocations = measure(|| {
            let _ = black_box(multi.clone());
        });
        assert_eq!(allocations.count_total, 0);
        assert_eq!(multi.components().len(), 2);
        assert_eq!(multi.component(0).dim(AffCoeffDim::Div), 2);
        assert_eq!(multi.component(1).dim(AffCoeffDim::Div), 2);
        let graph = match multi.clone().try_into_basic_map() {
            Ok(graph) => graph,
            Err(_) => panic!("compatible MultiAff must lower to a basic map"),
        };
        assert_eq!(graph.dim(crate::BasicMapDim::Div), 2);

        let replacement = Aff::parse(&context, "{ [i] -> [(floor((i + 2)/5))] }").unwrap();
        let replaced = multi.set_component(1, replacement);
        assert_eq!(replaced.component(0).dim(AffCoeffDim::Div), 3);
        assert_eq!(replaced.component(1).dim(AffCoeffDim::Div), 3);
    }

    #[test]
    fn multi_aff_binary_operations_align_named_parameters() {
        let context = Context::new();
        let left = MultiAff::from(Aff::parse(&context, "[n] -> { A[i] -> [(i + n)] }").unwrap());
        let right = MultiAff::from(Aff::parse(&context, "[m] -> { A[i] -> [(i + m)] }").unwrap());
        let sum = left.add(right);
        assert_eq!(sum.handle.space().as_space().dim(SpaceDim::Param), 2);
        assert_eq!(
            sum.component(0).find_dim_by_name(AffCoeffDim::Param, "m"),
            Some(0)
        );
        assert_eq!(
            sum.component(0).find_dim_by_name(AffCoeffDim::Param, "n"),
            Some(1)
        );

        let model = Space::parse(&context, "[m, n] -> { A[i] }").unwrap();
        assert_eq!(
            sum.align_params(model).domain_space().to_string(),
            "[m, n] -> { A[i] }"
        );
    }
}
