//! Initialized exact-integer matrices and exact structural algorithms.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Bound, Range, RangeBounds};

use crate::private::coeff::DenseMatrix;
use crate::private::int::Integer;
use crate::private::shared::{CloneForWrite, CowHandle};
use crate::{Context, IntoVal, Val};

use super::vec::{IntVec, assert_compatible, integer_from_val, integer_to_val, normalize_row};

/// A recoverable exact-matrix domain failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MatrixError {
    /// A square solve matrix is singular.
    Singular,
    /// A matrix has fewer independent rows than the operation requires.
    RankDeficient {
        /// The exact computed rank.
        rank: usize,
        /// The rank required by the operation.
        required: usize,
    },
    /// The selected square-matrix row prefix is not a primitive lattice basis.
    NonPrimitivePrefix {
        /// The number of prefix rows that were checked.
        rows: usize,
    },
}

impl fmt::Display for MatrixError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Singular => formatter.write_str("matrix is singular"),
            Self::RankDeficient { rank, required } => {
                write!(
                    formatter,
                    "matrix rank {rank} is below required rank {required}"
                )
            }
            Self::NonPrimitivePrefix { rows } => {
                write!(
                    formatter,
                    "first {rows} matrix rows are not a primitive lattice basis"
                )
            }
        }
    }
}

impl std::error::Error for MatrixError {}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum SetOrderBlock {
    Constant,
    Param,
    Set,
    Div,
}

/// A validated external coefficient-block order for basic-set matrices.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SetMatrixOrder([SetOrderBlock; 4]);

impl SetMatrixOrder {
    /// Canonical `[constant, parameters, set, divisions]` order.
    pub const CANONICAL: Self = Self([
        SetOrderBlock::Constant,
        SetOrderBlock::Param,
        SetOrderBlock::Set,
        SetOrderBlock::Div,
    ]);

    /// Builds an order from the external position of every canonical block.
    ///
    /// Each position must occur exactly once in `0..4`.
    pub fn new(constant: usize, parameters: usize, set: usize, divisions: usize) -> Self {
        let positions = [constant, parameters, set, divisions];
        validate_positions(&positions);
        let canonical = [
            SetOrderBlock::Constant,
            SetOrderBlock::Param,
            SetOrderBlock::Set,
            SetOrderBlock::Div,
        ];
        let mut blocks = canonical;
        for (block, position) in canonical.into_iter().zip(positions) {
            blocks[position] = block;
        }
        Self(blocks)
    }

    pub(crate) fn canonical_positions(&self) -> [usize; 4] {
        let mut positions = [0; 4];
        for (position, block) in self.0.into_iter().enumerate() {
            positions[set_block_index(block)] = position;
        }
        positions
    }
}

impl Default for SetMatrixOrder {
    fn default() -> Self {
        Self::CANONICAL
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum MapOrderBlock {
    Constant,
    Param,
    In,
    Out,
    Div,
}

/// A validated external coefficient-block order for basic-map matrices.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MapMatrixOrder([MapOrderBlock; 5]);

impl MapMatrixOrder {
    /// Canonical `[constant, parameters, input, output, divisions]` order.
    pub const CANONICAL: Self = Self([
        MapOrderBlock::Constant,
        MapOrderBlock::Param,
        MapOrderBlock::In,
        MapOrderBlock::Out,
        MapOrderBlock::Div,
    ]);

    /// Builds an order from the external position of every canonical block.
    ///
    /// Each position must occur exactly once in `0..5`.
    pub fn new(
        constant: usize,
        parameters: usize,
        input: usize,
        output: usize,
        divisions: usize,
    ) -> Self {
        let positions = [constant, parameters, input, output, divisions];
        validate_positions(&positions);
        let canonical = [
            MapOrderBlock::Constant,
            MapOrderBlock::Param,
            MapOrderBlock::In,
            MapOrderBlock::Out,
            MapOrderBlock::Div,
        ];
        let mut blocks = canonical;
        for (block, position) in canonical.into_iter().zip(positions) {
            blocks[position] = block;
        }
        Self(blocks)
    }

    pub(crate) fn canonical_positions(&self) -> [usize; 5] {
        let mut positions = [0; 5];
        for (position, block) in self.0.into_iter().enumerate() {
            positions[map_block_index(block)] = position;
        }
        positions
    }
}

impl Default for MapMatrixOrder {
    fn default() -> Self {
        Self::CANONICAL
    }
}

fn validate_positions<const N: usize>(positions: &[usize; N]) {
    assert!(
        positions.iter().all(|&position| position < N),
        "matrix block position is out of bounds"
    );
    let mut seen = [false; N];
    for &position in positions {
        assert!(!seen[position], "matrix block position is duplicated");
        seen[position] = true;
    }
    assert!(seen.into_iter().all(|present| present));
}

fn set_block_index(block: SetOrderBlock) -> usize {
    match block {
        SetOrderBlock::Constant => 0,
        SetOrderBlock::Param => 1,
        SetOrderBlock::Set => 2,
        SetOrderBlock::Div => 3,
    }
}

fn map_block_index(block: MapOrderBlock) -> usize {
    match block {
        MapOrderBlock::Constant => 0,
        MapOrderBlock::Param => 1,
        MapOrderBlock::In => 2,
        MapOrderBlock::Out => 3,
        MapOrderBlock::Div => 4,
    }
}

/// An opaque initialized exact-integer matrix.
#[must_use]
pub struct IntMat {
    handle: CowHandle<IntMatData>,
}

pub(crate) struct IntMatData {
    context: Context,
    matrix: DenseMatrix,
}

impl CloneForWrite for IntMatData {
    fn clone_for_write(&self) -> Self {
        Self {
            context: self.context.clone(),
            matrix: self.matrix.clone(),
        }
    }
}

impl IntMat {
    /// Creates a fully initialized zero matrix.
    pub fn zero(ctx: &Context, rows: usize, cols: usize) -> Self {
        let operation = ctx.operation();
        let matrix = DenseMatrix::zero(rows, cols);
        for _ in matrix.data() {
            operation.checkpoint();
        }
        Self::from_matrix(ctx, matrix)
    }

    /// Creates a square identity matrix.
    pub fn identity(ctx: &Context, size: usize) -> Self {
        let mut result = Self::zero(ctx, size, size);
        for index in 0..size {
            result
                .handle
                .make_mut()
                .matrix
                .element_mut(index, index)
                .assign_i64(1);
        }
        result
    }

    /// Lifts a vector into a one-row matrix.
    pub fn from_row(row: IntVec) -> Self {
        Self::from_matrix(row.ctx(), row.matrix().clone())
    }

    /// Returns the Context retained by this matrix.
    pub fn ctx(&self) -> &Context {
        &self.handle.get().context
    }

    /// Writes the C `isl_mat_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns the row count.
    pub fn rows(&self) -> usize {
        self.matrix().rows()
    }

    /// Returns the column count.
    pub fn cols(&self) -> usize {
        self.matrix().cols()
    }

    /// Returns one matrix element as an exact integer [`Val`].
    pub fn element(&self, row: usize, col: usize) -> Val {
        integer_to_val(self.ctx(), self.matrix().element(row, col))
    }

    /// Replaces one element with an integral value.
    pub fn set_element(mut self, row: usize, col: usize, value: impl IntoVal) -> Self {
        let value = integer_from_val(self.ctx(), value.into_val(self.ctx()));
        self.ctx().operation().checkpoint();
        self.handle.make_mut().matrix.set_element(row, col, &value);
        self
    }

    /// Returns exact structural equality after checking Context compatibility.
    pub fn is_equal(&self, other: &Self) -> bool {
        self.assert_compatible(other);
        self.matrix() == other.matrix()
    }

    /// Inserts zero rows before `pos`.
    pub fn insert_zero_rows(mut self, pos: usize, n: usize) -> Self {
        assert!(pos <= self.rows(), "matrix row position is out of bounds");
        if n == 0 {
            return self;
        }
        let operation = self.ctx().operation();
        for _ in 0..n.saturating_mul(self.cols()) {
            operation.checkpoint();
        }
        self.handle.make_mut().matrix.insert_zero_rows(pos, n);
        self
    }

    /// Appends zero rows.
    pub fn append_zero_rows(self, n: usize) -> Self {
        let pos = self.rows();
        self.insert_zero_rows(pos, n)
    }

    /// Inserts zero columns before `pos`.
    pub fn insert_zero_cols(mut self, pos: usize, n: usize) -> Self {
        assert!(
            pos <= self.cols(),
            "matrix column position is out of bounds"
        );
        if n == 0 {
            return self;
        }
        let operation = self.ctx().operation();
        for _ in 0..n.saturating_mul(self.rows()) {
            operation.checkpoint();
        }
        self.handle.make_mut().matrix.insert_zero_cols(pos, n);
        self
    }

    /// Appends zero columns.
    pub fn append_zero_cols(self, n: usize) -> Self {
        let pos = self.cols();
        self.insert_zero_cols(pos, n)
    }

    /// Removes a normalized row range.
    pub fn drop_rows(mut self, range: impl RangeBounds<usize>) -> Self {
        let range = normalize_range(range, self.rows(), "row");
        self.handle.make_mut().matrix.drop_rows(range);
        self
    }

    /// Removes a normalized column range.
    pub fn drop_cols(mut self, range: impl RangeBounds<usize>) -> Self {
        let range = range_bounds(range, self.cols(), "column");
        if range.is_empty() {
            return self;
        }
        assert!(
            range.end <= self.cols(),
            "matrix column range is out of bounds"
        );
        self.handle.make_mut().matrix.drop_cols(range);
        self
    }

    /// Moves a source column range to the destination range beginning at `dst`.
    pub fn move_cols(mut self, dst: usize, src: impl RangeBounds<usize>) -> Self {
        let src = range_bounds(src, self.cols(), "column");
        if src.is_empty() || dst == src.start {
            return self;
        }
        assert!(
            src.end <= self.cols(),
            "matrix column range is out of bounds"
        );
        assert!(
            dst.checked_add(src.len())
                .is_some_and(|end| end <= self.cols()),
            "destination column range is out of bounds"
        );
        self.handle.make_mut().matrix.move_cols(dst, src);
        self
    }

    /// Exchanges two columns.
    pub fn swap_cols(mut self, a: usize, b: usize) -> Self {
        self.handle.make_mut().matrix.swap_cols(a, b);
        self
    }

    /// Exchanges two rows.
    pub fn swap_rows(mut self, a: usize, b: usize) -> Self {
        self.handle.make_mut().matrix.swap_rows(a, b);
        self
    }

    /// Returns the vertical concatenation of matrices with equal column counts.
    pub fn concat_rows(self, bottom: Self) -> Self {
        self.assert_compatible(&bottom);
        assert_eq!(
            self.cols(),
            bottom.cols(),
            "matrix column counts do not match"
        );
        if self.rows() == 0 {
            return bottom;
        }
        if bottom.rows() == 0 {
            return self;
        }
        let rows = self
            .rows()
            .checked_add(bottom.rows())
            .expect("matrix row count overflow");
        let operation = self.ctx().operation();
        let mut data = Vec::with_capacity(rows * self.cols());
        for value in self.matrix().data().iter().chain(bottom.matrix().data()) {
            operation.checkpoint();
            data.push(value.clone());
        }
        Self::from_matrix(self.ctx(), DenseMatrix::from_data(rows, self.cols(), data))
    }

    /// Appends one initialized row.
    pub fn append_row(self, bottom: IntVec) -> Self {
        self.assert_vector_compatible(&bottom);
        assert_eq!(self.cols(), bottom.len(), "row width does not match matrix");
        self.concat_rows(Self::from_row(bottom))
    }

    /// Forms the ordinary block-diagonal matrix.
    pub fn block_diagonal(self, other: Self) -> Self {
        self.assert_compatible(&other);
        let rows = self
            .rows()
            .checked_add(other.rows())
            .expect("matrix row count overflow");
        let cols = self
            .cols()
            .checked_add(other.cols())
            .expect("matrix column count overflow");
        let operation = self.ctx().operation();
        let mut result = DenseMatrix::zero(rows, cols);
        for row in 0..self.rows() {
            for col in 0..self.cols() {
                operation.checkpoint();
                result.set_element(row, col, self.matrix().element(row, col));
            }
        }
        for row in 0..other.rows() {
            for col in 0..other.cols() {
                operation.checkpoint();
                result.set_element(
                    self.rows() + row,
                    self.cols() + col,
                    other.matrix().element(row, col),
                );
            }
        }
        Self::from_matrix(self.ctx(), result)
    }

    /// Forms the affine-coordinate-aware direct sum.
    pub fn affine_direct_sum(self, other: Self) -> Self {
        self.assert_compatible(&other);
        assert_eq!(self.rows(), other.rows(), "affine row counts do not match");
        assert!(
            self.rows() >= 1,
            "affine matrix must contain a denominator row"
        );
        assert!(
            self.cols() >= 1 && other.cols() >= 1,
            "affine matrix must contain a denominator column"
        );
        assert!(
            self.matrix().row(0)[1..].iter().all(Integer::is_zero)
                && other.matrix().row(0)[1..].iter().all(Integer::is_zero),
            "affine denominator rows contain nonzero coordinates"
        );
        let rows = self.rows();
        let cols = self
            .cols()
            .checked_add(other.cols())
            .and_then(|sum| sum.checked_sub(1))
            .expect("affine matrix column count overflow");
        let operation = self.ctx().operation();
        let mut result = DenseMatrix::zero(rows, cols);
        let left_denominator = self.matrix().element(0, 0);
        let right_denominator = other.matrix().element(0, 0);
        assert!(
            !left_denominator.is_zero() && !right_denominator.is_zero(),
            "affine denominator is zero"
        );
        let mut common = Integer::zero();
        common.set_lcm(left_denominator, right_denominator);
        result.set_element(0, 0, &common);
        let mut left_factor = Integer::zero();
        left_factor.set_div_exact(&common, left_denominator);
        let mut right_factor = Integer::zero();
        right_factor.set_div_exact(&common, right_denominator);
        for row in 1..rows {
            operation.checkpoint();
            let mut constant = Integer::zero();
            constant.set_mul(&left_factor, self.matrix().element(row, 0));
            constant.add_mul(&right_factor, other.matrix().element(row, 0));
            result.set_element(row, 0, &constant);
            for col in 1..self.cols() {
                operation.checkpoint();
                let mut value = self.matrix().element(row, col).clone();
                value.mul_assign(&left_factor);
                result.set_element(row, col, &value);
            }
            for col in 1..other.cols() {
                operation.checkpoint();
                let mut value = other.matrix().element(row, col).clone();
                value.mul_assign(&right_factor);
                result.set_element(row, self.cols() + col - 1, &value);
            }
        }
        Self::from_matrix(self.ctx(), result)
    }

    /// Embeds a linear matrix into homogeneous affine coordinates.
    pub fn linear_to_affine(self) -> Self {
        let operation = self.ctx().operation();
        let mut result = DenseMatrix::zero(
            self.rows()
                .checked_add(1)
                .expect("matrix row count overflow"),
            self.cols()
                .checked_add(1)
                .expect("matrix column count overflow"),
        );
        result.element_mut(0, 0).assign_i64(1);
        for row in 0..self.rows() {
            for col in 0..self.cols() {
                operation.checkpoint();
                result.set_element(row + 1, col + 1, self.matrix().element(row, col));
            }
        }
        Self::from_matrix(self.ctx(), result)
    }

    /// Returns the matrix transpose.
    pub fn transpose(self) -> Self {
        let (context, mut matrix) = self.into_candidate_matrix();
        let operation = context.operation();
        if matrix.rows() == matrix.cols() {
            for row in 0..matrix.rows() {
                for col in row + 1..matrix.cols() {
                    operation.checkpoint();
                    let left = matrix.element(row, col).clone();
                    let right = matrix.element(col, row).clone();
                    matrix.set_element(row, col, &right);
                    matrix.set_element(col, row, &left);
                }
            }
            Self::from_matrix(&context, matrix)
        } else {
            for _ in matrix.data() {
                operation.checkpoint();
            }
            Self::from_matrix(&context, matrix.transpose())
        }
    }

    /// Computes the exact matrix product.
    pub fn product(self, other: Self) -> Self {
        self.assert_compatible(&other);
        assert_eq!(
            self.cols(),
            other.rows(),
            "matrix product shapes do not match"
        );
        let operation = self.ctx().operation();
        let mut result = DenseMatrix::zero(self.rows(), other.cols());
        for row in 0..self.rows() {
            for inner in 0..self.cols() {
                if self.matrix().element(row, inner).is_zero() {
                    continue;
                }
                for col in 0..other.cols() {
                    operation.checkpoint();
                    result.element_mut(row, col).add_mul(
                        self.matrix().element(row, inner),
                        other.matrix().element(inner, col),
                    );
                }
            }
        }
        Self::from_matrix(self.ctx(), result)
    }

    /// Multiplies this matrix by a column vector.
    pub fn mul_vector(self, vector: IntVec) -> IntVec {
        self.assert_vector_compatible(&vector);
        assert_eq!(
            self.cols(),
            vector.len(),
            "matrix/vector product shapes do not match"
        );
        let operation = self.ctx().operation();
        let mut result = DenseMatrix::zero(1, self.rows());
        for row in 0..self.rows() {
            for col in 0..self.cols() {
                operation.checkpoint();
                result.element_mut(0, row).add_mul(
                    self.matrix().element(row, col),
                    vector.matrix().element(0, col),
                );
            }
        }
        IntVec::from_matrix(self.ctx(), result)
    }

    pub(crate) fn left_mul_vector(self, vector: IntVec) -> IntVec {
        self.assert_vector_compatible(&vector);
        assert_eq!(
            self.rows(),
            vector.len(),
            "vector/matrix product shapes do not match"
        );
        let operation = self.ctx().operation();
        let mut result = DenseMatrix::zero(1, self.cols());
        for col in 0..self.cols() {
            for row in 0..self.rows() {
                operation.checkpoint();
                result.element_mut(0, col).add_mul(
                    vector.matrix().element(0, row),
                    self.matrix().element(row, col),
                );
            }
        }
        IntVec::from_matrix(self.ctx(), result)
    }

    /// Divides every entry by their non-negative common gcd.
    pub fn normalize(self) -> Self {
        let (context, mut matrix) = self.into_candidate_matrix();
        let operation = context.operation();
        let mut gcd = Integer::zero();
        for value in matrix.data() {
            operation.checkpoint();
            gcd.gcd_assign(value);
        }
        if !gcd.is_zero() {
            for value in matrix.data_mut() {
                operation.checkpoint();
                value.div_exact_assign(&gcd);
            }
        }
        Self::from_matrix(&context, matrix)
    }

    /// Normalizes one row by its non-negative gcd while preserving its signs.
    pub fn normalize_row(mut self, row: usize) -> Self {
        assert!(row < self.rows(), "matrix row is out of bounds");
        let context = self.ctx().clone();
        normalize_row(self.handle.make_mut().matrix.row_mut(row), &context);
        self
    }

    /// Returns the exact rank.
    pub fn rank(&self) -> usize {
        let (_, _, _, rank) = hermite(self.matrix().clone(), false, self.ctx());
        rank
    }

    /// Returns how many initial columns contain at least one nonzero entry.
    pub fn initial_non_zero_cols(&self) -> usize {
        (0..self.cols())
            .take_while(|&col| {
                (0..self.rows()).any(|row| !self.matrix().element(row, col).is_zero())
            })
            .count()
    }

    /// Returns whether the two row spaces have no new cross-matrix dependence.
    pub fn has_linearly_independent_rows(&self, other: &Self) -> bool {
        self.assert_compatible(other);
        assert_eq!(
            self.cols(),
            other.cols(),
            "matrix column counts do not match"
        );
        let left_rank = self.rank();
        if left_rank == 0 {
            return true;
        }
        let right_rank = other.rank();
        if right_rank == 0 {
            return true;
        }
        self.clone().concat_rows(other.clone()).rank() == left_rank + right_rank
    }

    /// Computes column Hermite form and both unimodular transforms.
    ///
    /// The result `(h, u, q)` satisfies `self * u = h` and `self = h * q`.
    pub fn left_hermite(self, negative: bool) -> (Self, Self, Self) {
        let (context, matrix) = self.into_candidate_matrix();
        let (h, u, q, _) = hermite(matrix, negative, &context);
        (
            Self::from_matrix(&context, h),
            Self::from_matrix(&context, u),
            Self::from_matrix(&context, q),
        )
    }

    /// Returns an exact integer basis for the right kernel.
    pub fn right_kernel(self) -> Self {
        let (context, matrix) = self.into_candidate_matrix();
        let (h, u, _, rank) = hermite(matrix, false, &context);
        let _ = h;
        let mut kernel = DenseMatrix::zero(u.rows(), u.cols() - rank);
        for row in 0..u.rows() {
            for col in rank..u.cols() {
                context.operation().checkpoint();
                kernel.set_element(row, col - rank, u.element(row, col));
            }
        }
        Self::from_matrix(&context, kernel)
    }

    /// Solves a square matrix product in C isl's common-denominator integer form.
    pub fn solve_matrix(self, right: Self) -> Result<Self, MatrixError> {
        self.assert_compatible(&right);
        assert_eq!(self.rows(), self.cols(), "solve matrix must be square");
        assert_eq!(
            self.rows(),
            right.rows(),
            "solve right-hand row count does not match"
        );
        let context = self.ctx().clone();
        inverse_product(
            self.into_candidate_matrix().1,
            right.into_candidate_matrix().1,
            &context,
        )
        .map(|matrix| Self::from_matrix(&context, matrix))
    }

    /// Solves a square matrix/vector product in common-denominator integer form.
    pub fn solve_vector(self, vector: IntVec) -> Result<IntVec, MatrixError> {
        self.assert_vector_compatible(&vector);
        assert_eq!(self.rows(), self.cols(), "solve matrix must be square");
        assert_eq!(
            self.rows(),
            vector.len(),
            "solve vector length does not match"
        );
        let context = self.ctx().clone();
        let mut right = DenseMatrix::zero(vector.len(), 1);
        for row in 0..vector.len() {
            right.set_element(row, 0, vector.matrix().element(0, row));
        }
        inverse_product(self.into_candidate_matrix().1, right, &context).map(|matrix| {
            let mut row = DenseMatrix::zero(1, matrix.rows());
            for index in 0..matrix.rows() {
                row.set_element(0, index, matrix.element(index, 0));
            }
            IntVec::from_matrix(&context, row)
        })
    }

    /// Computes the full square column transform returned by
    /// `isl_mat_right_inverse`.
    ///
    /// For a full-row-rank `m x n` matrix `M`, the returned `n x n` matrix
    /// `R` satisfies `M * R = [d I_m | 0]` for a common integer denominator
    /// `d`.
    pub fn right_inverse(self) -> Result<Self, MatrixError> {
        assert!(
            self.rows() <= self.cols(),
            "right inverse requires no more rows than columns"
        );
        let (context, matrix) = self.into_candidate_matrix();
        right_inverse(matrix, &context).map(|matrix| Self::from_matrix(&context, matrix))
    }

    /// Returns an exact-arithmetic basis for the original row space.
    pub fn row_basis(self) -> Self {
        let (context, matrix) = self.into_candidate_matrix();
        Self::from_matrix(&context, reverse_gauss(matrix, &context))
    }

    /// Returns lattice-basis rows that extend `self` to also span `basis`.
    pub fn row_basis_extension(self, basis: Self) -> Self {
        self.assert_compatible(&basis);
        assert_eq!(
            self.cols(),
            basis.cols(),
            "matrix column counts do not match"
        );
        let context = self.ctx().clone();
        let prefix_rows = self.rows();
        let matrix = self.concat_rows(basis).into_candidate_matrix().1;
        let (h, _, mut q, _) = hermite(matrix, false, &context);
        let prefix_rank = hermite_first_zero_col(&h, 0, prefix_rows);
        let combined_rank = hermite_first_zero_col(&h, prefix_rank, h.rows());
        q.drop_rows(combined_rank..q.rows());
        q.drop_rows(0..prefix_rank);
        Self::from_matrix(&context, q)
    }

    /// Completes a primitive square row prefix to a unimodular matrix.
    pub fn unimodular_complete(self, rows: usize) -> Result<Self, MatrixError> {
        assert_eq!(
            self.rows(),
            self.cols(),
            "unimodular completion requires a square matrix"
        );
        assert!(rows <= self.rows(), "prefix row count is out of bounds");
        let (context, mut matrix) = self.into_candidate_matrix();
        let mut prefix = DenseMatrix::zero(rows, matrix.cols());
        for row in 0..rows {
            for col in 0..matrix.cols() {
                prefix.set_element(row, col, matrix.element(row, col));
            }
        }
        let (h, _, q, _) = hermite(prefix, false, &context);
        if (0..rows).any(|row| !h.element(row, row).is_one()) {
            return Err(MatrixError::NonPrimitivePrefix { rows });
        }
        for row in rows..matrix.rows() {
            for col in 0..matrix.cols() {
                context.operation().checkpoint();
                matrix.set_element(row, col, q.element(row, col));
            }
        }
        Ok(Self::from_matrix(&context, matrix))
    }

    pub(crate) fn from_matrix(context: &Context, matrix: DenseMatrix) -> Self {
        Self {
            handle: CowHandle::new(IntMatData {
                context: context.clone(),
                matrix,
            }),
        }
    }

    pub(crate) fn matrix(&self) -> &DenseMatrix {
        &self.handle.get().matrix
    }

    pub(crate) fn same_allocation(&self, other: &Self) -> bool {
        self.handle.ptr_eq(&other.handle)
    }

    fn into_candidate_matrix(mut self) -> (Context, DenseMatrix) {
        let context = self.ctx().clone();
        let matrix = std::mem::replace(&mut self.handle.make_mut().matrix, DenseMatrix::zero(0, 0));
        (context, matrix)
    }

    fn assert_compatible(&self, other: &Self) {
        assert_compatible(self.ctx(), other.ctx());
    }

    fn assert_vector_compatible(&self, other: &IntVec) {
        assert_compatible(self.ctx(), other.ctx());
    }
}

impl Clone for IntMat {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl fmt::Display for IntMat {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.rows() == 0 {
            return formatter.write_str("[]");
        }
        for row in 0..self.rows() {
            if row == 0 {
                formatter.write_str("[[")?;
            } else {
                formatter.write_str("\n [")?;
            }
            for col in 0..self.cols() {
                if col != 0 {
                    formatter.write_str(",")?;
                }
                fmt::Display::fmt(self.matrix().element(row, col), formatter)?;
            }
            formatter.write_str("]")?;
        }
        formatter.write_str("]")
    }
}

impl fmt::Debug for IntMat {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("IntMat(")?;
        if self.rows() == 0 {
            formatter.write_str("[]")?;
        } else {
            formatter.write_str("[")?;
            for row in 0..self.rows() {
                if row != 0 {
                    formatter.write_str(",")?;
                }
                formatter.write_str("[")?;
                for col in 0..self.cols() {
                    if col != 0 {
                        formatter.write_str(",")?;
                    }
                    fmt::Display::fmt(self.matrix().element(row, col), formatter)?;
                }
                formatter.write_str("]")?;
            }
            formatter.write_str("]")?;
        }
        formatter.write_str(")")
    }
}

fn hermite(
    mut matrix: DenseMatrix,
    negative: bool,
    context: &Context,
) -> (DenseMatrix, DenseMatrix, DenseMatrix, usize) {
    let mut u = identity_matrix(matrix.cols());
    let mut q = identity_matrix(matrix.cols());
    let operation = context.operation();
    let mut col = 0;
    for row in 0..matrix.rows() {
        if col == matrix.cols() {
            break;
        }
        let Some(mut first) = abs_min_nonzero_in_row(&matrix, row, col..matrix.cols()) else {
            continue;
        };
        if first != col {
            exchange_columns(&mut matrix, &mut u, &mut q, row, first, col);
        }
        if matrix.element(row, col).sign() == Ordering::Less {
            oppose_column(&mut matrix, &mut u, &mut q, row, col);
        }
        first = col + 1;
        loop {
            let Some(next) =
                (first..matrix.cols()).find(|&candidate| !matrix.element(row, candidate).is_zero())
            else {
                break;
            };
            first = next;
            operation.checkpoint();
            let (quotient, _) =
                Integer::div_rem_floor(matrix.element(row, first), matrix.element(row, col));
            subtract_column(&mut matrix, &mut u, &mut q, row, col, first, &quotient);
            if !matrix.element(row, first).is_zero() {
                exchange_columns(&mut matrix, &mut u, &mut q, row, first, col);
            } else {
                first += 1;
            }
        }
        for earlier in 0..col {
            if matrix.element(row, earlier).is_zero() {
                continue;
            }
            operation.checkpoint();
            let (quotient, _) = if negative {
                Integer::div_rem_ceil(matrix.element(row, earlier), matrix.element(row, col))
            } else {
                Integer::div_rem_floor(matrix.element(row, earlier), matrix.element(row, col))
            };
            if !quotient.is_zero() {
                subtract_column(&mut matrix, &mut u, &mut q, row, col, earlier, &quotient);
            }
        }
        col += 1;
    }
    (matrix, u, q, col)
}

fn identity_matrix(size: usize) -> DenseMatrix {
    let mut matrix = DenseMatrix::zero(size, size);
    for index in 0..size {
        matrix.element_mut(index, index).assign_i64(1);
    }
    matrix
}

fn abs_min_nonzero_in_row(matrix: &DenseMatrix, row: usize, cols: Range<usize>) -> Option<usize> {
    cols.filter(|&col| !matrix.element(row, col).is_zero())
        .min_by(|&left, &right| {
            matrix
                .element(row, left)
                .cmp_abs(matrix.element(row, right))
        })
}

fn abs_min_nonzero_in_col(matrix: &DenseMatrix, col: usize, rows: Range<usize>) -> Option<usize> {
    rows.filter(|&row| !matrix.element(row, col).is_zero())
        .min_by(|&left, &right| {
            matrix
                .element(left, col)
                .cmp_abs(matrix.element(right, col))
        })
}

fn exchange_columns(
    matrix: &mut DenseMatrix,
    u: &mut DenseMatrix,
    q: &mut DenseMatrix,
    first_row: usize,
    a: usize,
    b: usize,
) {
    swap_column_suffix(matrix, first_row, a, b);
    u.swap_cols(a, b);
    q.swap_rows(a, b);
}

fn swap_column_suffix(matrix: &mut DenseMatrix, first_row: usize, a: usize, b: usize) {
    for row in first_row..matrix.rows() {
        let left = matrix.element(row, a).clone();
        let right = matrix.element(row, b).clone();
        matrix.set_element(row, a, &right);
        matrix.set_element(row, b, &left);
    }
}

fn oppose_column(
    matrix: &mut DenseMatrix,
    u: &mut DenseMatrix,
    q: &mut DenseMatrix,
    first_row: usize,
    col: usize,
) {
    for row in first_row..matrix.rows() {
        matrix.element_mut(row, col).neg_assign();
    }
    for row in 0..u.rows() {
        u.element_mut(row, col).neg_assign();
    }
    for value in q.row_mut(col) {
        value.neg_assign();
    }
}

fn subtract_column(
    matrix: &mut DenseMatrix,
    u: &mut DenseMatrix,
    q: &mut DenseMatrix,
    first_row: usize,
    source: usize,
    destination: usize,
    multiplier: &Integer,
) {
    let source_values = (first_row..matrix.rows())
        .map(|row| matrix.element(row, source).clone())
        .collect::<Vec<_>>();
    for (row, source_value) in (first_row..matrix.rows()).zip(source_values) {
        matrix
            .element_mut(row, destination)
            .sub_mul(multiplier, &source_value);
    }
    let source_values = (0..u.rows())
        .map(|row| u.element(row, source).clone())
        .collect::<Vec<_>>();
    for (row, source_value) in (0..u.rows()).zip(source_values) {
        u.element_mut(row, destination)
            .sub_mul(multiplier, &source_value);
    }
    let destination_row = q.row(destination).to_vec();
    for (value, source_value) in q.row_mut(source).iter_mut().zip(destination_row) {
        value.add_mul(multiplier, &source_value);
    }
}

fn inverse_product(
    mut left: DenseMatrix,
    mut right: DenseMatrix,
    context: &Context,
) -> Result<DenseMatrix, MatrixError> {
    let n = left.rows();
    if n == 0 {
        return Ok(right);
    }
    let operation = context.operation();
    for row in 0..n {
        let Some(pivot) = abs_min_nonzero_in_col(&left, row, row..n) else {
            return Err(MatrixError::Singular);
        };
        if pivot != row {
            left.swap_rows(pivot, row);
            right.swap_rows(pivot, row);
        }
        if left.element(row, row).sign() == Ordering::Less {
            negate_row_suffix(&mut left, row, row);
            negate_row_suffix(&mut right, row, 0);
        }
        let mut first = row + 1;
        loop {
            let Some(next) = (first..n).find(|&candidate| !left.element(candidate, row).is_zero())
            else {
                break;
            };
            first = next;
            operation.checkpoint();
            let (quotient, _) =
                Integer::div_rem_floor(left.element(first, row), left.element(row, row));
            subtract_row(&mut left, first, row, row, &quotient);
            subtract_row(&mut right, first, row, 0, &quotient);
            if !left.element(first, row).is_zero() {
                left.swap_rows(first, row);
                right.swap_rows(first, row);
            } else {
                first += 1;
            }
        }
        for earlier in 0..row {
            if left.element(earlier, row).is_zero() {
                continue;
            }
            operation.checkpoint();
            let mut gcd = Integer::zero();
            gcd.set_gcd(left.element(row, row), left.element(earlier, row));
            let mut earlier_factor = Integer::zero();
            earlier_factor.set_div_exact(left.element(earlier, row), &gcd);
            earlier_factor.neg_assign();
            let mut pivot_factor = Integer::zero();
            pivot_factor.set_div_exact(left.element(row, row), &gcd);
            combine_rows(
                &mut left,
                earlier,
                row,
                earlier,
                &pivot_factor,
                &earlier_factor,
            );
            combine_rows(&mut right, earlier, row, 0, &pivot_factor, &earlier_factor);
        }
    }
    let mut common = left.element(0, 0).clone();
    for row in 1..n {
        let mut next = Integer::zero();
        next.set_lcm(&common, left.element(row, row));
        common = next;
    }
    if common.is_zero() {
        return Err(MatrixError::Singular);
    }
    for row in 0..n {
        operation.checkpoint();
        let mut factor = Integer::zero();
        factor.set_div_exact(&common, left.element(row, row));
        if !factor.is_one() {
            for value in right.row_mut(row) {
                value.mul_assign(&factor);
            }
        }
    }
    Ok(right)
}

fn right_inverse(mut matrix: DenseMatrix, context: &Context) -> Result<DenseMatrix, MatrixError> {
    let required = matrix.rows();
    let mut inverse = identity_matrix(matrix.cols());
    let operation = context.operation();
    for row in 0..required {
        let Some(pivot) = abs_min_nonzero_in_row(&matrix, row, row..matrix.cols()) else {
            return Err(MatrixError::RankDeficient {
                rank: row,
                required,
            });
        };
        if pivot != row {
            swap_column_suffix(&mut matrix, row, pivot, row);
            inverse.swap_cols(pivot, row);
        }
        if matrix.element(row, row).sign() == Ordering::Less {
            for current in row..matrix.rows() {
                matrix.element_mut(current, row).neg_assign();
            }
            for current in 0..inverse.rows() {
                inverse.element_mut(current, row).neg_assign();
            }
        }
        let mut first = row + 1;
        loop {
            let Some(next) =
                (first..matrix.cols()).find(|&col| !matrix.element(row, col).is_zero())
            else {
                break;
            };
            first = next;
            operation.checkpoint();
            let (quotient, _) =
                Integer::div_rem_floor(matrix.element(row, first), matrix.element(row, row));
            subtract_column_without_q(&mut matrix, &mut inverse, row, row, first, &quotient);
            if !matrix.element(row, first).is_zero() {
                swap_column_suffix(&mut matrix, row, first, row);
                inverse.swap_cols(first, row);
            } else {
                first += 1;
            }
        }
        for earlier in 0..row {
            if matrix.element(row, earlier).is_zero() {
                continue;
            }
            operation.checkpoint();
            let mut gcd = Integer::zero();
            gcd.set_gcd(matrix.element(row, row), matrix.element(row, earlier));
            let mut row_factor = Integer::zero();
            row_factor.set_div_exact(matrix.element(row, earlier), &gcd);
            let mut earlier_factor = Integer::zero();
            earlier_factor.set_div_exact(matrix.element(row, row), &gcd);
            earlier_factor.neg_assign();
            combine_columns(&mut matrix, earlier, row, &earlier_factor, &row_factor);
            combine_columns(&mut inverse, earlier, row, &earlier_factor, &row_factor);
        }
    }
    let mut common = if required == 0 {
        Integer::one()
    } else {
        matrix.element(0, 0).clone()
    };
    for row in 1..required {
        let mut next = Integer::zero();
        next.set_lcm(&common, matrix.element(row, row));
        common = next;
    }
    for row in 0..required {
        let mut factor = Integer::zero();
        factor.set_div_exact(&common, matrix.element(row, row));
        for current in 0..inverse.rows() {
            inverse.element_mut(current, row).mul_assign(&factor);
        }
    }
    Ok(inverse)
}

fn negate_row_suffix(matrix: &mut DenseMatrix, row: usize, first_col: usize) {
    for value in &mut matrix.row_mut(row)[first_col..] {
        value.neg_assign();
    }
}

fn subtract_row(
    matrix: &mut DenseMatrix,
    destination: usize,
    source: usize,
    first_col: usize,
    multiplier: &Integer,
) {
    let source = matrix.row(source).to_vec();
    for (value, source_value) in matrix.row_mut(destination)[first_col..]
        .iter_mut()
        .zip(&source[first_col..])
    {
        value.sub_mul(multiplier, source_value);
    }
}

fn combine_rows(
    matrix: &mut DenseMatrix,
    destination: usize,
    source: usize,
    first_col: usize,
    destination_factor: &Integer,
    source_factor: &Integer,
) {
    let old_destination = matrix.row(destination).to_vec();
    let old_source = matrix.row(source).to_vec();
    for col in first_col..matrix.cols() {
        let mut value = Integer::zero();
        value.set_mul(destination_factor, &old_destination[col]);
        value.add_mul(source_factor, &old_source[col]);
        matrix.set_element(destination, col, &value);
    }
}

fn subtract_column_without_q(
    matrix: &mut DenseMatrix,
    transform: &mut DenseMatrix,
    first_row: usize,
    source: usize,
    destination: usize,
    multiplier: &Integer,
) {
    let matrix_source = (first_row..matrix.rows())
        .map(|row| matrix.element(row, source).clone())
        .collect::<Vec<_>>();
    for (row, value) in (first_row..matrix.rows()).zip(matrix_source) {
        matrix
            .element_mut(row, destination)
            .sub_mul(multiplier, &value);
    }
    let transform_source = (0..transform.rows())
        .map(|row| transform.element(row, source).clone())
        .collect::<Vec<_>>();
    for (row, value) in (0..transform.rows()).zip(transform_source) {
        transform
            .element_mut(row, destination)
            .sub_mul(multiplier, &value);
    }
}

fn combine_columns(
    matrix: &mut DenseMatrix,
    destination: usize,
    source: usize,
    destination_factor: &Integer,
    source_factor: &Integer,
) {
    let old_destination = (0..matrix.rows())
        .map(|row| matrix.element(row, destination).clone())
        .collect::<Vec<_>>();
    let old_source = (0..matrix.rows())
        .map(|row| matrix.element(row, source).clone())
        .collect::<Vec<_>>();
    for row in 0..matrix.rows() {
        let mut value = Integer::zero();
        value.set_mul(destination_factor, &old_destination[row]);
        value.add_mul(source_factor, &old_source[row]);
        matrix.set_element(row, destination, &value);
    }
}

fn hermite_first_zero_col(matrix: &DenseMatrix, first_col: usize, considered_rows: usize) -> usize {
    let mut row = 0;
    for col in first_col..matrix.cols() {
        while row < considered_rows && matrix.element(row, col).is_zero() {
            row += 1;
        }
        if row == considered_rows {
            return col;
        }
    }
    matrix.cols()
}

fn reverse_gauss(mut matrix: DenseMatrix, context: &Context) -> DenseMatrix {
    let mut row = matrix.rows() as isize - 1;
    let mut last = matrix.cols() as isize - 1;
    while row >= 0 {
        let mut pivot = None;
        while last >= 0 {
            pivot = (0..=row as usize)
                .rev()
                .find(|&candidate| !matrix.element(candidate, last as usize).is_zero());
            if pivot.is_some() {
                break;
            }
            last -= 1;
        }
        let Some(pivot) = pivot else {
            break;
        };
        let row_index = row as usize;
        let col_index = last as usize;
        if pivot != row_index {
            matrix.swap_rows(pivot, row_index);
        }
        if matrix.element(row_index, col_index).sign() == Ordering::Less {
            negate_row_suffix(&mut matrix, row_index, 0);
        }
        for candidate in 0..matrix.rows() {
            if candidate == row_index || matrix.element(candidate, col_index).is_zero() {
                continue;
            }
            eliminate_row(&mut matrix, candidate, row_index, col_index, context);
            normalize_row(matrix.row_mut(candidate), context);
        }
        row -= 1;
    }
    matrix.drop_rows(0..(row + 1) as usize);
    matrix
}

fn eliminate_row(
    matrix: &mut DenseMatrix,
    destination: usize,
    source: usize,
    position: usize,
    context: &Context,
) {
    let old_destination = matrix.row(destination).to_vec();
    let old_source = matrix.row(source).to_vec();
    let mut gcd = Integer::zero();
    gcd.set_gcd(&old_source[position], &old_destination[position]);
    let mut destination_factor = Integer::zero();
    destination_factor.set_div_exact(&old_source[position], &gcd);
    if destination_factor.sign() == Ordering::Less {
        destination_factor.neg_assign();
    }
    let mut source_factor = Integer::zero();
    source_factor.set_div_exact(&old_destination[position], &gcd);
    if old_source[position].sign() == Ordering::Greater {
        source_factor.neg_assign();
    }
    for col in 0..matrix.cols() {
        context.operation().checkpoint();
        let mut value = Integer::zero();
        value.set_mul(&destination_factor, &old_destination[col]);
        value.add_mul(&source_factor, &old_source[col]);
        matrix.set_element(destination, col, &value);
    }
}

fn normalize_range(range: impl RangeBounds<usize>, len: usize, axis: &str) -> Range<usize> {
    let range = range_bounds(range, len, axis);
    assert!(range.end <= len, "matrix {axis} range is out of bounds");
    range
}

fn range_bounds(range: impl RangeBounds<usize>, len: usize, axis: &str) -> Range<usize> {
    let start = match range.start_bound() {
        Bound::Included(&start) => start,
        Bound::Excluded(&start) => start
            .checked_add(1)
            .expect("excluded range start overflows usize"),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(&end) => end
            .checked_add(1)
            .expect("included range end overflows usize"),
        Bound::Excluded(&end) => end,
        Bound::Unbounded => len,
    };
    assert!(start <= end, "matrix {axis} range is out of bounds");
    start..end
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use allocation_counter::measure;
    use static_assertions::{assert_impl_all, assert_not_impl_any};

    use super::*;

    assert_not_impl_any!(IntMat: Send, Sync);
    assert_impl_all!(MatrixError: Send, Sync);
    assert_impl_all!(SetMatrixOrder: Send, Sync);
    assert_impl_all!(MapMatrixOrder: Send, Sync);

    fn matrix(context: &Context, rows: &[&[i64]]) -> IntMat {
        let row_count = rows.len();
        let col_count = rows.first().map_or(0, |row| row.len());
        assert!(rows.iter().all(|row| row.len() == col_count));
        rows.iter()
            .enumerate()
            .flat_map(|(row, values)| {
                values
                    .iter()
                    .enumerate()
                    .map(move |(col, value)| (row, col, *value))
            })
            .fold(
                IntMat::zero(context, row_count, col_count),
                |matrix, (row, col, value)| matrix.set_element(row, col, value),
            )
    }

    #[test]
    fn validated_orders_reject_duplicate_or_missing_positions() {
        assert_eq!(
            SetMatrixOrder::new(2, 0, 3, 1).canonical_positions(),
            [2, 0, 3, 1]
        );
        assert_eq!(
            MapMatrixOrder::new(4, 2, 0, 3, 1).canonical_positions(),
            [4, 2, 0, 3, 1]
        );
        assert!(std::panic::catch_unwind(|| SetMatrixOrder::new(0, 0, 2, 3)).is_err());
        assert!(std::panic::catch_unwind(|| MapMatrixOrder::new(0, 1, 2, 3, 5)).is_err());
    }

    #[test]
    fn initialized_shape_edits_products_and_affine_forms_are_exact() {
        let context = Context::new();
        let left = matrix(&context, &[&[1, 2], &[3, 4]]);
        let right = matrix(&context, &[&[5, 6], &[7, 8]]);
        assert_eq!(
            format!("{:?}", left.clone().product(right.clone())),
            "IntMat([[19,22],[43,50]])"
        );
        assert_eq!(
            format!("{:?}", left.clone().block_diagonal(right.clone())),
            "IntMat([[1,2,0,0],[3,4,0,0],[0,0,5,6],[0,0,7,8]])"
        );
        assert_eq!(
            format!("{:?}", left.clone().linear_to_affine()),
            "IntMat([[1,0,0],[0,1,2],[0,3,4]])"
        );
        assert_eq!(
            format!(
                "{:?}",
                left.clone()
                    .insert_zero_rows(1, 1)
                    .insert_zero_cols(1, 1)
                    .drop_rows(1..2)
                    .move_cols(0, 1..2)
            ),
            "IntMat([[0,1,2],[0,3,4]])"
        );
        assert_eq!(
            format!("{:?}", left.clone().concat_rows(right.clone())),
            "IntMat([[1,2],[3,4],[5,6],[7,8]])"
        );
        assert_eq!(format!("{:?}", left.transpose()), "IntMat([[1,3],[2,4]])");
    }

    #[test]
    fn vector_products_and_row_normalization_hold() {
        let context = Context::new();
        let source = matrix(&context, &[&[1, 2], &[3, 4]]);
        let vector = IntVec::zero(&context, 2)
            .set_element(0, 5)
            .set_element(1, 6);
        assert_eq!(
            source.clone().mul_vector(vector.clone()).to_string(),
            "[17,39]"
        );
        assert_eq!(vector.mul_matrix(source.clone()).to_string(), "[23,34]");
        assert_eq!(
            format!("{:?}", source.normalize_row(1)),
            "IntMat([[1,2],[3,4]])"
        );
        assert_eq!(
            format!("{:?}", matrix(&context, &[&[-2, 4]]).normalize_row(0)),
            "IntMat([[-1,2]])"
        );
    }

    #[test]
    fn hermite_transforms_kernel_and_rank_satisfy_exact_equations() {
        let context = Context::new();
        let source = matrix(&context, &[&[2, 4, 4], &[6, 6, 12]]);
        let (h, u, q) = source.clone().left_hermite(false);
        assert!(source.clone().product(u).is_equal(&h));
        assert!(h.clone().product(q).is_equal(&source));
        assert_eq!(source.rank(), 2);
        let kernel = source.clone().right_kernel();
        assert_eq!(kernel.rows(), 3);
        assert_eq!(kernel.cols(), 1);
        assert!(
            source
                .product(kernel)
                .is_equal(&IntMat::zero(&context, 2, 1))
        );
    }

    #[test]
    fn square_solves_and_right_inverse_obey_common_denominator_equations() {
        let context = Context::new();
        let left = matrix(&context, &[&[2, 1], &[1, 2]]);
        let right = matrix(&context, &[&[1, 0], &[0, 1]]);
        let solved = left.clone().solve_matrix(right).unwrap();
        let product = left.clone().product(solved);
        assert_eq!(product.element(0, 1).num_i64(), Some(0));
        assert_eq!(product.element(1, 0).num_i64(), Some(0));
        assert_eq!(product.element(0, 0), product.element(1, 1));

        let wide = matrix(&context, &[&[1, 2, 0], &[0, 1, 1]]);
        let inverse = wide.clone().right_inverse().unwrap();
        assert_eq!((inverse.rows(), inverse.cols()), (3, 3));
        let product = wide.product(inverse);
        assert_eq!((product.rows(), product.cols()), (2, 3));
        assert_eq!(product.element(0, 1).num_i64(), Some(0));
        assert_eq!(product.element(1, 0).num_i64(), Some(0));
        assert_eq!(product.element(0, 0), product.element(1, 1));
        assert_eq!(product.element(0, 2).num_i64(), Some(0));
        assert_eq!(product.element(1, 2).num_i64(), Some(0));

        assert_eq!(
            matrix(&context, &[&[1, 2], &[2, 4]])
                .solve_matrix(IntMat::identity(&context, 2))
                .unwrap_err(),
            MatrixError::Singular
        );
    }

    #[test]
    fn row_basis_extension_and_unimodular_completion_are_exact() {
        let context = Context::new();
        let base = matrix(&context, &[&[1, 0, 0], &[2, 0, 0]]);
        let candidates = matrix(&context, &[&[0, 1, 0], &[1, 1, 0], &[0, 0, 1]]);
        assert_eq!(base.clone().row_basis().rows(), 1);
        assert_eq!(base.row_basis_extension(candidates).rows(), 2);
        assert_eq!(
            format!("{:?}", matrix(&context, &[&[2, 0], &[3, 0]]).row_basis()),
            "IntMat([[3,0]])"
        );

        let prefix = matrix(&context, &[&[1, 1, 0], &[0, 0, 0], &[0, 0, 0]]);
        let completed = prefix.unimodular_complete(1).unwrap();
        assert_eq!(completed.rank(), 3);
        assert_eq!(
            matrix(&context, &[&[2, 0], &[0, 0]])
                .unimodular_complete(1)
                .unwrap_err(),
            MatrixError::NonPrimitivePrefix { rows: 1 }
        );
    }

    #[test]
    fn clone_is_allocation_free_unique_write_reuses_and_cancellation_rolls_back() {
        let context = Context::new();
        let matrix = IntMat::zero(&context, 2, 2);
        let allocations = measure(|| {
            let clone = black_box(matrix.clone());
            let _ = black_box(clone);
        });
        assert_eq!(allocations.count_total, 0);

        let unique = IntMat::zero(&context, 2, 2);
        let identity = unique.handle.identity();
        let changed = unique.set_element(0, 0, 1);
        assert_eq!(identity, changed.handle.identity());

        let original = changed.clone();
        let branch = changed;
        let result =
            context.with_checkpoint_budget(1, |_| branch.product(IntMat::identity(&context, 2)));
        assert!(result.is_err());
        assert_eq!(original.element(0, 0).num_i64(), Some(1));
    }
}
