use crate::{AffCoeffDim, Context, IntoVal, LocalSpace, Val};
use std::fmt;
use std::ops::{Index, IndexMut};

#[derive(Clone)]
#[must_use]
pub struct IntVec {
    ctx: Context,
    values: Vec<Val>,
}

impl IntVec {
    pub fn zero(ctx: &Context, length: usize) -> Self {
        Self {
            ctx: ctx.clone(),
            values: vec![Val::zero(ctx); length],
        }
    }

    pub fn from_values(ctx: &Context, values: impl IntoIterator<Item = impl IntoVal>) -> Self {
        Self {
            ctx: ctx.clone(),
            values: values
                .into_iter()
                .map(|value| value.into_val(ctx))
                .collect(),
        }
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn get(&self, position: usize) -> &Val {
        &self.values[position]
    }

    pub fn set(mut self, position: usize, value: impl IntoVal) -> Self {
        self.values[position] = value.into_val(&self.ctx);
        self
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Val> {
        self.values.iter()
    }

    pub fn scale(mut self, factor: impl IntoVal) -> Self {
        let factor = factor.into_val(&self.ctx);
        for value in &mut self.values {
            *value = value.clone().mul(factor.clone());
        }
        self
    }
    pub fn concat(mut self, other: Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        self.values.extend(other.values);
        self
    }

    pub fn dot(&self, other: &Self) -> Val {
        self.ctx.assert_same(&other.ctx);
        assert_eq!(self.len(), other.len(), "vector lengths do not match");
        self.values
            .iter()
            .zip(&other.values)
            .fold(Val::zero(&self.ctx), |sum, (left, right)| {
                sum.add(left.clone().mul(right.clone()))
            })
    }

    pub fn drop_range(mut self, range: impl std::ops::RangeBounds<usize>) -> Self {
        let range = crate::relation::normalize_range(range, self.len());
        self.values.drain(range);
        self
    }
}

impl Index<usize> for IntVec {
    type Output = Val;

    fn index(&self, index: usize) -> &Self::Output {
        &self.values[index]
    }
}

impl IndexMut<usize> for IntVec {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        &mut self.values[index]
    }
}

impl fmt::Debug for IntVec {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries(&self.values).finish()
    }
}

#[derive(Clone)]
#[must_use]
pub struct IntMat {
    ctx: Context,
    rows: usize,
    columns: usize,
    values: Vec<Val>,
}

impl IntMat {
    pub fn zero(ctx: &Context, rows: usize, columns: usize) -> Self {
        Self {
            ctx: ctx.clone(),
            rows,
            columns,
            values: vec![Val::zero(ctx); rows.checked_mul(columns).expect("matrix size overflow")],
        }
    }

    pub fn identity(ctx: &Context, size: usize) -> Self {
        let mut matrix = Self::zero(ctx, size, size);
        for index in 0..size {
            matrix.values[index * size + index] = Val::one(ctx);
        }
        matrix
    }

    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    pub fn columns(&self) -> usize {
        self.columns
    }

    pub fn get(&self, row: usize, column: usize) -> &Val {
        &self.values[self.offset(row, column)]
    }

    pub fn set(mut self, row: usize, column: usize, value: impl IntoVal) -> Self {
        let offset = self.offset(row, column);
        self.values[offset] = value.into_val(&self.ctx);
        self
    }

    pub fn row(&self, row: usize) -> IntVec {
        assert!(row < self.rows, "matrix row out of bounds");
        let start = row * self.columns;
        IntVec {
            ctx: self.ctx.clone(),
            values: self.values[start..start + self.columns].to_vec(),
        }
    }

    pub fn transpose(self) -> Self {
        let mut output = Self::zero(&self.ctx, self.columns, self.rows);
        for row in 0..self.rows {
            for column in 0..self.columns {
                output.values[column * self.rows + row] = self.get(row, column).clone();
            }
        }
        output
    }

    pub fn multiply(&self, other: &Self) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert_eq!(self.columns, other.rows, "matrix dimensions do not compose");
        let mut output = Self::zero(&self.ctx, self.rows, other.columns);
        for row in 0..self.rows {
            for column in 0..other.columns {
                let mut value = Val::zero(&self.ctx);
                for inner in 0..self.columns {
                    value = value.add(
                        self.get(row, inner)
                            .clone()
                            .mul(other.get(inner, column).clone()),
                    );
                }
                output.values[row * other.columns + column] = value;
            }
        }
        output
    }

    pub fn scale_row(mut self, row: usize, factor: impl IntoVal) -> Self {
        assert!(row < self.rows, "matrix row out of bounds");
        let factor = factor.into_val(&self.ctx);
        for column in 0..self.columns {
            let offset = row * self.columns + column;
            self.values[offset] = self.values[offset].clone().mul(factor.clone());
        }
        self
    }

    fn offset(&self, row: usize, column: usize) -> usize {
        assert!(row < self.rows, "matrix row out of bounds");
        assert!(column < self.columns, "matrix column out of bounds");
        row * self.columns + column
    }
}

impl fmt::Debug for IntMat {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_list()
            .entries((0..self.rows).map(|row| self.row(row)))
            .finish()
    }
}

#[derive(Clone)]
#[must_use]
pub struct Constraint {
    local_space: LocalSpace,
    equality: bool,
    constant: Val,
    params: Vec<Val>,
    inputs: Vec<Val>,
    divs: Vec<Val>,
}

impl Constraint {
    pub fn equality(local_space: LocalSpace) -> Self {
        Self::new(local_space, true)
    }

    pub fn inequality(local_space: LocalSpace) -> Self {
        Self::new(local_space, false)
    }

    fn new(local_space: LocalSpace, equality: bool) -> Self {
        let ctx = local_space.space().ctx().clone();
        let params = vec![Val::zero(&ctx); local_space.dim(AffCoeffDim::Param)];
        let inputs = vec![Val::zero(&ctx); local_space.dim(AffCoeffDim::In)];
        let divs = vec![Val::zero(&ctx); local_space.dim(AffCoeffDim::Div)];
        Self {
            local_space,
            equality,
            constant: Val::zero(&ctx),
            params,
            inputs,
            divs,
        }
    }

    pub fn local_space(&self) -> &LocalSpace {
        &self.local_space
    }

    pub fn is_equality(&self) -> bool {
        self.equality
    }

    pub fn is_inequality(&self) -> bool {
        !self.equality
    }

    pub fn constant(&self) -> &Val {
        &self.constant
    }

    pub fn set_constant(mut self, value: impl IntoVal) -> Self {
        self.constant = value.into_val(self.local_space.space().ctx());
        self
    }

    pub fn coefficient(&self, dim: AffCoeffDim, position: usize) -> &Val {
        &self.coefficients(dim)[position]
    }

    pub fn set_coefficient(
        mut self,
        dim: AffCoeffDim,
        position: usize,
        value: impl IntoVal,
    ) -> Self {
        let value = value.into_val(self.local_space.space().ctx());
        self.coefficients_mut(dim)[position] = value;
        self
    }

    fn coefficients(&self, dim: AffCoeffDim) -> &[Val] {
        match dim {
            AffCoeffDim::Param => &self.params,
            AffCoeffDim::In => &self.inputs,
            AffCoeffDim::Div => &self.divs,
        }
    }

    fn coefficients_mut(&mut self, dim: AffCoeffDim) -> &mut [Val] {
        match dim {
            AffCoeffDim::Param => &mut self.params,
            AffCoeffDim::In => &mut self.inputs,
            AffCoeffDim::Div => &mut self.divs,
        }
    }
    pub fn ctx(&self) -> &Context {
        self.local_space.space().ctx()
    }

    pub(crate) fn into_native_row(self) -> (bool, Vec<rug::Integer>, Vec<rug::Integer>) {
        let mut row = Vec::with_capacity(1 + self.params.len() + self.inputs.len());
        row.push(
            self.constant
                .as_integer()
                .expect("constraint constants must be finite integers"),
        );
        row.extend(self.params.into_iter().map(|coefficient| {
            coefficient
                .as_integer()
                .expect("constraint coefficients must be finite integers")
        }));
        row.extend(self.inputs.into_iter().map(|coefficient| {
            coefficient
                .as_integer()
                .expect("constraint coefficients must be finite integers")
        }));
        let divs = self
            .divs
            .into_iter()
            .map(|coefficient| {
                coefficient
                    .as_integer()
                    .expect("constraint coefficients must be finite integers")
            })
            .collect();
        (self.equality, row, divs)
    }
}

impl fmt::Debug for Constraint {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Constraint")
            .field("equality", &self.equality)
            .field("constant", &self.constant)
            .field("params", &self.params)
            .field("inputs", &self.inputs)
            .field("divs", &self.divs)
            .finish()
    }
}
