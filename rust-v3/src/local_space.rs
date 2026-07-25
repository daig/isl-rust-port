use crate::space::Reordering;
use crate::storage::{CoeffCategory, DenseRows, Int, IntVec, RowLayout};
use crate::{Context, Dyn, IntoVal, Space, SpaceDim, SpaceTuple, Val};
use core::fmt;
use core::marker::PhantomData;
use std::rc::Rc;

#[derive(Clone)]
struct LocalSpaceInner<'id> {
    space: Space<'id>,
    divisions: DenseRows,
}

/// A runtime space together with ordered local integer-division definitions.
pub struct LocalSpace<'id, S = Dyn>(Rc<LocalSpaceInner<'id>>, PhantomData<fn() -> S>);

impl<'id, S> Clone for LocalSpace<'id, S> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0), PhantomData)
    }
}

impl<'id> LocalSpace<'id, Dyn> {
    #[must_use]
    pub fn from_space(space: Space<'id>) -> Self {
        let columns = 2 + space.total_dim();
        Self(
            crate::cow::new(LocalSpaceInner {
                space,
                divisions: DenseRows::empty(columns),
            }),
            PhantomData,
        )
    }
}

impl<'id, S> LocalSpace<'id, S> {
    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.0.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        &self.0.space
    }

    #[must_use]
    pub fn is_set(&self) -> bool {
        self.0.space.is_set()
    }

    #[must_use]
    pub fn n_div(&self) -> usize {
        self.0.divisions.rows()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the local-division list.
    pub fn div_is_known(&self, position: usize) -> bool {
        !self.0.divisions.row(position)[0].is_zero()
    }

    #[must_use]
    pub fn divs_known(&self) -> bool {
        (0..self.n_div()).all(|position| self.div_is_known(position))
    }

    #[must_use]
    pub fn add_unknown(mut self) -> Self {
        self.ctx().checkpoint();
        let inner = crate::cow::make_mut(&mut self.0);
        let old_columns = inner.divisions.columns();
        inner.divisions.insert_columns(old_columns, 1);
        inner.divisions.push(
            std::iter::repeat_with(Int::zero)
                .take(old_columns + 1)
                .collect(),
        );
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if coefficient widths differ, or the denominator is not a finite nonzero integer.
    pub fn add_division(
        mut self,
        denominator: impl IntoVal<'id>,
        coefficients: IntVec<'id>,
    ) -> Self {
        let denominator = denominator.into_val(self.ctx());
        let Some((numerator, unit)) = denominator.finite_parts() else {
            panic!("known division denominator must be finite");
        };
        assert_eq!(unit, &1, "known division denominator must be an integer");
        assert_ne!(numerator, &0, "known division denominator must be nonzero");
        let expected = 1 + self.space().total_dim() + self.n_div();
        assert_eq!(
            coefficients.len(),
            expected,
            "local division coefficient width mismatch"
        );
        self.ctx().checkpoint();

        let mut values = coefficients.into_values();
        let mut denominator = Int(numerator.clone());
        if denominator.0 < 0 {
            for value in &mut values {
                value.0 = -value.0.clone();
            }
            denominator.0 = -denominator.0;
        }
        let mut divisor = denominator.0.clone();
        divisor.abs_mut();
        for coefficient in values.iter().skip(1) {
            divisor = integer_gcd(divisor, coefficient.0.clone());
        }
        if divisor != 1 {
            denominator.0 /= &divisor;
            values[0].0 = floor_div(&values[0].0, &divisor);
            for coefficient in values.iter_mut().skip(1) {
                coefficient.0 /= &divisor;
            }
        }

        let inner = crate::cow::make_mut(&mut self.0);
        let old_columns = inner.divisions.columns();
        inner.divisions.insert_columns(old_columns, 1);
        let mut row = Vec::with_capacity(old_columns + 1);
        row.push(denominator);
        row.extend(values);
        row.push(Int::zero());
        inner.divisions.push(row);
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the local-division list.
    pub fn division(&self, position: usize) -> Option<(Val<'id>, IntVec<'id>)> {
        let row = self.0.divisions.row(position);
        if row[0].is_zero() {
            return None;
        }
        let own_coefficient = self.layout().range(CoeffCategory::Local, 1).start + position;
        let mut coefficients = row[1..].to_vec();
        coefficients.remove(own_coefficient);
        Some((
            Val::from_integer(self.ctx(), row[0].0.clone()),
            IntVec::from_ints(self.ctx(), coefficients),
        ))
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.space() == other.space() && self.0.divisions == other.0.divisions)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the dimension category or insertion range is invalid for this space, or the resulting layout overflows.
    pub fn insert_dims(mut self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        self.insert_dims_mut(dimension, position, count);
        self
    }

    pub(crate) fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        if count == 0 {
            crate::cow::make_mut(&mut self.0)
                .space
                .insert_dims_mut(dimension, position, count);
            return;
        }
        let size = self
            .space()
            .dim(dimension)
            .expect("dimension category is invalid for this local space");
        assert!(position <= size, "dimension position out of bounds");
        let column = coefficient_column(self.space(), dimension, position, self.n_div());
        let inner = crate::cow::make_mut(&mut self.0);
        inner.space.insert_dims_mut(dimension, position, count);
        inner.divisions.insert_columns(column + 1, count);
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the dimension category or range is invalid, or a removed dimension is used by a local division.
    pub fn drop_unused_dims(self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        if count != 0 {
            let column = coefficient_column(self.space(), dimension, position, self.n_div());
            let end_column = column.checked_add(count).expect("dimension range overflow");
            assert!(
                (0..self.n_div()).all(|position| {
                    self.0.divisions.row(position)[(1 + column)..=end_column]
                        .iter()
                        .all(Int::is_zero)
                }),
                "cannot structurally drop a dimension used by a local division"
            );
        }
        self.drop_dims(dimension, position, count)
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn drop_dims(mut self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        self.drop_dims_mut(dimension, position, count);
        self
    }

    pub(crate) fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        if count == 0 {
            crate::cow::make_mut(&mut self.0)
                .space
                .drop_dims_mut(dimension, position, count);
            return;
        }
        let size = self
            .space()
            .dim(dimension)
            .expect("dimension category is invalid for this local space");
        let end_position = position
            .checked_add(count)
            .expect("dimension range overflow");
        assert!(end_position <= size, "dimension range out of bounds");
        let column = coefficient_column(self.space(), dimension, position, self.n_div());
        let inner = crate::cow::make_mut(&mut self.0);
        inner.space.drop_dims_mut(dimension, position, count);
        inner.divisions.drop_columns(column + 1, count);
    }

    pub(crate) fn insert_local_divs_mut(&mut self, position: usize, count: usize) {
        if count == 0 {
            return;
        }
        assert!(
            position <= self.n_div(),
            "local division position out of bounds"
        );
        let column = self.layout().range(CoeffCategory::Local, 1).start + position;
        let inner = crate::cow::make_mut(&mut self.0);
        inner.divisions.insert_columns(column + 1, count);
        inner.divisions.insert_rows(position, count);
    }

    pub(crate) fn drop_local_divs_mut(&mut self, position: usize, count: usize) {
        if count == 0 {
            return;
        }
        let end_position = position
            .checked_add(count)
            .expect("local division range overflow");
        assert!(
            end_position <= self.n_div(),
            "local division range out of bounds"
        );
        let column = self.layout().range(CoeffCategory::Local, 1).start + position;
        let inner = crate::cow::make_mut(&mut self.0);
        inner.divisions.drop_columns(column + 1, count);
        inner.divisions.drop_rows(position, count);
    }
    #[must_use]
    #[track_caller]
    pub fn move_dims(
        mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) -> Self {
        self.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        self
    }

    pub(crate) fn move_dims_mut(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        if count == 0 {
            crate::cow::make_mut(&mut self.0).space.move_dims_mut(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
            return;
        }
        let source_column = coefficient_column(self.space(), source, source_position, self.n_div());
        let destination_column = coefficient_column(
            self.space(),
            destination,
            destination_position,
            self.n_div(),
        );
        let inner = crate::cow::make_mut(&mut self.0);
        inner.space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        inner
            .divisions
            .move_columns(destination_column + 1, source_column + 1, count);
    }

    #[must_use]
    pub(crate) fn layout(&self) -> RowLayout {
        layout_for_space(self.space(), self.n_div())
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &Space<'id>) -> Reordering {
        let inner = crate::cow::make_mut(&mut self.0);
        let reordering = inner.space.align_params_to_mut(model);
        inner.divisions.realign_columns(
            2,
            reordering.source_len,
            reordering.destination_len,
            &reordering.positions,
        );
        reordering
    }
}

pub(crate) fn move_coefficients(
    coefficients: &mut [Int],
    destination: usize,
    source: usize,
    count: usize,
) {
    let end = source
        .checked_add(count)
        .expect("coefficient range overflow");
    assert!(end <= coefficients.len(), "coefficient range out of bounds");
    assert!(
        destination <= source || destination >= end,
        "destination cannot lie inside moved coefficients"
    );
    if count == 0 || destination == source || destination == end {
        return;
    }
    if destination < source {
        coefficients[destination..end].rotate_right(count);
    } else {
        coefficients[source..destination].rotate_left(count);
    }
}

fn integer_gcd(mut left: rug::Integer, mut right: rug::Integer) -> rug::Integer {
    left.abs_mut();
    right.abs_mut();
    while right != 0 {
        let remainder = rug::Integer::from(&left % &right);
        left = right;
        right = remainder;
    }
    left
}

fn floor_div(value: &rug::Integer, positive_divisor: &rug::Integer) -> rug::Integer {
    let mut quotient = rug::Integer::from(value / positive_divisor);
    let remainder = rug::Integer::from(value % positive_divisor);
    if value < &0 && remainder != 0 {
        quotient -= 1;
    }
    quotient
}

fn layout_for_space(space: &Space<'_>, n_local: usize) -> RowLayout {
    if space.is_set() {
        RowLayout::for_set(
            space.n_param(),
            space.tuple_dim(SpaceTuple::Set).expect("set tuple"),
            n_local,
        )
    } else if space.is_map() {
        RowLayout::for_map(
            space.n_param(),
            space.tuple_dim(SpaceTuple::In).expect("map input"),
            space.tuple_dim(SpaceTuple::Out).expect("map output"),
            n_local,
        )
    } else {
        RowLayout::for_set(space.n_param(), 0, n_local)
    }
}

fn coefficient_column(
    space: &Space<'_>,
    dimension: SpaceDim,
    position: usize,
    n_local: usize,
) -> usize {
    let layout = layout_for_space(space, n_local);
    let category = match dimension {
        SpaceDim::Param => CoeffCategory::Param,
        SpaceDim::Set | SpaceDim::Out => CoeffCategory::Out,
        SpaceDim::In => CoeffCategory::In,
    };
    let range = layout.range(category, 1);
    assert!(position <= range.len(), "dimension position out of bounds");
    range.start + position
}

impl<S> fmt::Debug for LocalSpace<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LocalSpace")
            .field("space", self.space())
            .field("divisions", &self.0.divisions)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn values(items: &[Int]) -> Vec<i64> {
        items
            .iter()
            .map(|value| value.0.to_i64().expect("small test integer"))
            .collect()
    }

    fn vector_values(items: &IntVec) -> Vec<Option<i64>> {
        (0..items.len())
            .map(|position| items.get(position).to_i64())
            .collect()
    }

    #[test]
    fn coefficient_surgery_normalization_and_alignment_are_exact() {
        let mut coefficients = (0..6).map(Int::from_i64).collect::<Vec<_>>();
        move_coefficients(&mut coefficients, 6, 1, 2);
        assert_eq!(values(&coefficients), [0, 3, 4, 5, 1, 2]);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                move_coefficients(&mut coefficients.clone(), 2, 1, 2);
            }))
            .is_err()
        );

        assert_eq!(integer_gcd(6.into(), 4.into()), 2);
        assert_eq!(floor_div(&5.into(), &2.into()), 2);
        assert_eq!(floor_div(&(-5).into(), &2.into()), -3);
        assert_eq!(floor_div(&(-6).into(), &2.into()), -3);

        Context::with(|ctx| {
            let map = ctx.map_space(1, 2, 3);
            assert_eq!(coefficient_column(&map, SpaceDim::Param, 0, 2), 1);
            assert_eq!(coefficient_column(&map, SpaceDim::In, 1, 2), 3);
            assert_eq!(coefficient_column(&map, SpaceDim::Out, 2, 2), 6);

            let moved = LocalSpace::from_space(ctx.map_space(1, 2, 2))
                .add_division(1_i64, ctx.int_vec([0, 10, 20, 21, 30, 31]))
                .move_dims(SpaceDim::Out, 1, SpaceDim::In, 1, 1);
            assert_eq!(moved.space().dim(SpaceDim::In), Some(1));
            assert_eq!(moved.space().dim(SpaceDim::Out), Some(3));
            let coefficients = moved.division(0).expect("moved division").1;
            assert_eq!(
                vector_values(&coefficients),
                [Some(0), Some(10), Some(20), Some(30), Some(21), Some(31)]
            );

            let mut dropped = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(1_i64, ctx.int_vec([0, 1]))
                .add_division(1_i64, ctx.int_vec([0, 0, 1]));
            dropped.drop_local_divs_mut(0, 1);
            assert_eq!(dropped.n_div(), 1);
            let coefficients = dropped.division(0).expect("remaining division").1;
            assert_eq!(vector_values(&coefficients), [Some(0), Some(0)]);

            let mut dropped = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(1_i64, ctx.int_vec([0, 1]))
                .add_division(1_i64, ctx.int_vec([0, 0, 1]))
                .add_division(1_i64, ctx.int_vec([0, 0, 0, 1]));
            dropped.drop_local_divs_mut(1, 1);
            assert_eq!(dropped.n_div(), 2);
            let coefficients = dropped.division(0).expect("first remaining division").1;
            assert_eq!(vector_values(&coefficients), [Some(0), Some(1), Some(0)]);

            let source = ctx
                .set_space(2, 1)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            let model = ctx
                .params_space(3)
                .set_dim_name(SpaceDim::Param, 0, "b")
                .set_dim_name(SpaceDim::Param, 1, "a")
                .set_dim_name(SpaceDim::Param, 2, "c");
            let mut aligned =
                LocalSpace::from_space(source).add_division(1_i64, ctx.int_vec([0, 2, 3, 4]));
            aligned.align_params_to_mut(&model);
            let coefficients = aligned.division(0).expect("aligned division").1;
            assert_eq!(
                vector_values(&coefficients),
                [Some(0), Some(3), Some(2), Some(0), Some(4)]
            );
        });
    }

    #[test]
    fn unique_local_division_surgery_moves_contiguous_rows_without_integer_clones() {
        use crate::storage::{int_clones, reset_int_clones};

        Context::with(|ctx| {
            let source = ctx
                .set_space(2, 2)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            let model = ctx
                .params_space(2)
                .set_dim_name(SpaceDim::Param, 0, "b")
                .set_dim_name(SpaceDim::Param, 1, "a");
            let mut local = LocalSpace::from_space(source)
                .add_division(1_i64, ctx.int_vec([0, 10, 20, 30, 40]))
                .add_unknown();

            reset_int_clones();
            local.insert_dims_mut(SpaceDim::Param, 2, 1);
            local.drop_dims_mut(SpaceDim::Param, 2, 1);
            local.move_dims_mut(SpaceDim::Set, 2, SpaceDim::Set, 0, 1);
            local.align_params_to_mut(&model);
            assert_eq!(int_clones(), 0);
            assert!(local.div_is_known(0));
            assert!(!local.div_is_known(1));

            let coefficients = local.division(0).expect("known division").1;
            assert_eq!(
                vector_values(&coefficients),
                [Some(0), Some(20), Some(10), Some(40), Some(30), Some(0)]
            );
        });
    }
}
