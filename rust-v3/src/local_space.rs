use crate::space::Reordering;
use crate::storage::{CoeffCategory, Int, IntVec, RowLayout};
use crate::{Context, Dyn, IntoVal, Space, SpaceDim, SpaceTuple, Val};
use core::fmt;
use core::marker::PhantomData;
use std::rc::Rc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LocalDiv {
    Unknown,
    Known {
        denominator: Int,
        coefficients: Vec<Int>,
    },
}

#[derive(Clone)]
struct LocalSpaceInner<'id> {
    space: Space<'id>,
    divisions: Vec<LocalDiv>,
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
        Self(
            crate::cow::new(LocalSpaceInner {
                space,
                divisions: Vec::new(),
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
        self.0.divisions.len()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the local-division list.
    pub fn div_is_known(&self, position: usize) -> bool {
        !matches!(
            self.0
                .divisions
                .get(position)
                .expect("local division position out of bounds"),
            LocalDiv::Unknown
        )
    }

    #[must_use]
    pub fn divs_known(&self) -> bool {
        self.0
            .divisions
            .iter()
            .all(|division| !matches!(division, LocalDiv::Unknown))
    }

    #[must_use]
    pub fn add_unknown(mut self) -> Self {
        self.ctx().checkpoint();
        let inner = crate::cow::make_mut(&mut self.0);
        for division in &mut inner.divisions {
            if let LocalDiv::Known { coefficients, .. } = division {
                coefficients.push(Int::zero());
            }
        }
        inner.divisions.push(LocalDiv::Unknown);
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
        for division in &mut inner.divisions {
            if let LocalDiv::Known { coefficients, .. } = division {
                coefficients.push(Int::zero());
            }
        }
        inner.divisions.push(LocalDiv::Known {
            denominator,
            coefficients: values,
        });
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the local-division list.
    pub fn division(&self, position: usize) -> Option<(Val<'id>, IntVec<'id>)> {
        match self
            .0
            .divisions
            .get(position)
            .expect("local division position out of bounds")
        {
            LocalDiv::Unknown => None,
            LocalDiv::Known {
                denominator,
                coefficients,
            } => Some((
                Val::from_integer(self.ctx(), denominator.0.clone()),
                IntVec::from_ints(self.ctx(), coefficients.clone()),
            )),
        }
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.space() == other.space() && self.0.divisions == other.0.divisions
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the dimension category or insertion range is invalid for this space, or the resulting layout overflows.
    pub fn insert_dims(mut self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        if count == 0 {
            let new_space = self.space().clone().insert_dims(dimension, position, count);
            crate::cow::make_mut(&mut self.0).space = new_space;
            return self;
        }
        let size = self
            .space()
            .dim(dimension)
            .expect("dimension category is invalid for this local space");
        assert!(position <= size, "dimension position out of bounds");
        let column = coefficient_column(self.space(), dimension, position, self.n_div());
        let new_space = self.space().clone().insert_dims(dimension, position, count);
        let inner = crate::cow::make_mut(&mut self.0);
        for division in &mut inner.divisions {
            if let LocalDiv::Known { coefficients, .. } = division {
                coefficients
                    .splice(column..column, std::iter::repeat_n(Int::zero(), count))
                    .for_each(drop);
            }
        }
        inner.space = new_space;
        self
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
                self.0.divisions.iter().all(|division| match division {
                    LocalDiv::Unknown => true,
                    LocalDiv::Known { coefficients, .. } =>
                        coefficients[column..end_column].iter().all(Int::is_zero),
                }),
                "cannot structurally drop a dimension used by a local division"
            );
        }
        self.drop_dims(dimension, position, count)
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn drop_dims(mut self, dimension: SpaceDim, position: usize, count: usize) -> Self {
        if count == 0 {
            let new_space = self.space().clone().drop_dims(dimension, position, count);
            crate::cow::make_mut(&mut self.0).space = new_space;
            return self;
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
        let end_column = column + count;
        let new_space = self.space().clone().drop_dims(dimension, position, count);
        let inner = crate::cow::make_mut(&mut self.0);
        for division in &mut inner.divisions {
            if let LocalDiv::Known { coefficients, .. } = division {
                coefficients.drain(column..end_column).for_each(drop);
            }
        }
        inner.space = new_space;
        self
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn insert_local_divs(mut self, position: usize, count: usize) -> Self {
        if count == 0 {
            return self;
        }
        assert!(
            position <= self.n_div(),
            "local division position out of bounds"
        );
        let column = self.layout().range(CoeffCategory::Local, 1).start + position;
        let inner = crate::cow::make_mut(&mut self.0);
        for division in &mut inner.divisions {
            if let LocalDiv::Known { coefficients, .. } = division {
                coefficients
                    .splice(column..column, std::iter::repeat_n(Int::zero(), count))
                    .for_each(drop);
            }
        }
        inner
            .divisions
            .splice(
                position..position,
                std::iter::repeat_n(LocalDiv::Unknown, count),
            )
            .for_each(drop);
        self
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn drop_local_divs(mut self, position: usize, count: usize) -> Self {
        if count == 0 {
            return self;
        }
        let end_position = position
            .checked_add(count)
            .expect("local division range overflow");
        assert!(
            end_position <= self.n_div(),
            "local division range out of bounds"
        );
        let column = self.layout().range(CoeffCategory::Local, 1).start + position;
        let end_column = column + count;
        let inner = crate::cow::make_mut(&mut self.0);
        for division in &mut inner.divisions {
            if let LocalDiv::Known { coefficients, .. } = division {
                coefficients.drain(column..end_column).for_each(drop);
            }
        }
        inner.divisions.drain(position..end_position).for_each(drop);
        self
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
        if count == 0 {
            let new_space = self.space().clone().move_dims(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
            crate::cow::make_mut(&mut self.0).space = new_space;
            return self;
        }
        let source_column = coefficient_column(self.space(), source, source_position, self.n_div());
        let destination_column = coefficient_column(
            self.space(),
            destination,
            destination_position,
            self.n_div(),
        );
        let new_space = self.space().clone().move_dims(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        let inner = crate::cow::make_mut(&mut self.0);
        for division in &mut inner.divisions {
            if let LocalDiv::Known { coefficients, .. } = division {
                move_coefficients(coefficients, destination_column, source_column, count);
            }
        }
        inner.space = new_space;
        self
    }

    #[must_use]
    pub(crate) fn layout(&self) -> RowLayout {
        layout_for_space(self.space(), self.n_div())
    }

    #[must_use]
    pub(crate) fn align_params_to(&self, model: &Space<'id>) -> (Self, Reordering<'id>) {
        let (space, reordering) = self.space().align_params_to(model);
        let source_params = reordering.source_len;
        let target_params = reordering.destination_len;
        let inner = &self.0;
        let mut divisions = inner.divisions.clone();
        for division in &mut divisions {
            let LocalDiv::Known { coefficients, .. } = division else {
                continue;
            };
            let constant = coefficients[0].clone();
            let params = reordering.apply(&coefficients[1..=source_params], Int::zero());
            let rest = coefficients[1 + source_params..].to_vec();
            coefficients.clear();
            coefficients.reserve(1 + target_params + rest.len());
            coefficients.push(constant);
            coefficients.extend(params);
            coefficients.extend(rest);
        }
        (
            Self(
                crate::cow::new(LocalSpaceInner { space, divisions }),
                PhantomData,
            ),
            reordering,
        )
    }
}

pub(crate) fn move_coefficients(
    coefficients: &mut Vec<Int>,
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
    if count == 0 {
        return;
    }
    if destination == source {
        return;
    }
    if destination == end {
        return;
    }
    let moved = coefficients.drain(source..end).collect::<Vec<_>>();
    let destination = if destination > end {
        destination - count
    } else {
        destination
    };
    coefficients
        .splice(destination..destination, moved)
        .for_each(drop);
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

            let local = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(1_i64, ctx.int_vec([0, 1]))
                .add_division(1_i64, ctx.int_vec([0, 0, 1]));
            let dropped = local.drop_local_divs(0, 1);
            assert_eq!(dropped.n_div(), 1);
            let coefficients = dropped.division(0).expect("remaining division").1;
            assert_eq!(vector_values(&coefficients), [Some(0), Some(0)]);

            let local = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(1_i64, ctx.int_vec([0, 1]))
                .add_division(1_i64, ctx.int_vec([0, 0, 1]))
                .add_division(1_i64, ctx.int_vec([0, 0, 0, 1]));
            let dropped = local.drop_local_divs(1, 1);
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
            let local =
                LocalSpace::from_space(source).add_division(1_i64, ctx.int_vec([0, 2, 3, 4]));
            let (aligned, _) = local.align_params_to(&model);
            let coefficients = aligned.division(0).expect("aligned division").1;
            assert_eq!(
                vector_values(&coefficients),
                [Some(0), Some(3), Some(2), Some(0), Some(4)]
            );
        });
    }
}
