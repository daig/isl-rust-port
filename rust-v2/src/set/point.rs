//! Exact typed rational points.

use std::cmp::Ordering;
use std::fmt;
use std::fmt::Write as _;

use crate::low_level::IntVec;
use crate::private::coeff::DenseMatrix;
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::int::Integer;
use crate::private::shared::CloneForWrite;
use crate::private::typed_handle::TypedSetHandle;
use crate::space::write_point_space;
use crate::{Context, IntoVal, MultiVal, SetDim, SetSpace, SpaceDim, TupleSpec, Val};

/// A typed exact rational point in set space `S`.
#[must_use]
pub struct Point<S: TupleSpec = crate::Dyn> {
    pub(crate) handle: TypedSetHandle<S, PointData>,
}

pub(crate) struct PointData {
    coordinates: IntVec,
}

impl CloneForWrite for PointData {
    fn clone_for_write(&self) -> Self {
        Self {
            coordinates: self.coordinates.clone(),
        }
    }
}

impl<S: TupleSpec> Point<S> {
    /// Constructs the all-zero point in `space`.
    pub fn zero(space: SetSpace<S>) -> Point<S> {
        let len = 1 + space.as_space().dim(SpaceDim::Param) + space.as_space().dim(SpaceDim::Set);
        let mut row = vec![Integer::zero(); len];
        row[0].assign_i64(1);
        let context = space.as_space().ctx().clone();
        let data = PointData {
            coordinates: IntVec::from_matrix(&context, DenseMatrix::from_data(1, len, row)),
        };
        Point {
            handle: TypedSetHandle::new_checked(space, data, validate),
        }
    }

    pub(crate) fn from_row(space: SetSpace<S>, mut row: Vec<Integer>) -> Point<S> {
        normalize_point(&mut row);
        let context = space.as_space().ctx().clone();
        Point {
            handle: TypedSetHandle::new_checked(
                space,
                PointData {
                    coordinates: IntVec::from_matrix(
                        &context,
                        DenseMatrix::from_data(1, row.len(), row),
                    ),
                },
                validate,
            ),
        }
    }

    pub(crate) fn row(&self) -> &[Integer] {
        self.handle.payload().coordinates.matrix().row(0)
    }

    /// Returns the retaining context.
    pub fn ctx(&self) -> &Context {
        self.space().as_space().ctx()
    }

    /// Writes the C `isl_point_dump` representation to standard error.
    pub fn dump(&self) {
        eprintln!("{self}");
    }

    /// Returns the stable checked set space.
    pub fn space(&self) -> &SetSpace<S> {
        self.handle.space()
    }

    /// Returns one exact parameter or set coordinate.
    pub fn coordinate(&self, dim: SetDim, pos: usize) -> Val {
        let column = self.column(dim, pos);
        crate::low_level::vec::integer_to_val(self.ctx(), &self.row()[column])
            / crate::low_level::vec::integer_to_val(self.ctx(), &self.row()[0])
    }

    /// Replaces one exact rational parameter or set coordinate.
    pub fn set_coordinate(self, dim: SetDim, pos: usize, value: impl IntoVal) -> Point<S> {
        let column = self.column(dim, pos);
        let value = value.into_val(self.ctx());
        assert!(value.is_rational(), "point coordinates must be rational");
        let denominator_value = value
            .denominator()
            .expect("rational point coordinate has a denominator");
        let numerator =
            crate::low_level::vec::integer_from_val(self.ctx(), value * denominator_value.clone());
        let denominator = crate::low_level::vec::integer_from_val(self.ctx(), denominator_value);
        self.handle
            .transaction(
                |space, data| {
                    let old_denominator = data.coordinates.matrix().element(0, 0).clone();
                    let mut common = Integer::zero();
                    common.set_lcm(&old_denominator, &denominator);
                    let mut old_scale = Integer::zero();
                    old_scale.set_div_exact(&common, &old_denominator);
                    let mut new_scale = Integer::zero();
                    new_scale.set_div_exact(&common, &denominator);
                    let row = data.coordinates.matrix_mut().row_mut(0);
                    for coordinate in &mut row[1..] {
                        coordinate.mul_assign(&old_scale);
                    }
                    row[0].assign(&common);
                    row[column].set_mul(&numerator, &new_scale);
                    normalize_point(row);
                    space.clone()
                },
                validate,
            )
            .into()
    }

    /// Returns the set-coordinate values as a typed tuple.
    pub fn coordinates(&self) -> MultiVal<S> {
        let values = (0..self.space().as_space().dim(SpaceDim::Set))
            .map(|position| self.coordinate(SetDim::Set, position));
        MultiVal::from_iter(self.space().clone(), values)
    }

    fn column(&self, dim: SetDim, pos: usize) -> usize {
        let count = self.space().as_space().dim(match dim {
            SetDim::Param => SpaceDim::Param,
            SetDim::Set => SpaceDim::Set,
        });
        assert!(pos < count, "point coordinate position is out of bounds");
        match dim {
            SetDim::Param => 1 + pos,
            SetDim::Set => 1 + self.space().as_space().dim(SpaceDim::Param) + pos,
        }
    }
}

impl<S: TupleSpec> From<TypedSetHandle<S, PointData>> for Point<S> {
    fn from(handle: TypedSetHandle<S, PointData>) -> Self {
        Self { handle }
    }
}

impl<S: TupleSpec> Clone for Point<S> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl<S: TupleSpec> DefaultFormat for Point<S> {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        let parameter_count = self.space().as_space().dim(SpaceDim::Param);
        let denominator = &self.row()[0];
        let write_coordinate = |sink: &mut FormatSink<'_, W>, column: usize| -> fmt::Result {
            sink.write_display(&self.row()[column])?;
            if !denominator.is_one() {
                sink.write_str("/")?;
                sink.write_display(denominator)?;
            }
            Ok(())
        };
        write_point_space(
            self.space().as_space(),
            sink,
            |sink, pos| write_coordinate(sink, 1 + pos),
            |sink, pos| write_coordinate(sink, 1 + parameter_count + pos),
        )
    }
}

impl<S: TupleSpec> fmt::Display for Point<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl<S: TupleSpec> fmt::Debug for Point<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Point(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

fn validate<S: TupleSpec>(space: &SetSpace<S>, data: &PointData) {
    assert_eq!(
        data.coordinates.len(),
        1 + space.as_space().dim(SpaceDim::Param) + space.as_space().dim(SpaceDim::Set),
        "point row width does not match its set space"
    );
    assert!(
        data.coordinates.matrix().element(0, 0).sign() == Ordering::Greater,
        "point denominator must be positive"
    );
}

fn normalize_point(row: &mut [Integer]) {
    assert!(!row.is_empty());
    assert!(!row[0].is_zero(), "point denominator must be nonzero");
    if row[0].sign() == Ordering::Less {
        for value in row.iter_mut() {
            value.neg_assign();
        }
    }
    let mut gcd = Integer::zero();
    for value in row.iter() {
        gcd.gcd_assign(value);
    }
    if !gcd.is_zero() && !gcd.is_one() {
        for value in row.iter_mut() {
            value.div_exact_assign(&gcd);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::hint::black_box;

    use allocation_counter::measure;
    use static_assertions::assert_not_impl_any;

    use super::*;
    use crate::{Dyn, Parse, Space};

    assert_not_impl_any!(Point<Dyn>: Send, Sync, PartialEq);

    #[test]
    fn homogeneous_coordinates_normalize_and_detach_on_shared_write() {
        let context = Context::new();
        let space = Space::parse(&context, "[n] -> { A[i, j] }")
            .unwrap()
            .try_into_set()
            .unwrap();
        let point = Point::zero(space)
            .set_coordinate(SetDim::Param, 0, Val::parse(&context, "1/2").unwrap())
            .set_coordinate(SetDim::Set, 0, Val::parse(&context, "2/3").unwrap())
            .set_coordinate(SetDim::Set, 1, -5);
        assert_eq!(point.row()[0], Integer::from(6));
        assert_eq!(
            point.coordinate(SetDim::Param, 0),
            Val::parse(&context, "1/2").unwrap()
        );
        assert_eq!(
            point.coordinate(SetDim::Set, 0),
            Val::parse(&context, "2/3").unwrap()
        );
        assert_eq!(point.coordinates().to_string(), "[n] -> { A[2/3, -5] }");

        let allocations = measure(|| {
            let _ = black_box(point.clone());
        });
        assert_eq!(allocations.count_total, 0);
        let branch = point.clone().set_coordinate(SetDim::Set, 1, 7);
        assert!(!point.handle.same_payload_allocation(&branch.handle));
        assert_eq!(
            point.coordinate(SetDim::Set, 1),
            Val::from_i64(&context, -5)
        );
        assert_eq!(
            branch.coordinate(SetDim::Set, 1),
            Val::from_i64(&context, 7)
        );
        assert_eq!(point.to_string(), "[n = 3/6] -> { A[4/6, -30/6] }");
    }
}
