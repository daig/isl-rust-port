use crate::aff::{Aff, Constraint};
use crate::relation::BasicMap;
use crate::space::{MapSpace, Reordering, SetSpace};
use crate::storage::{CoeffCategory, DenseRows, Int, IntVec, RowLayout};
use crate::{Context, Id, IntoIdArg, IntoName, IntoVal, Space, SpaceDim, SpaceTuple, Val};
use core::cmp::Ordering;
use core::fmt;
use rug::Integer;
use std::ops::{Bound, RangeBounds};
use std::rc::Rc;

/// Object-specific dimension selector for [`LocalSpace`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum LocalSpaceDim {
    Param,
    Set,
    In,
    Out,
    Div,
}

impl LocalSpaceDim {
    fn to_space_dim(self) -> Option<SpaceDim> {
        match self {
            Self::Param => Some(SpaceDim::Param),
            Self::Set => Some(SpaceDim::Set),
            Self::In => Some(SpaceDim::In),
            Self::Out => Some(SpaceDim::Out),
            Self::Div => None,
        }
    }
}

#[derive(Clone)]
struct LocalSpaceInner<'id> {
    space: Space<'id>,
    divisions: DenseRows,
}

/// A runtime space together with ordered local integer-division definitions.
#[derive(Clone)]
pub struct LocalSpace<'id>(Rc<LocalSpaceInner<'id>>);

impl<'id> LocalSpace<'id> {
    #[must_use]
    pub fn from(space: Space<'id>) -> Self {
        let columns = 2 + space.total_dim();
        Self(crate::cow::new(LocalSpaceInner {
            space,
            divisions: DenseRows::empty(columns),
        }))
    }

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
        assert!(position < self.n_div(), "div position out of bounds");
        let mut state = vec![0_u8; self.n_div()];
        self.div_is_known_recursive(position, &mut state)
    }

    fn div_is_known_recursive(&self, position: usize, state: &mut [u8]) -> bool {
        match state[position] {
            1 => return false,
            2 => return true,
            3 => return false,
            _ => {}
        }
        if self.div_is_marked_unknown(position) {
            state[position] = 3;
            return false;
        }
        state[position] = 1;
        let local_start = self.layout().range(CoeffCategory::Local, 1).start;
        for dependency in 0..self.n_div() {
            if !self.0.divisions.row(position)[1 + local_start + dependency].is_zero()
                && !self.div_is_known_recursive(dependency, state)
            {
                state[position] = 3;
                return false;
            }
        }
        state[position] = 2;
        true
    }

    fn div_is_marked_unknown(&self, position: usize) -> bool {
        self.0.divisions.row(position)[0].is_zero()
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

    /// Returns the stored division row, including an unknown zero denominator.
    #[doc(hidden)]
    #[must_use]
    #[track_caller]
    pub fn raw_division(&self, position: usize) -> (Val<'id>, IntVec<'id>) {
        let row = self.0.divisions.row(position);
        let own_coefficient = self.layout().range(CoeffCategory::Local, 1).start + position;
        let mut coefficients = row[1..].to_vec();
        coefficients.remove(own_coefficient);
        (
            Val::from_integer(self.ctx(), row[0].0.clone()),
            IntVec::from_ints(self.ctx(), coefficients),
        )
    }

    pub(crate) fn raw_division_row(&self, position: usize) -> Option<(Int, Vec<Int>)> {
        let row = self.0.divisions.row(position);
        (!row[0].is_zero()).then(|| (row[0].clone(), row[1..].to_vec()))
    }

    pub(crate) fn known_division_uses_column(&self, position: usize, column: usize) -> bool {
        assert!(position < self.n_div(), "div position out of bounds");
        assert!(
            column < self.layout().constraint_width(),
            "division coefficient column out of bounds"
        );
        let row = self.0.divisions.row(position);
        !row[0].is_zero() && !row[1 + column].is_zero()
    }
    pub(crate) fn compare_division_row(
        &self,
        position: usize,
        other: &Self,
        other_position: usize,
    ) -> core::cmp::Ordering {
        let left = self.0.divisions.row(position);
        let right = other.0.divisions.row(other_position);
        match (left[0].is_zero(), right[0].is_zero()) {
            (true, false) => return core::cmp::Ordering::Greater,
            (false, true) => return core::cmp::Ordering::Less,
            _ => {}
        }
        left.iter()
            .zip(right)
            .map(|(left, right)| left.0.cmp(&right.0))
            .find(|ordering| !ordering.is_eq())
            .unwrap_or_else(|| left.len().cmp(&right.len()))
    }

    pub(crate) fn known_division_constraints(&self) -> Vec<Vec<Int>> {
        let mut constraints = Vec::with_capacity(self.n_div().saturating_mul(2));
        for div in 0..self.n_div() {
            if let Some([lower, upper]) = self.known_division_constraints_at(div) {
                constraints.push(lower);
                constraints.push(upper);
            }
        }
        constraints
    }

    pub(crate) fn known_division_constraints_at(&self, div: usize) -> Option<[Vec<Int>; 2]> {
        assert!(div < self.n_div(), "local division position out of bounds");
        if self.div_is_marked_unknown(div) {
            return None;
        }
        let local_start = self.layout().range(CoeffCategory::Local, 1).start;
        let row = self.0.divisions.row(div);
        let mut lower = row[1..].to_vec();
        lower[local_start + div].0 -= &row[0].0;
        let mut upper = row[1..]
            .iter()
            .map(|value| Int::from_integer(-value.0.clone()))
            .collect::<Vec<_>>();
        upper[local_start + div].0 += &row[0].0;
        upper[0].0 += &row[0].0;
        upper[0].0 -= 1;
        Some([lower, upper])
    }

    pub(crate) fn active_coefficients(&self, coefficients: &[Int]) -> Vec<bool> {
        assert_eq!(
            coefficients.len(),
            self.layout().constraint_width(),
            "coefficient width mismatch"
        );
        let variable_count = coefficients.len() - 1;
        let non_local = variable_count - self.n_div();
        let mut active = coefficients[1..]
            .iter()
            .map(|coefficient| !coefficient.is_zero())
            .collect::<Vec<_>>();
        for div in (0..self.n_div()).rev() {
            if !active[non_local + div] || self.div_is_marked_unknown(div) {
                continue;
            }
            let row = self.0.divisions.row(div);
            for variable in 0..(non_local + div) {
                if !row[2 + variable].is_zero() {
                    active[variable] = true;
                }
            }
        }
        active
    }

    pub(crate) fn divs_involving(
        &self,
        dimension: LocalSpaceDim,
        position: usize,
        count: usize,
    ) -> Vec<bool> {
        let end = position
            .checked_add(count)
            .expect("dimension range overflow");
        assert!(end <= self.dim(dimension), "dimension range out of bounds");
        let coefficient_start = match dimension {
            LocalSpaceDim::Div => self.layout().range(CoeffCategory::Local, 1).start + position,
            other => coefficient_column(
                self.space(),
                other.to_space_dim().expect("non-local dimension"),
                position,
                self.n_div(),
            ),
        };
        let mut marked = (0..self.n_div())
            .map(|div| {
                !self.div_is_marked_unknown(div)
                    && self.0.divisions.row(div)
                        [(1 + coefficient_start)..(1 + coefficient_start + count)]
                        .iter()
                        .any(|coefficient| !coefficient.is_zero())
            })
            .collect::<Vec<_>>();
        let local_start = self.layout().range(CoeffCategory::Local, 1).start;
        loop {
            let mut changed = false;
            for div in 0..self.n_div() {
                if marked[div] || self.div_is_marked_unknown(div) {
                    continue;
                }
                let row = self.0.divisions.row(div);
                if (0..self.n_div()).any(|dependency| {
                    marked[dependency] && !row[1 + local_start + dependency].is_zero()
                }) {
                    marked[div] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        marked
    }

    pub(crate) fn row_is_div_constraint(&self, coefficients: &[Int], div: usize) -> bool {
        if div >= self.n_div() || self.div_is_marked_unknown(div) {
            return false;
        }
        assert_eq!(
            coefficients.len(),
            self.layout().constraint_width(),
            "coefficient width mismatch"
        );
        let row = self.0.divisions.row(div);
        let local_column = self.layout().range(CoeffCategory::Local, 1).start + div;
        let mut upper = row[1..].to_vec();
        upper[local_column].0 -= &row[0].0;
        if upper == coefficients {
            return true;
        }
        for coefficient in &mut upper {
            coefficient.0 = -coefficient.0.clone();
        }
        upper[0].0 += &row[0].0;
        upper[0].0 -= 1;
        upper == coefficients
    }

    #[must_use]
    pub(crate) fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.space() == other.space() && self.0.divisions == other.0.divisions)
    }

    #[must_use]
    pub(crate) fn basic_relation_plain_is_equal(&self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.space() != other.space()
            || self.0.divisions.rows() != other.0.divisions.rows()
            || self.0.divisions.columns() != other.0.divisions.columns()
        {
            return false;
        }
        (0..self.n_div()).all(|position| {
            let left = self.0.divisions.row(position);
            let right = other.0.divisions.row(position);
            if left[0].is_zero() && right[0].is_zero() {
                true
            } else {
                left == right
            }
        })
    }

    #[must_use]
    pub fn is_equal(&self, other: &Self) -> bool {
        self.divs_known() && other.divs_known() && self.plain_is_equal(other)
    }

    #[must_use]
    pub fn is_params(&self) -> bool {
        self.space().is_params()
    }

    /// Remove every parameter dimension and its coefficient column.
    #[must_use]
    #[track_caller]
    pub fn project_out_all_params(self) -> Self {
        let count = self.dim(LocalSpaceDim::Param);
        self.drop_dims(LocalSpaceDim::Param, 0..count)
    }

    /// Align named parameters to `model`, preserving division expressions.
    #[must_use]
    #[track_caller]
    pub fn align_params(mut self, model: &Space<'id>) -> Self {
        assert!(
            self.space().has_named_params() && model.has_named_params(),
            "align_params requires named parameters on both spaces"
        );
        self.align_params_to_mut(model);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn dim(&self, dimension: LocalSpaceDim) -> usize {
        match dimension {
            LocalSpaceDim::Div => self.n_div(),
            other => self
                .space()
                .dim(other.to_space_dim().expect("space dim"))
                .expect("dimension category invalid for this local space"),
        }
    }
    fn dimension_is_named_or_nested(&self, dimension: LocalSpaceDim) -> bool {
        dimension
            .to_space_dim()
            .is_some_and(|dimension| self.space().is_named_or_nested(dimension))
    }

    #[must_use]
    #[track_caller]
    pub fn dim_id(&self, dimension: LocalSpaceDim, position: usize) -> Option<&Id<'id>> {
        match dimension {
            LocalSpaceDim::Div => {
                assert!(position < self.n_div(), "div position out of bounds");
                None
            }
            other => self.space().dim_id(other.to_space_dim().unwrap(), position),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn dim_name(&self, dimension: LocalSpaceDim, position: usize) -> Option<&str> {
        self.dim_id(dimension, position).and_then(Id::name)
    }

    #[must_use]
    #[track_caller]
    pub fn has_dim_id(&self, dimension: LocalSpaceDim, position: usize) -> bool {
        self.dim_id(dimension, position).is_some()
    }

    #[must_use]
    #[track_caller]
    pub fn has_dim_name(&self, dimension: LocalSpaceDim, position: usize) -> bool {
        self.dim_name(dimension, position).is_some()
    }

    #[must_use]
    #[track_caller]
    pub fn find_dim_by_name(&self, dimension: LocalSpaceDim, name: &str) -> Option<usize> {
        let n = self.dim(dimension);
        (0..n).find(|&pos| self.dim_name(dimension, pos) == Some(name))
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'name>(
        self,
        dimension: LocalSpaceDim,
        position: usize,
        id: impl IntoIdArg<'id, 'name>,
    ) -> Self {
        match dimension {
            LocalSpaceDim::Div => panic!("local divisions do not carry identifiers"),
            other => {
                let mut this = self;
                let space =
                    this.space()
                        .clone()
                        .set_dim_id(other.to_space_dim().unwrap(), position, id);
                crate::cow::make_mut(&mut this.0).space = space;
                this
            }
        }
    }

    #[must_use]
    #[track_caller]
    pub fn set_dim_name<'a>(
        self,
        dimension: LocalSpaceDim,
        position: usize,
        name: impl IntoName<'a>,
    ) -> Self {
        let id = self.ctx().id(name);
        self.set_dim_id(dimension, position, id)
    }

    #[must_use]
    #[track_caller]
    pub fn set_tuple_id<'name>(self, tuple: SpaceTuple, id: impl IntoIdArg<'id, 'name>) -> Self {
        let mut this = self;
        let space = this.space().clone().set_tuple_id(tuple, id);
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn add_dims(self, dimension: LocalSpaceDim, n: usize) -> Self {
        match dimension {
            LocalSpaceDim::Div => {
                let mut this = self;
                for _ in 0..n {
                    this = this.add_unknown();
                }
                this
            }
            other => {
                let pos = self.dim(other);
                self.insert_dims(other, pos, n)
            }
        }
    }

    #[must_use]
    #[track_caller]
    pub fn insert_dims(self, dimension: LocalSpaceDim, position: usize, count: usize) -> Self {
        if count == 0 && !self.dimension_is_named_or_nested(dimension) {
            return self;
        }
        let size = self.dim(dimension);
        assert!(position <= size, "dimension position out of bounds");
        match dimension {
            LocalSpaceDim::Div => {
                self.ctx().checkpoint();
                let mut this = self;
                this.insert_local_divs_mut(position, count);
                this
            }
            other => self.insert_space_dims(
                other.to_space_dim().expect("non-local dimension"),
                position,
                count,
            ),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn drop_dims(self, dimension: LocalSpaceDim, range: impl RangeBounds<usize>) -> Self {
        let size = self.dim(dimension);
        let position = match range.start_bound() {
            Bound::Included(&position) => position,
            Bound::Excluded(&position) => position.checked_add(1).expect("range start overflow"),
            Bound::Unbounded => 0,
        };
        let end = match range.end_bound() {
            Bound::Included(&position) => position.checked_add(1).expect("range end overflow"),
            Bound::Excluded(&position) => position,
            Bound::Unbounded => size,
        };
        assert!(position <= end, "range start exceeds range end");
        let count = end - position;
        if count == 0 && !self.dimension_is_named_or_nested(dimension) {
            return self;
        }
        assert!(end <= size, "dimension range out of bounds");
        match dimension {
            LocalSpaceDim::Div => {
                self.ctx().checkpoint();
                let mut this = self;
                this.drop_local_divs_mut(position, count);
                this
            }
            other => self.drop_space_dims(
                other.to_space_dim().expect("non-local dimension"),
                position,
                count,
            ),
        }
    }

    fn drop_div(mut self, position: usize) -> Self {
        assert!(position < self.n_div(), "div position out of bounds");
        self.ctx().checkpoint();
        self.drop_local_divs_mut(position, 1);
        self
    }

    /// Extract the affine expression of a known local division (C `isl_local_space_get_div`).
    #[must_use]
    #[track_caller]
    pub fn div(&self, position: usize) -> Aff<'id> {
        assert!(position < self.n_div(), "div position out of bounds");
        assert!(self.div_is_known(position), "expression of div unknown");
        assert!(self.is_set(), "cannot represent divs of map spaces");
        let mut ls = self.clone();
        // Drop divisions without an explicit representation in reverse order,
        // adjusting the retained position. Explicit divisions that depend on
        // one of these rows are retained, matching C's removal algorithm.
        let mut pos = position;
        for i in (0..ls.n_div()).rev() {
            if ls.div_is_marked_unknown(i) {
                ls = ls.drop_div(i);
                if pos > i {
                    pos -= 1;
                }
            }
        }
        assert!(ls.div_is_known(pos), "target div became unknown");
        let row = ls.0.divisions.row(pos);
        // Aff coefficients are constraint_width = 1 + total_dim + n_div (without denominator slot in coeffs?);
        // C copies entire div row into aff->v including denominator at el[0].
        // Our Aff::from_coefficients takes denominator separately and coefficients of constraint_width.
        let den = Val::from_integer(ls.ctx(), row[0].0.clone());
        let coeffs = IntVec::from_ints(ls.ctx(), row[1..].to_vec());
        Aff::from_coefficients(ls, den, coeffs)
    }

    /// Construct the lifting relation for a set local space (C `isl_local_space_lifting`).
    ///
    /// C pipeline: `reverse(domain_map(unwrap(lift(from_local_space(ls)))))`.
    /// The resulting map is `D -> [D -> local]` with:
    /// - equalities `in_i = out_i` for each original set dimension
    /// - floor inequalities for each known division, with original set vars on the
    ///   domain and local vars on the trailing range block (zeros on the range copy of `D`)
    #[must_use]
    #[track_caller]
    pub fn lifting(self) -> BasicMap<'id> {
        assert!(self.is_set(), "lifting only defined on set spaces");
        let n_div = self.n_div();
        let set_space = self.space().clone();
        let n_param = set_space.n_param();
        let n_set = set_space.dim(SpaceDim::Set).expect("set");

        // Final space: D -> wrap(D -> local), matching reverse(domain_map(unwrap(lift(...)))).
        let mut domain_space = set_space.clone();
        for i in 0..n_set {
            if let Some(id) = set_space.dim_id(SpaceDim::Set, i).cloned() {
                domain_space = domain_space.set_dim_id(SpaceDim::Set, i, id);
            }
        }
        if let Some(name) = set_space.tuple_name(SpaceTuple::Set) {
            domain_space = domain_space.set_tuple_name(SpaceTuple::Set, name);
        }
        for i in 0..n_param {
            if let Some(id) = set_space.dim_id(SpaceDim::Param, i).cloned() {
                domain_space = domain_space.set_dim_id(SpaceDim::Param, i, id);
            }
        }

        let mut local_space_meta = SetSpace::anonymous(self.ctx(), n_param, n_div).into_space();
        local_space_meta = local_space_meta.set_tuple_name(SpaceTuple::Set, "local");
        for i in 0..n_param {
            if let Some(id) = set_space.dim_id(SpaceDim::Param, i).cloned() {
                local_space_meta = local_space_meta.set_dim_id(SpaceDim::Param, i, id);
            }
        }
        let domain = SetSpace::try_from_space(domain_space).expect("set domain");
        let local = SetSpace::try_from_space(local_space_meta).expect("local");
        let nested = MapSpace::from_domain_and_range(domain.clone(), local).wrap();
        let final_map = MapSpace::from_domain_and_range(domain, nested);
        let final_ls = LocalSpace::from(final_map.into_space());
        let width = final_ls.layout().constraint_width();
        // layout: [cst, params, in(n_set), out_D(n_set), out_local(n_div)]
        let in0 = 1 + n_param;
        let out_d0 = in0 + n_set;

        let mut constraints = Vec::new();

        // domain_map equate + reverse → in_i = out_D_i. C/gauss emits high indices first.
        for i in (0..n_set).rev() {
            let mut coeffs = vec![Int::zero(); width];
            coeffs[in0 + i] = Int::from_i64(-1);
            coeffs[out_d0 + i] = Int::from_i64(1);
            constraints.push(Constraint::equality(
                final_ls.clone(),
                IntVec::from_ints(self.ctx(), coeffs),
            ));
        }

        // Floor inequalities from known divs, remapped set→in and local→out_local.
        for div in 0..n_div {
            if self.div_is_marked_unknown(div) {
                continue;
            }
            let (upper, lower) = floor_div_coeffs_on_set(&self, div);
            constraints.push(Constraint::inequality(
                final_ls.clone(),
                IntVec::from_ints(
                    self.ctx(),
                    remap_set_div_to_lifting(&upper, n_param, n_set, n_div),
                ),
            ));
            constraints.push(Constraint::inequality(
                final_ls.clone(),
                IntVec::from_ints(
                    self.ctx(),
                    remap_set_div_to_lifting(&lower, n_param, n_set, n_div),
                ),
            ));
        }

        BasicMap::from_constraints(final_ls, constraints)
    }

    #[must_use]
    #[track_caller]
    pub fn domain(self) -> Self {
        assert!(self.space().is_map(), "domain requires map local space");
        let output_dimensions = self
            .space()
            .dim(SpaceDim::Out)
            .expect("map output dimensions");
        let mut this = self.drop_space_dims(SpaceDim::Out, 0, output_dimensions);
        let space = this.space().clone().domain_raw();
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn range(self) -> Self {
        assert!(self.space().is_map(), "range requires map local space");
        let input_dimensions = self
            .space()
            .dim(SpaceDim::In)
            .expect("map input dimensions");
        let mut this = self.drop_space_dims(SpaceDim::In, 0, input_dimensions);
        let space = this.space().clone().range_raw();
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn from_domain(self) -> Self {
        assert!(self.is_set(), "from_domain requires set local space");
        let mut this = self;
        let space = this.space().clone().from_domain_raw();
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn set_from_params(self) -> Self {
        assert!(
            self.space().is_params(),
            "set_from_params requires a parameter local space"
        );
        let mut this = self;
        let space = SetSpace::set_from_params(this.space().clone()).into_space();
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    pub(crate) fn wrapped_domain_reverse(mut self) -> Self {
        assert!(
            self.space().is_wrapping(),
            "domain_reverse requires a wrapped map domain"
        );
        let nested = self
            .space()
            .nested(SpaceTuple::Set)
            .expect("wrapped set contains nested map");
        let n_domain = nested.dim(SpaceDim::In).expect("nested map domain");
        let n_range = nested.dim(SpaceDim::Out).expect("nested map range");
        let parameter_count = self.space().n_param();
        let inner = crate::cow::make_mut(&mut self.0);
        inner.divisions.move_columns(
            2 + parameter_count + n_domain + n_range,
            2 + parameter_count,
            n_domain,
        );
        inner.space = SetSpace::try_from_space(inner.space.clone())
            .expect("set local space")
            .wrapped_reverse()
            .into_space();
        self
    }

    pub(crate) fn reverse_map(mut self) -> Self {
        assert!(self.space().is_map(), "reverse requires map local space");
        let n_domain = self
            .space()
            .dim(SpaceDim::In)
            .expect("map domain dimensions");
        let n_range = self
            .space()
            .dim(SpaceDim::Out)
            .expect("map range dimensions");
        let parameter_count = self.space().n_param();
        let inner = crate::cow::make_mut(&mut self.0);
        inner.divisions.move_columns(
            2 + parameter_count + n_domain + n_range,
            2 + parameter_count,
            n_domain,
        );
        inner.space = inner.space.clone().reverse();
        self
    }

    #[must_use]
    #[track_caller]
    pub fn wrap(self) -> Self {
        assert!(self.space().is_map(), "wrap requires map local space");
        let mut this = self;
        let space = this.space().clone().wrap();
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    pub(crate) fn replace_visible_space_mut(&mut self, space: Space<'id>) {
        assert_eq!(
            self.space().n_param(),
            space.n_param(),
            "local-space parameter width mismatch"
        );
        assert_eq!(
            self.space().total_dim(),
            space.total_dim(),
            "local-space visible width mismatch"
        );
        crate::cow::make_mut(&mut self.0).space = space;
    }
    pub(crate) fn substitute_visible_affine_mut(
        &mut self,
        dimension: LocalSpaceDim,
        position: usize,
        coefficients: &[Int],
    ) {
        let dimension = match dimension {
            LocalSpaceDim::Param => SpaceDim::Param,
            LocalSpaceDim::Set => SpaceDim::Set,
            LocalSpaceDim::In => SpaceDim::In,
            LocalSpaceDim::Out => SpaceDim::Out,
            LocalSpaceDim::Div => panic!("visible dimension required"),
        };
        assert_eq!(
            coefficients.len(),
            self.layout().constraint_width(),
            "affine coefficient width mismatch"
        );
        let column = coefficient_column(self.space(), dimension, position, self.n_div());
        assert!(
            coefficients[column].is_zero(),
            "replacement affine must not involve the substituted dimension"
        );
        let division_column = column + 1;
        let inner = crate::cow::make_mut(&mut self.0);
        for row in 0..inner.divisions.rows() {
            let target = inner.divisions.row_mut(row);
            let multiplier = core::mem::replace(&mut target[division_column], Int::zero());
            if !multiplier.is_zero() {
                for (target, source) in target[1..].iter_mut().zip(coefficients) {
                    target.0 += &multiplier.0 * &source.0;
                }
                normalize_division_row(target);
            }
        }
    }

    #[must_use]
    #[track_caller]
    pub fn flatten_domain(self) -> Self {
        let mut this = self;
        if this.space().is_map() {
            let space = MapSpace::try_from_space(this.space().clone())
                .expect("map")
                .flatten_domain()
                .into_space();
            crate::cow::make_mut(&mut this.0).space = space;
        }
        this
    }

    #[must_use]
    #[track_caller]
    pub fn flatten_range(self) -> Self {
        let mut this = self;
        let space = if this.space().is_map() {
            MapSpace::try_from_space(this.space().clone())
                .expect("map")
                .flatten_range()
                .into_space()
        } else if this.space().is_set() {
            SetSpace::try_from_space(this.space().clone())
                .expect("set")
                .flatten()
                .into_space()
        } else {
            return this;
        };
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn intersect(self, other: Self) -> Self {
        assert!(
            self.space() == other.space(),
            "intersect requires identical spaces"
        );
        if other.n_div() == 0 {
            return self;
        }
        if self.n_div() == 0 {
            return other;
        }
        if self.plain_is_equal(&other) {
            return self;
        }
        self.ctx().checkpoint();
        let divisions = merge_divisions(&self.0.divisions, &other.0.divisions);
        let mut this = self;
        crate::cow::make_mut(&mut this.0).divisions = divisions;
        this
    }

    pub(crate) fn merge_for_aff(&self, other: &Self) -> (Self, Vec<usize>, Vec<usize>) {
        assert_eq!(
            self.space(),
            other.space(),
            "local division merge requires identical spaces"
        );
        let (divisions, left, right) =
            merge_divisions_with_expansions(&self.0.divisions, &other.0.divisions);
        (
            Self(crate::cow::new(LocalSpaceInner {
                space: self.space().clone(),
                divisions,
            })),
            left,
            right,
        )
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the dimension category or insertion range is invalid for this space, or the resulting layout overflows.
    pub(crate) fn insert_space_dims(
        mut self,
        dimension: SpaceDim,
        position: usize,
        count: usize,
    ) -> Self {
        self.insert_dims_mut(dimension, position, count);
        self
    }

    pub(crate) fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let size = self
            .space()
            .dim(dimension)
            .expect("dimension category is invalid for this local space");
        assert!(position <= size, "dimension position out of bounds");
        if count == 0 {
            if self.space().is_named_or_nested(dimension) {
                crate::cow::make_mut(&mut self.0)
                    .space
                    .insert_dims_mut(dimension, position, count);
            }
            return;
        }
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
    pub fn drop_unused_dims(self, dimension: LocalSpaceDim, position: usize, count: usize) -> Self {
        let end = position
            .checked_add(count)
            .expect("dimension range overflow");
        assert!(end <= self.dim(dimension), "dimension range out of bounds");
        if count != 0 {
            let coefficient_start = match dimension {
                LocalSpaceDim::Div => self.layout().range(CoeffCategory::Local, 1).start + position,
                other => coefficient_column(
                    self.space(),
                    other.to_space_dim().expect("non-local dimension"),
                    position,
                    self.n_div(),
                ),
            };
            assert!(
                (0..self.n_div())
                    .filter(|row| {
                        dimension != LocalSpaceDim::Div || *row < position || *row >= end
                    })
                    .all(|row| self.0.divisions.row(row)
                        [(1 + coefficient_start)..(1 + coefficient_start + count)]
                        .iter()
                        .all(Int::is_zero)),
                "cannot structurally drop a dimension used by a local division"
            );
        }
        self.drop_dims(dimension, position..end)
    }

    #[must_use]
    #[track_caller]
    pub(crate) fn drop_space_dims(
        mut self,
        dimension: SpaceDim,
        position: usize,
        count: usize,
    ) -> Self {
        self.drop_dims_mut(dimension, position, count);
        self
    }

    pub(crate) fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let size = self
            .space()
            .dim(dimension)
            .expect("dimension category is invalid for this local space");
        let end_position = position
            .checked_add(count)
            .expect("dimension range overflow");
        assert!(end_position <= size, "dimension range out of bounds");
        if count == 0 {
            if self.space().is_named_or_nested(dimension) {
                crate::cow::make_mut(&mut self.0)
                    .space
                    .drop_dims_mut(dimension, position, count);
            }
            return;
        }
        let column = coefficient_column(self.space(), dimension, position, self.n_div());
        let inner = crate::cow::make_mut(&mut self.0);
        inner.space.drop_dims_mut(dimension, position, count);
        inner.divisions.drop_columns(column + 1, count);
    }

    pub(crate) fn reset_space_mut(&mut self, space: Space<'id>) {
        assert_eq!(
            self.space().total_dim(),
            space.total_dim(),
            "reset space dimension mismatch"
        );
        crate::cow::make_mut(&mut self.0).space = space;
    }

    pub(crate) fn existentialize_space_dims_mut(
        &mut self,
        dimension: SpaceDim,
        position: usize,
        count: usize,
        remove: bool,
    ) {
        let size = self
            .space()
            .dim(dimension)
            .expect("dimension category is invalid for this local space");
        let end = position
            .checked_add(count)
            .expect("dimension range overflow");
        assert!(end <= size, "dimension range out of bounds");
        if count == 0 {
            if remove {
                crate::cow::make_mut(&mut self.0)
                    .space
                    .drop_dims_mut(dimension, position, count);
            }
            return;
        }

        let source = coefficient_column(self.space(), dimension, position, self.n_div());
        let local = self.layout().range(CoeffCategory::Local, 1).start;
        let old_divs = self.n_div();
        let inner = crate::cow::make_mut(&mut self.0);
        inner.divisions.insert_columns(local + 1, count);
        inner.divisions.insert_rows(0, count);
        for row in count..count + old_divs {
            let values = inner.divisions.row_mut(row);
            for offset in 0..count {
                values[local + 1 + offset] =
                    core::mem::replace(&mut values[source + 1 + offset], Int::zero());
            }
        }
        if remove {
            inner.space.drop_dims_mut(dimension, position, count);
            inner.divisions.drop_columns(source + 1, count);
        }
    }

    pub(crate) fn forget_divisions_involving_space_dims(
        &mut self,
        dimension: SpaceDim,
        position: usize,
        count: usize,
    ) {
        let dimension = match dimension {
            SpaceDim::Param => LocalSpaceDim::Param,
            SpaceDim::Set => LocalSpaceDim::Set,
            SpaceDim::In => LocalSpaceDim::In,
            SpaceDim::Out => LocalSpaceDim::Out,
        };
        let marked = self.divs_involving(dimension, position, count);
        if !marked.iter().any(|marked| *marked) {
            return;
        }
        let inner = crate::cow::make_mut(&mut self.0);
        for (row, marked) in marked.into_iter().enumerate() {
            if marked {
                inner.divisions.row_mut(row)[0] = Int::zero();
            }
        }
    }
    pub(crate) fn forget_divisions_involving_local_divs(&mut self, position: usize, count: usize) {
        let marked = self.divs_involving(LocalSpaceDim::Div, position, count);
        if !marked.iter().any(|marked| *marked) {
            return;
        }
        let inner = crate::cow::make_mut(&mut self.0);
        for (row, marked) in marked.into_iter().enumerate() {
            if marked {
                inner.divisions.row_mut(row)[0] = Int::zero();
            }
        }
    }

    pub(crate) fn substitute_unit_local_equality_mut(&mut self, position: usize, equality: &[Int]) {
        assert!(
            position < self.n_div(),
            "local division position out of bounds"
        );
        assert_eq!(
            equality.len(),
            self.layout().constraint_width(),
            "equality coefficient width mismatch"
        );
        let local_start = self.layout().range(CoeffCategory::Local, 1).start;
        let column = local_start + position;
        let pivot = equality[column].0.clone();
        assert!(
            pivot == 1 || pivot == -1,
            "local equality pivot is not a unit"
        );
        let last_local = (0..self.n_div())
            .rfind(|local| !equality[local_start + local].is_zero())
            .expect("local equality has no local coefficient");
        let inner = crate::cow::make_mut(&mut self.0);
        for div in 0..inner.divisions.rows() {
            if div == position || inner.divisions.row(div)[0].is_zero() {
                continue;
            }
            let multiplier = inner.divisions.row(div)[1 + column].0.clone();
            if multiplier == 0 {
                continue;
            }
            let row = inner.divisions.row_mut(div);
            if last_local >= div {
                row[0] = Int::zero();
                continue;
            }
            let factor = if pivot == 1 { multiplier } else { -multiplier };
            for (value, pivot_value) in row[1..].iter_mut().zip(equality) {
                value.0 -= Integer::from(&factor * &pivot_value.0);
            }
            normalize_division_row(row);
        }
    }

    pub(crate) fn eliminate_variable_with_equality_mut(
        &mut self,
        column: usize,
        equality: &[Int],
    ) {
        assert_eq!(
            equality.len(),
            self.layout().constraint_width(),
            "equality coefficient width mismatch"
        );
        assert!(column < equality.len(), "equality column out of bounds");
        assert!(
            !equality[column].is_zero(),
            "equality pivot must be nonzero"
        );
        let local_start = self.layout().range(CoeffCategory::Local, 1).start;
        let last_local = equality[local_start..]
            .iter()
            .rposition(|coefficient| !coefficient.is_zero());
        let any = (0..self.n_div()).any(|div| {
            !self.0.divisions.row(div)[0].is_zero()
                && !self.0.divisions.row(div)[1 + column].is_zero()
        });
        if !any {
            return;
        }

        let pivot = equality[column].0.clone();
        let inner = crate::cow::make_mut(&mut self.0);
        for div in 0..inner.divisions.rows() {
            if inner.divisions.row(div)[0].is_zero()
                || inner.divisions.row(div)[1 + column].is_zero()
            {
                continue;
            }
            let ordered = last_local.is_none_or(|last_local| last_local < div);
            let row = inner.divisions.row_mut(div);
            if !ordered {
                for value in row {
                    *value = Int::zero();
                }
                continue;
            }

            let coefficient = row[1 + column].0.clone();
            let divisor = integer_gcd(pivot.clone(), coefficient.clone());
            let mut target_multiplier = Integer::from(&pivot / &divisor);
            target_multiplier.abs_mut();
            let mut equality_multiplier = Integer::from(&coefficient / &divisor);
            if pivot > 0 {
                equality_multiplier = -equality_multiplier;
            }
            row[0].0 *= &target_multiplier;
            for (target, source) in row[1..].iter_mut().zip(equality) {
                let mut value = Integer::from(&target_multiplier * &target.0);
                value += Integer::from(&equality_multiplier * &source.0);
                target.0 = value;
            }
            normalize_division_row(row);
        }
    }

    pub(crate) fn set_unknown_division_from_equality_mut(
        &mut self,
        position: usize,
        equality: &[Int],
    ) {
        assert!(position < self.n_div(), "div position out of bounds");
        assert_eq!(
            equality.len(),
            self.layout().constraint_width(),
            "equality coefficient width mismatch"
        );
        if !self.div_is_marked_unknown(position) {
            return;
        }
        let local_start = self.layout().range(CoeffCategory::Local, 1).start;
        if (0..position).any(|earlier| {
            !equality[local_start + earlier].is_zero() && self.div_is_marked_unknown(earlier)
        }) {
            return;
        }
        let column = local_start + position;
        assert!(
            equality[column].0 > 0,
            "division equality pivot must be positive"
        );
        let inner = crate::cow::make_mut(&mut self.0);
        let row = inner.divisions.row_mut(position);
        row[0] = equality[column].clone();
        for (target, source) in row[1..].iter_mut().zip(equality) {
            target.0 = -source.0.clone();
        }
        row[1 + column] = Int::zero();
    }

    pub(crate) fn flatten_unit_nested_divisions_mut(&mut self) -> bool {
        let local_start = self.layout().range(CoeffCategory::Local, 1).start;
        let mut changed = false;
        loop {
            let mut candidate = None;
            for target in 0..self.n_div() {
                if !self.div_is_known(target) {
                    continue;
                }
                for dependency in 0..target {
                    if self.div_is_known(dependency)
                        && self.0.divisions.row(target)[1 + local_start + dependency].0 == 1
                    {
                        candidate = Some((target, dependency));
                        break;
                    }
                }
                if candidate.is_some() {
                    break;
                }
            }
            let Some((target, dependency)) = candidate else {
                return changed;
            };
            let dependency_row = self.0.divisions.row(dependency).to_vec();
            let denominator = dependency_row[0].0.clone();
            let dependency_column = 1 + local_start + dependency;
            let inner = crate::cow::make_mut(&mut self.0);
            let target_row = inner.divisions.row_mut(target);
            target_row[0].0 *= &denominator;
            for column in 1..target_row.len() {
                if column == dependency_column {
                    target_row[column] = Int::zero();
                } else {
                    target_row[column].0 *= &denominator;
                    target_row[column].0 += &dependency_row[column].0;
                }
            }
            normalize_division_row(target_row);
            changed = true;
        }
    }

    pub(crate) fn insert_local_divs_mut(&mut self, position: usize, count: usize) {
        assert!(
            position <= self.n_div(),
            "local division position out of bounds"
        );
        if count == 0 {
            return;
        }
        let column = self.layout().range(CoeffCategory::Local, 1).start + position;
        let inner = crate::cow::make_mut(&mut self.0);
        inner.divisions.insert_columns(column + 1, count);
        inner.divisions.insert_rows(position, count);
    }

    pub(crate) fn drop_local_divs_mut(&mut self, position: usize, count: usize) {
        let end_position = position
            .checked_add(count)
            .expect("local division range overflow");
        assert!(
            end_position <= self.n_div(),
            "local division range out of bounds"
        );
        if count == 0 {
            return;
        }
        let column = self.layout().range(CoeffCategory::Local, 1).start + position;
        let inner = crate::cow::make_mut(&mut self.0);
        inner.divisions.drop_columns(column + 1, count);
        inner.divisions.drop_rows(position, count);
    }
    #[must_use]
    #[track_caller]
    pub fn move_dims(
        self,
        destination: LocalSpaceDim,
        destination_position: usize,
        source: LocalSpaceDim,
        source_position: usize,
        count: usize,
    ) -> Self {
        if count == 0
            && !self.dimension_is_named_or_nested(source)
            && !self.dimension_is_named_or_nested(destination)
        {
            return self;
        }
        let source_size = self.dim(source);
        let destination_size = self.dim(destination);
        let source_end = source_position
            .checked_add(count)
            .expect("source dimension range overflow");
        assert!(
            source_end <= source_size,
            "source dimension range out of bounds"
        );
        assert!(
            destination_position <= destination_size,
            "destination dimension position out of bounds"
        );
        assert!(
            destination != LocalSpaceDim::Div && source != LocalSpaceDim::Div,
            "cannot move local divisions"
        );
        let source = source.to_space_dim().expect("non-local dimension");
        let destination = destination.to_space_dim().expect("non-local dimension");
        if destination == source {
            assert!(
                destination_position == source_position,
                "moving dimensions within the same type is unsupported"
            );
            return self;
        }
        if count == 0 {
            return self.move_space_dims(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
        }
        self.move_space_dims(
            destination,
            destination_position,
            source,
            source_position,
            count,
        )
    }

    pub(crate) fn move_space_dims(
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
        let source_size = self
            .space()
            .dim(source)
            .expect("source category is invalid for this local space");
        let destination_size = self
            .space()
            .dim(destination)
            .expect("destination category is invalid for this local space");
        let source_end = source_position
            .checked_add(count)
            .expect("source range overflow");
        assert!(source_end <= source_size, "source range out of bounds");
        assert!(
            destination_position <= destination_size,
            "destination position out of bounds"
        );
        let same = source == destination;
        assert!(
            count == 0 || !same || destination_position == source_position,
            "moving dimensions within the same category is unsupported"
        );
        if count == 0 {
            if self.space().is_named_or_nested(source)
                || self.space().is_named_or_nested(destination)
            {
                crate::cow::make_mut(&mut self.0).space.move_dims_mut(
                    destination,
                    destination_position,
                    source,
                    source_position,
                    count,
                );
            }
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

    #[cfg(test)]
    fn div_matrix_i64(&self) -> (usize, usize, Vec<Vec<i64>>) {
        let rows = self.n_div();
        let cols = self.0.divisions.columns();
        let data = (0..rows)
            .map(|r| {
                self.0
                    .divisions
                    .row(r)
                    .iter()
                    .map(|v| v.0.to_i64().expect("div entry fits i64"))
                    .collect()
            })
            .collect();
        (rows, cols, data)
    }

    pub(crate) fn reduce_relation_div_coefficients(
        &mut self,
        equalities: &mut DenseRows,
        inequalities: &mut DenseRows,
    ) {
        let n_div = self.n_div();
        if n_div == 0 {
            return;
        }
        let constraint_width = self.layout().constraint_width();
        assert_eq!(
            equalities.columns(),
            constraint_width,
            "relation equality width mismatch"
        );
        assert_eq!(
            inequalities.columns(),
            constraint_width,
            "relation inequality width mismatch"
        );
        let local_start = constraint_width - n_div;

        for div in 0..n_div {
            if self.0.divisions.row(div)[0].is_zero() {
                continue;
            }
            for position in 1..local_start + div {
                let denominator = self.0.divisions.row(div)[0].0.clone();
                let coefficient = self.0.divisions.row(div)[1 + position].0.clone();
                if coefficient == 0 {
                    continue;
                }
                let doubled = Integer::from(&coefficient * 2);
                let mut absolute_doubled = doubled.clone();
                absolute_doubled.abs_mut();
                if absolute_doubled < denominator || doubled == denominator {
                    continue;
                }

                let quotient = floor_div(&coefficient, &denominator);
                let remainder =
                    Integer::from(coefficient - Integer::from(&quotient * &denominator));
                let mut shift = quotient;
                if Integer::from(&remainder * 2) > denominator {
                    shift += 1;
                }
                shift = -shift;
                if shift == 0 {
                    continue;
                }

                let inner = crate::cow::make_mut(&mut self.0);
                inner.divisions.row_mut(div)[1 + position].0 +=
                    Integer::from(&shift * &denominator);

                let relation_div_column = local_start + div;
                for row in 0..equalities.rows() {
                    let multiplier = equalities.row(row)[relation_div_column].0.clone();
                    if multiplier != 0 {
                        equalities.row_mut(row)[position].0 -=
                            Integer::from(&shift * multiplier);
                    }
                }
                for row in 0..inequalities.rows() {
                    let multiplier = inequalities.row(row)[relation_div_column].0.clone();
                    if multiplier != 0 {
                        inequalities.row_mut(row)[position].0 -=
                            Integer::from(&shift * multiplier);
                    }
                }

                let division_reference_column = 1 + relation_div_column;
                for target in 0..n_div {
                    if inner.divisions.row(target)[0].is_zero() {
                        continue;
                    }
                    let multiplier =
                        inner.divisions.row(target)[division_reference_column].0.clone();
                    if multiplier != 0 {
                        inner.divisions.row_mut(target)[1 + position].0 -=
                            Integer::from(&shift * multiplier);
                    }
                }
            }
        }

        let inner = crate::cow::make_mut(&mut self.0);
        for div in 0..n_div {
            if !inner.divisions.row(div)[0].is_zero() {
                normalize_division_row(inner.divisions.row_mut(div));
            }
        }
    }

    pub(crate) fn flatten_relation_division_dependencies(&mut self) {
        let n_div = self.n_div();
        if n_div == 0 {
            return;
        }
        let row_local = self.0.divisions.columns() - n_div;
        for target in 1..n_div {
            for source_position in 0..target {
                if self.0.divisions.row(target)[row_local + source_position].0 != 1 {
                    continue;
                }
                let source = self.0.divisions.row(source_position).to_vec();
                let inner = crate::cow::make_mut(&mut self.0);
                substitute_division_row(
                    inner.divisions.row_mut(target),
                    row_local + source_position,
                    &source,
                );
                normalize_division_row(inner.divisions.row_mut(target));
            }
        }
    }

    pub(crate) fn normalize_affine_divisions(&mut self, coefficients: &mut [Int]) {
        let n_div = self.n_div();
        assert_eq!(
            coefficients.len(),
            self.layout().constraint_width(),
            "affine coefficient width mismatch"
        );
        if n_div == 0 {
            return;
        }

        let affine_local = coefficients.len() - n_div;
        let row_local = affine_local + 1;

        // Substitute integral local divisions into the affine expression and
        // every subsequent local division.
        for div in 0..n_div {
            let source = self.0.divisions.row(div).to_vec();
            if source[0].0 != 1 {
                continue;
            }
            let inner = crate::cow::make_mut(&mut self.0);
            for target in div + 1..n_div {
                if inner.divisions.row(target)[row_local + div].is_zero() {
                    continue;
                }
                substitute_division_row(inner.divisions.row_mut(target), row_local + div, &source);
                normalize_division_row(inner.divisions.row_mut(target));
            }

            let multiplier = core::mem::replace(&mut coefficients[affine_local + div], Int::zero());
            if !multiplier.is_zero() {
                for (target, source) in coefficients.iter_mut().zip(&source[1..]) {
                    target.0 += &multiplier.0 * &source.0;
                }
            }
        }

        // Flatten floor((f + floor(g / n)) / m) whenever the inner floor has
        // unit coefficient, exactly as isl_aff_normalize does.
        for target in 1..n_div {
            for source_position in 0..target {
                if self.0.divisions.row(target)[row_local + source_position].0 != 1 {
                    continue;
                }
                let source = self.0.divisions.row(source_position).to_vec();
                let inner = crate::cow::make_mut(&mut self.0);
                substitute_division_row(
                    inner.divisions.row_mut(target),
                    row_local + source_position,
                    &source,
                );
                normalize_division_row(inner.divisions.row_mut(target));
            }
        }

        // Insertion-sort local divisions and keep their coefficient columns
        // synchronized. Equal definitions retain a zeroed duplicate until
        // the affine-level unused-division pass removes it.
        let comparison_offset = self.0.divisions.columns() - n_div;
        for i in 1..n_div {
            for j in (0..i).rev() {
                let ordering = compare_division_rows(
                    self.0.divisions.row(j),
                    j,
                    self.0.divisions.row(j + 1),
                    j + 1,
                    comparison_offset,
                );
                match ordering {
                    Ordering::Less => break,
                    Ordering::Equal => {
                        let right = core::mem::replace(
                            &mut coefficients[affine_local + j + 1],
                            Int::zero(),
                        );
                        coefficients[affine_local + j].0 += right.0;
                    }
                    Ordering::Greater => {
                        coefficients.swap(affine_local + j, affine_local + j + 1);
                        let inner = crate::cow::make_mut(&mut self.0);
                        let left = inner.divisions.row(j).to_vec();
                        let right = inner.divisions.row(j + 1).to_vec();
                        inner.divisions.row_mut(j).clone_from_slice(&right);
                        inner.divisions.row_mut(j + 1).clone_from_slice(&left);
                        for row in 0..n_div {
                            inner
                                .divisions
                                .row_mut(row)
                                .swap(comparison_offset + j, comparison_offset + j + 1);
                        }
                    }
                }
            }
        }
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

fn substitute_division_row(target: &mut [Int], position: usize, source: &[Int]) {
    assert_eq!(target.len(), source.len(), "division row width mismatch");
    let multiplier = core::mem::replace(&mut target[position], Int::zero());
    let denominator = source[0].0.clone();
    for (target, source) in target[1..].iter_mut().zip(&source[1..]) {
        let mut value = rug::Integer::from(&denominator * &target.0);
        value += &multiplier.0 * &source.0;
        target.0 = value;
    }
    target[0].0 *= denominator;
}

fn normalize_division_row(row: &mut [Int]) {
    let mut divisor = row[0].0.clone();
    divisor.abs_mut();
    for coefficient in &row[2..] {
        divisor = integer_gcd(divisor, coefficient.0.clone());
        if divisor == 1 {
            return;
        }
    }
    assert_ne!(divisor, 0, "invalid all-zero known division");
    if divisor == 1 {
        return;
    }
    row[0].0 /= &divisor;
    row[1].0 = floor_div(&row[1].0, &divisor);
    for coefficient in &mut row[2..] {
        coefficient.0 /= &divisor;
    }
}

fn expand_division_row(
    source: &DenseRows,
    position: usize,
    expansion: &[usize],
    non_local: usize,
    result_columns: usize,
) -> Vec<Int> {
    let source_row = source.row(position);
    let mut result = vec![Int::zero(); result_columns];
    result[..non_local].clone_from_slice(&source_row[..non_local]);
    for prior in 0..position {
        result[non_local + expansion[prior]] = source_row[non_local + prior].clone();
    }
    result
}

fn compare_division_rows(
    left: &[Int],
    left_position: usize,
    right: &[Int],
    right_position: usize,
    comparison_offset: usize,
) -> Ordering {
    let left_last = if left[0].is_zero() {
        comparison_offset + left_position
    } else {
        left.iter()
            .rposition(|value| !value.is_zero())
            .expect("known division has a nonzero denominator")
    };
    let right_last = if right[0].is_zero() {
        comparison_offset + right_position
    } else {
        right
            .iter()
            .rposition(|value| !value.is_zero())
            .expect("known division has a nonzero denominator")
    };
    left_last.cmp(&right_last).then_with(|| {
        left.iter()
            .zip(right)
            .find_map(|(left, right)| {
                let ordering = left.0.cmp(&right.0);
                (ordering != Ordering::Equal).then_some(ordering)
            })
            .unwrap_or(Ordering::Equal)
    })
}

fn merge_divisions(left: &DenseRows, right: &DenseRows) -> DenseRows {
    merge_divisions_with_expansions(left, right).0
}

fn merge_divisions_with_expansions(
    left: &DenseRows,
    right: &DenseRows,
) -> (DenseRows, Vec<usize>, Vec<usize>) {
    let left_count = left.rows();
    let right_count = right.rows();
    let non_local = left
        .columns()
        .checked_sub(left_count)
        .expect("invalid local division matrix");
    assert_eq!(
        right.columns().checked_sub(right_count),
        Some(non_local),
        "local division matrix width mismatch"
    );
    let capacity = left_count
        .checked_add(right_count)
        .expect("local division count overflow");
    let result_columns = non_local
        .checked_add(capacity)
        .expect("local division matrix width overflow");
    // isl_merge_divs keeps one extra scratch row while comparing candidates,
    // so cmp_row observes n_col - n_row == non_local - 1 until the merge ends.
    let comparison_offset = non_local
        .checked_sub(1)
        .expect("local division rows include a denominator column");
    let mut left_expansion = vec![usize::MAX; left_count];
    let mut right_expansion = vec![usize::MAX; right_count];
    let mut rows = Vec::with_capacity(capacity);
    let (mut left_position, mut right_position) = (0, 0);

    while left_position < left_count && right_position < right_count {
        let left_row = expand_division_row(
            left,
            left_position,
            &left_expansion,
            non_local,
            result_columns,
        );
        let right_row = expand_division_row(
            right,
            right_position,
            &right_expansion,
            non_local,
            result_columns,
        );
        let result_position = rows.len();
        match compare_division_rows(
            &left_row,
            result_position,
            &right_row,
            result_position + 1,
            comparison_offset,
        ) {
            Ordering::Equal => {
                left_expansion[left_position] = result_position;
                right_expansion[right_position] = result_position;
                left_position += 1;
                right_position += 1;
                rows.push(left_row);
            }
            Ordering::Less => {
                left_expansion[left_position] = result_position;
                left_position += 1;
                rows.push(left_row);
            }
            Ordering::Greater => {
                right_expansion[right_position] = result_position;
                right_position += 1;
                rows.push(right_row);
            }
        }
    }
    while left_position < left_count {
        let result_position = rows.len();
        rows.push(expand_division_row(
            left,
            left_position,
            &left_expansion,
            non_local,
            result_columns,
        ));
        left_expansion[left_position] = result_position;
        left_position += 1;
    }
    while right_position < right_count {
        let result_position = rows.len();
        rows.push(expand_division_row(
            right,
            right_position,
            &right_expansion,
            non_local,
            result_columns,
        ));
        right_expansion[right_position] = result_position;
        right_position += 1;
    }

    let final_columns = non_local
        .checked_add(rows.len())
        .expect("local division matrix width overflow");
    let mut result = DenseRows::empty(final_columns);
    for mut row in rows {
        row.truncate(final_columns);
        result.push(row);
    }
    (result, left_expansion, right_expansion)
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

impl fmt::Debug for LocalSpace<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LocalSpace")
            .field("space", self.space())
            .field("divisions", &self.0.divisions)
            .finish()
    }
}

/// Floor inequalities for div `d = floor(f/m)` on a set local space.
/// Returns (upper, lower) coefficient rows in set+div layout `[cst, params, set, locals]`.
/// upper: f - m d >= 0
/// lower: -(f - (m-1)) + m d >= 0
fn floor_div_coeffs_on_set(ls: &LocalSpace<'_>, div: usize) -> (Vec<Int>, Vec<Int>) {
    let row = ls.0.divisions.row(div);
    let m = row[0].0.clone();
    assert!(m != 0, "known division denominator must be nonzero");
    let width = ls.layout().constraint_width();
    let local_pos = ls.layout().range(CoeffCategory::Local, 1).start + div;

    // upper: copy f (row[1..]) and set local coeff to -m
    let mut upper = vec![Int::zero(); width];
    for i in 0..width.min(row.len().saturating_sub(1)) {
        upper[i] = row[1 + i].clone();
    }
    if local_pos < upper.len() {
        upper[local_pos] = Int(-m.clone());
    }

    // lower: negate f, local = +m, const += m - 1
    let mut lower = vec![Int::zero(); width];
    for i in 0..width.min(row.len().saturating_sub(1)) {
        let mut v = row[1 + i].clone();
        v.0 = -v.0;
        lower[i] = v;
    }
    if local_pos < lower.len() {
        lower[local_pos] = Int(m.clone());
    }
    let mut c = lower[0].0.clone();
    c += &m;
    c -= 1;
    lower[0] = Int(c);
    (upper, lower)
}

/// Remap set+div constraint coeffs onto lifting map `D -> [D -> local]`:
/// `[cst, params, set, locals]` → `[cst, params, in=set, out_D=0, out_local=locals]`.
fn remap_set_div_to_lifting(
    coeffs: &[Int],
    n_param: usize,
    n_set: usize,
    n_div: usize,
) -> Vec<Int> {
    let width = 1 + n_param + n_set + n_set + n_div;
    let mut out = vec![Int::zero(); width];
    let in0 = 1 + n_param;
    let out_l0 = in0 + n_set + n_set;
    // cst + params
    let head = (1 + n_param).min(coeffs.len());
    for i in 0..head {
        out[i] = coeffs[i].clone();
    }
    // set → in
    for i in 0..n_set {
        let s = 1 + n_param + i;
        if s < coeffs.len() {
            out[in0 + i] = coeffs[s].clone();
        }
    }
    // locals → out_local
    for i in 0..n_div {
        let s = 1 + n_param + n_set + i;
        if s < coeffs.len() {
            out[out_l0 + i] = coeffs[s].clone();
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ConstraintKind;

    fn values(items: &[Int]) -> Vec<i64> {
        items
            .iter()
            .map(|value| value.0.to_i64().expect("small test integer"))
            .collect()
    }

    fn vector_values(items: &IntVec) -> Vec<Option<i64>> {
        (0..items.len())
            .map(|position| items.element(position).to_i64())
            .collect()
    }

    #[test]
    fn frozen_local_space_surface_uses_canonical_selectors() {
        Context::with(|ctx| {
            let parameter = ctx.id("p");
            let coordinate = ctx.id("x");
            let tuple = ctx.id("S");
            let local = LocalSpace::from(
                ctx.set_space(1, 2)
                    .set_dim_id(SpaceDim::Param, 0, parameter.clone())
                    .set_dim_id(SpaceDim::Set, 0, coordinate.clone()),
            )
            .set_tuple_id(SpaceTuple::Set, tuple.clone());
            assert!(local.ctx().same(&ctx));
            assert!(local.is_set());
            assert!(!local.is_params());
            assert_eq!(local.dim(LocalSpaceDim::Param), 1);
            assert_eq!(local.dim(LocalSpaceDim::Set), 2);
            assert_eq!(local.dim(LocalSpaceDim::Div), 0);
            assert_eq!(local.dim_id(LocalSpaceDim::Param, 0), Some(&parameter));
            assert_eq!(local.dim_id(LocalSpaceDim::Set, 0), Some(&coordinate));
            assert_eq!(local.dim_name(LocalSpaceDim::Set, 0), Some("x"));
            assert!(local.has_dim_id(LocalSpaceDim::Set, 0));
            assert!(local.has_dim_name(LocalSpaceDim::Set, 0));
            assert_eq!(local.find_dim_by_name(LocalSpaceDim::Set, "x"), Some(0));
            assert_eq!(local.space().tuple_id(SpaceTuple::Set), Some(&tuple));
            assert!(local.is_equal(&local.clone()));

            let renamed = local.clone().set_dim_name(LocalSpaceDim::Set, 1, "y");
            assert_eq!(renamed.dim_name(LocalSpaceDim::Set, 1), Some("y"));
            let added = local.clone().add_dims(LocalSpaceDim::Set, 1);
            assert_eq!(added.dim(LocalSpaceDim::Set), 3);
            let inserted = local.clone().insert_dims(LocalSpaceDim::Param, 1, 1);
            assert_eq!(inserted.dim(LocalSpaceDim::Param), 2);
            assert!(
                inserted
                    .drop_dims(LocalSpaceDim::Param, 1..2)
                    .is_equal(&local)
            );
            assert_eq!(
                local
                    .clone()
                    .add_dims(LocalSpaceDim::Div, 1)
                    .dim(LocalSpaceDim::Div),
                1
            );

            let moved = LocalSpace::from(ctx.map_space(1, 2, 1)).move_dims(
                LocalSpaceDim::Out,
                1,
                LocalSpaceDim::In,
                1,
                1,
            );
            assert_eq!(moved.dim(LocalSpaceDim::In), 1);
            assert_eq!(moved.dim(LocalSpaceDim::Out), 2);

            let map = LocalSpace::from(ctx.map_space(1, 2, 3));
            assert_eq!(map.clone().domain().dim(LocalSpaceDim::Set), 2);
            assert_eq!(map.clone().range().dim(LocalSpaceDim::Set), 3);
            assert!(map.clone().domain().from_domain().space().is_map());
            assert!(map.wrap().space().is_wrapping());

            let parameters = LocalSpace::from(ctx.params_space(2));
            assert!(parameters.is_params());
            let set = parameters.set_from_params();
            assert!(set.is_set());
            assert_eq!(set.dim(LocalSpaceDim::Set), 0);
        });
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

            let moved = LocalSpace::from(ctx.map_space(1, 2, 2))
                .add_division(1_i64, ctx.int_vec([0, 10, 20, 21, 30, 31]))
                .move_dims(LocalSpaceDim::Out, 1, LocalSpaceDim::In, 1, 1);
            assert_eq!(moved.space().dim(SpaceDim::In), Some(1));
            assert_eq!(moved.space().dim(SpaceDim::Out), Some(3));
            let coefficients = moved.division(0).expect("moved division").1;
            assert_eq!(
                vector_values(&coefficients),
                [Some(0), Some(10), Some(20), Some(30), Some(21), Some(31)]
            );

            let mut dropped = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(1_i64, ctx.int_vec([0, 1]))
                .add_division(1_i64, ctx.int_vec([0, 0, 1]));
            dropped.drop_local_divs_mut(0, 1);
            assert_eq!(dropped.n_div(), 1);
            let coefficients = dropped.division(0).expect("remaining division").1;
            assert_eq!(vector_values(&coefficients), [Some(0), Some(0)]);

            let mut dropped = LocalSpace::from(ctx.set_space(0, 1))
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
            let original = LocalSpace::from(source).add_division(1_i64, ctx.int_vec([0, 2, 3, 4]));
            let aligned = original.clone().align_params(&model);
            let coefficients = aligned.division(0).expect("aligned division").1;
            assert_eq!(
                vector_values(&coefficients),
                [Some(0), Some(3), Some(2), Some(0), Some(4)]
            );
            assert_eq!(original.dim(LocalSpaceDim::Param), 2);
            let projected = aligned.project_out_all_params();
            assert_eq!(projected.dim(LocalSpaceDim::Param), 0);
            assert_eq!(
                vector_values(&projected.division(0).expect("projected division").1),
                [Some(0), Some(4)]
            );
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let anonymous = LocalSpace::from(ctx.set_space(1, 0));
                    let _ = anonymous.clone().align_params(anonymous.space());
                }))
                .is_err()
            );

            let params = LocalSpace::from(ctx.params_space(2)).set_from_params();
            assert!(params.is_set());
            assert_eq!(params.dim(LocalSpaceDim::Set), 0);
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = LocalSpace::from(ctx.set_space(0, 0)).set_from_params();
                }))
                .is_err()
            );
        });
    }

    #[test]
    fn div_extraction_drops_only_explicitly_unknown_siblings() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1))
                .add_unknown()
                .add_division(2_i64, ctx.int_vec([0, 0, 1]))
                .add_division(3_i64, ctx.int_vec([1, 1, 0, 0]));

            assert!(!local.div_is_known(1));
            assert!(local.div_is_known(2));

            let extracted = local.div(2);
            assert_eq!(extracted.local_space().n_div(), 2);
            assert!(extracted.local_space().divs_known());
            assert_eq!(
                vector_values(&extracted.coefficients().expect("finite affine")),
                [Some(1), Some(1), Some(0), Some(0)]
            );
        });
    }

    #[test]
    fn zero_count_surgery_matches_c_validation_and_metadata_rules() {
        Context::with(|ctx| {
            let anonymous = LocalSpace::from(ctx.set_space(0, 1)).add_unknown();
            assert!(
                anonymous
                    .clone()
                    .insert_dims(LocalSpaceDim::Set, usize::MAX, 0)
                    .plain_is_equal(&anonymous)
            );
            assert!(
                anonymous
                    .clone()
                    .drop_dims(LocalSpaceDim::Set, usize::MAX..usize::MAX)
                    .plain_is_equal(&anonymous)
            );
            assert!(
                anonymous
                    .clone()
                    .insert_dims(LocalSpaceDim::Div, usize::MAX, 0)
                    .plain_is_equal(&anonymous)
            );
            assert!(
                anonymous
                    .clone()
                    .drop_dims(LocalSpaceDim::Div, usize::MAX..usize::MAX)
                    .plain_is_equal(&anonymous)
            );
            assert!(
                anonymous
                    .clone()
                    .move_dims(
                        LocalSpaceDim::Div,
                        usize::MAX,
                        LocalSpaceDim::Set,
                        usize::MAX,
                        0,
                    )
                    .plain_is_equal(&anonymous)
            );

            let named =
                LocalSpace::from(ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "named"));
            let inserted = named.clone().insert_dims(LocalSpaceDim::Set, 1, 0);
            assert_eq!(inserted.space().tuple_name(SpaceTuple::Set), None);
            let moved_identity =
                named
                    .clone()
                    .move_dims(LocalSpaceDim::Set, 1, LocalSpaceDim::Set, 1, 0);
            assert_eq!(
                moved_identity.space().tuple_name(SpaceTuple::Set),
                Some("named")
            );
            for operation in [
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = named.clone().insert_dims(LocalSpaceDim::Set, usize::MAX, 0);
                })),
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = named
                        .clone()
                        .drop_dims(LocalSpaceDim::Set, usize::MAX..usize::MAX);
                })),
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = named.clone().move_dims(
                        LocalSpaceDim::Set,
                        usize::MAX,
                        LocalSpaceDim::Set,
                        usize::MAX,
                        0,
                    );
                })),
            ] {
                assert!(operation.is_err());
            }
        });
    }

    #[test]
    fn domain_and_range_drop_removed_tuple_coefficients_before_reshaping() {
        Context::with(|ctx| {
            let source = LocalSpace::from(ctx.map_space(1, 2, 3))
                .add_division(2_i64, ctx.int_vec([10, 11, 21, 22, 31, 32, 33]))
                .add_unknown()
                .add_division(5_i64, ctx.int_vec([40, 41, 51, 52, 61, 62, 63, 71, 0]));
            let source_matrix = source.div_matrix_i64();
            assert_eq!(source_matrix.1, 11);
            let shared_core = Rc::as_ptr(&source.0);

            let retained = source.clone();
            let domain = source.clone().domain();
            assert!(domain.is_set());
            assert_ne!(Rc::as_ptr(&domain.0), shared_core);
            assert_eq!(domain.space().dim(SpaceDim::Set), Some(2));
            assert_eq!(
                domain.div_matrix_i64(),
                (
                    3,
                    8,
                    vec![
                        vec![2, 10, 11, 21, 22, 0, 0, 0],
                        vec![0, 0, 0, 0, 0, 0, 0, 0],
                        vec![5, 40, 41, 51, 52, 71, 0, 0],
                    ],
                )
            );
            assert_eq!(domain.clone().div(0).denominator().to_i64(), Some(2));
            assert_eq!(domain.clone().div(2).denominator().to_i64(), Some(5));
            let domain_surgery = domain
                .clone()
                .insert_dims(LocalSpaceDim::Set, 1, 1)
                .drop_dims(LocalSpaceDim::Set, 1..2);
            assert!(domain.plain_is_equal(&domain_surgery));
            let domain_lift = domain.lifting();
            assert_eq!(domain_lift.n_equality(), 2);
            assert_eq!(domain_lift.n_inequality(), 4);

            let range = source.range();
            assert!(range.is_set());
            assert_eq!(range.space().dim(SpaceDim::Set), Some(3));
            assert_eq!(
                range.div_matrix_i64(),
                (
                    3,
                    9,
                    vec![
                        vec![2, 10, 11, 31, 32, 33, 0, 0, 0],
                        vec![0, 0, 0, 0, 0, 0, 0, 0, 0],
                        vec![5, 40, 41, 61, 62, 63, 71, 0, 0],
                    ],
                )
            );
            assert_eq!(range.clone().div(0).denominator().to_i64(), Some(2));
            assert_eq!(range.clone().div(2).denominator().to_i64(), Some(5));
            let range_lift = range.lifting();
            assert_eq!(range_lift.n_equality(), 3);
            assert_eq!(range_lift.n_inequality(), 4);

            assert_eq!(retained.div_matrix_i64(), source_matrix);
            assert!(retained.space().is_map());

            let nested = ctx.map_space(0, 1, 1);
            let flatten_source = LocalSpace::from(
                ctx.map_space(0, 2, 2)
                    .set_tuple_name(SpaceTuple::In, "Domain")
                    .set_tuple_name(SpaceTuple::Out, "Range")
                    .set_nested(SpaceTuple::In, nested.clone())
                    .set_nested(SpaceTuple::Out, nested),
            )
            .add_division(2_i64, ctx.int_vec([1, 3, 5, 7, 9]));
            let flatten_matrix = flatten_source.div_matrix_i64();
            let flat_domain = flatten_source.clone().flatten_domain();
            assert!(flat_domain.space().tuple_id(SpaceTuple::In).is_none());
            assert!(flat_domain.space().nested(SpaceTuple::In).is_none());
            assert_eq!(
                flat_domain.space().tuple_name(SpaceTuple::Out),
                Some("Range")
            );
            assert!(flat_domain.space().nested(SpaceTuple::Out).is_some());
            assert_eq!(flat_domain.div_matrix_i64(), flatten_matrix);
            let flat_range = flatten_source.flatten_range();
            assert_eq!(
                flat_range.space().tuple_name(SpaceTuple::In),
                Some("Domain")
            );
            assert!(flat_range.space().nested(SpaceTuple::In).is_some());
            assert!(flat_range.space().tuple_id(SpaceTuple::Out).is_none());
            assert!(flat_range.space().nested(SpaceTuple::Out).is_none());
            assert_eq!(flat_range.div_matrix_i64(), flatten_matrix);

            let unique = LocalSpace::from(ctx.map_space(0, 1, 1))
                .add_division(2_i64, ctx.int_vec([1, 3, 5]));
            let unique_core = Rc::as_ptr(&unique.0);
            let unique = unique.domain();
            assert_eq!(Rc::as_ptr(&unique.0), unique_core);
            assert_eq!(unique.div_matrix_i64(), (1, 4, vec![vec![2, 1, 3, 0]]));

            let set =
                LocalSpace::from(ctx.set_space(0, 1)).add_division(2_i64, ctx.int_vec([1, 3]));
            let retained_set = set.clone();
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = set.domain();
                }))
                .is_err()
            );
            assert!(retained_set.is_set());
            assert_eq!(
                retained_set.div_matrix_i64(),
                (1, 4, vec![vec![2, 1, 3, 0]])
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
            let mut local = LocalSpace::from(source)
                .add_division(1_i64, ctx.int_vec([0, 10, 20, 30, 40]))
                .add_unknown();

            reset_int_clones();
            local.insert_dims_mut(SpaceDim::Param, 2, 1);
            local.drop_dims_mut(SpaceDim::Param, 2, 1);
            local.move_dims_mut(SpaceDim::Param, 2, SpaceDim::Set, 0, 1);
            local.move_dims_mut(SpaceDim::Set, 0, SpaceDim::Param, 2, 1);
            local.align_params_to_mut(&model);
            assert_eq!(int_clones(), 0);
            assert!(local.div_is_known(0));
            assert!(!local.div_is_known(1));

            let coefficients = local.division(0).expect("known division").1;
            assert_eq!(
                vector_values(&coefficients),
                [Some(0), Some(20), Some(10), Some(30), Some(40), Some(0)]
            );
        });
    }

    #[test]
    fn div_extracts_known_after_dropping_unknowns() {
        Context::with(|ctx| {
            let ls = LocalSpace::from(ctx.set_space(0, 1))
                .add_unknown()
                .add_division(2_i64, ctx.int_vec([1, 3, 0]))
                .add_unknown();
            // known div at position 1 originally
            assert!(ls.div_is_known(1));
            let aff = ls.div(1);
            assert!(!aff.is_nan());
            assert_eq!(aff.denominator().to_i64(), Some(2));
            // lifting zero-div
            let lift0 = LocalSpace::from(ctx.set_space(0, 2)).lifting();
            assert!(lift0.space().is_map());
        });
    }

    #[test]
    fn insert_divs_before_middle_end_preserve_row_dependencies() {
        Context::with(|ctx| {
            // Two known divs with cross-local dependency:
            // d0 = floor((1 + 3*x)/2)
            // d1 = floor((5 + 7*x + 11*d0)/3)
            let ls = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_division(3_i64, ctx.int_vec([5, 7, 11]));
            assert_eq!(ls.n_div(), 2);
            let row0 = division_row_i64(&ls, 0);
            let row1 = division_row_i64(&ls, 1);
            // before
            let before = ls.clone().insert_dims(LocalSpaceDim::Div, 0, 1);
            assert_eq!(before.n_div(), 3);
            assert!(!before.div_is_known(0));
            assert_eq!(division_row_i64(&before, 1), pad_local_zero_at(&row0, 0));
            // d1's local coeff for d0 shifts by +1 slot after leading insert
            assert_eq!(division_row_i64(&before, 2), pad_local_zero_at(&row1, 0));
            // middle
            let mid = ls.clone().insert_dims(LocalSpaceDim::Div, 1, 1);
            assert_eq!(mid.n_div(), 3);
            assert!(mid.div_is_known(0));
            assert!(!mid.div_is_known(1));
            assert!(mid.div_is_known(2));
            assert_eq!(division_row_i64(&mid, 0), pad_local_zero_at(&row0, 1));
            // original d1 moves to index 2; its dependency on d0 stays at local0, new local1 is 0
            assert_eq!(division_row_i64(&mid, 2), pad_local_zero_at(&row1, 1));
            // end
            let end = ls.clone().insert_dims(LocalSpaceDim::Div, 2, 1);
            assert_eq!(end.n_div(), 3);
            assert!(!end.div_is_known(2));
            assert_eq!(division_row_i64(&end, 0), pad_local_zero_at(&row0, 2));
            assert_eq!(division_row_i64(&end, 1), pad_local_zero_at(&row1, 2));
            // COW
            assert_eq!(ls.n_div(), 2);
            assert_eq!(division_row_i64(&ls, 0), row0);
            assert_eq!(division_row_i64(&ls, 1), row1);
        });
    }

    fn division_row_i64(ls: &LocalSpace<'_>, pos: usize) -> Vec<i64> {
        ls.0.divisions
            .row(pos)
            .iter()
            .map(|v| v.0.to_i64().expect("small"))
            .collect()
    }

    /// Insert a zero local-coefficient at local index `at` (0-based among locals).
    fn pad_local_zero_at(row: &[i64], at: usize) -> Vec<i64> {
        // row = [den, cst, set..., locals...]
        // non-local width = 2 + n_set = 3 for set(0,1)
        let non_local = 3usize;
        assert!(row.len() >= non_local);
        let mut out = row[..non_local].to_vec();
        let mut locals = row[non_local..].to_vec();
        assert!(at <= locals.len());
        locals.insert(at, 0);
        out.extend(locals);
        out
    }

    #[test]
    fn intersect_merges_division_tables_on_equal_spaces() {
        Context::with(|ctx| {
            let a = LocalSpace::from(ctx.set_space(0, 1)).add_division(2_i64, ctx.int_vec([1, 3]));
            let b = LocalSpace::from(ctx.set_space(0, 1)).add_unknown();
            let i = a.clone().intersect(b.clone());
            assert!(i.n_div() >= 2);
            assert!(a.space() == i.space());
        });
    }

    #[test]
    fn lifting_adds_floor_constraints_for_known_divs() {
        Context::with(|ctx| {
            let ls = LocalSpace::from(ctx.set_space(0, 1)).add_division(2_i64, ctx.int_vec([1, 3]));
            let lift = ls.lifting();
            assert!(lift.space().is_map());
            assert_eq!(lift.n_equality(), 1);
            assert_eq!(lift.n_inequality(), 2);
            // multi-div with dependency
            let multi = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_division(3_i64, ctx.int_vec([5, 7, 11]))
                .lifting();
            assert_eq!(multi.n_equality(), 1);
            assert_eq!(multi.n_inequality(), 4);
            let rows: Vec<(char, Vec<i64>)> = multi
                .constraints()
                .into_iter()
                .map(|c| {
                    let kind = match c.kind() {
                        ConstraintKind::Equality => 'E',
                        ConstraintKind::Inequality => 'I',
                    };
                    let coeffs = c
                        .coefficients()
                        .into_values()
                        .into_iter()
                        .map(|v| v.0.to_i64().unwrap())
                        .collect();
                    (kind, coeffs)
                })
                .collect();
            assert_eq!(
                rows,
                vec![
                    ('E', vec![0, -1, 1, 0, 0]),
                    ('I', vec![1, 3, 0, -2, 0]),
                    ('I', vec![0, -3, 0, 2, 0]),
                    ('I', vec![5, 7, 0, 11, -3]),
                    ('I', vec![-3, -7, 0, -11, 3]),
                ]
            );
            let zero = LocalSpace::from(ctx.set_space(0, 2)).lifting();
            assert_eq!(zero.n_inequality(), 0);
            assert_eq!(zero.n_equality(), 2);
        });
    }
}
