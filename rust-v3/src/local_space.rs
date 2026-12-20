use crate::aff::{Aff, Constraint};
use crate::int::Int;
use crate::math::seq;
use crate::relation::BasicMap;
use crate::space::{MapSpace, Reordering, SetSpace};
use crate::storage::{CoeffCategory, DenseRows, IntVec, RowLayout};
use crate::{
    Context, Id, IntoIdArg, IntoName, IntoVal, IslError, IslResult, Space, SpaceDim, SpaceTuple,
    Val,
};
use core::cmp::Ordering;
use core::fmt;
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
struct LocalSpaceInner {
    space: Space,
    divisions: DenseRows,
}

/// A runtime space together with ordered local integer-division definitions.
#[derive(Clone)]
pub struct LocalSpace(Rc<LocalSpaceInner>);

impl From<SetSpace> for LocalSpace {
    fn from(space: SetSpace) -> Self {
        space.into_space().into()
    }
}

impl From<MapSpace> for LocalSpace {
    fn from(space: MapSpace) -> Self {
        space.into_space().into()
    }
}

impl From<Space> for LocalSpace {
    fn from(space: Space) -> Self {
        let columns = 2 + space.total_dim();
        Self::from_parts(space, DenseRows::empty(columns))
    }
}

impl LocalSpace {
    pub(crate) fn from_parts(space: Space, divisions: DenseRows) -> Self {
        assert_eq!(
            divisions.columns(),
            2 + space.total_dim() + divisions.rows()
        );
        Self(crate::cow::new(LocalSpaceInner { space, divisions }))
    }

    pub(crate) fn into_parts(self) -> (Space, DenseRows) {
        let LocalSpaceInner { space, divisions } = Rc::unwrap_or_clone(self.0);
        (space, divisions)
    }

    pub(crate) fn reset_equal_dim_space(&mut self, space: Space) {
        crate::cow::make_mut(&mut self.0).space = space;
    }

    pub(crate) fn divisions(&self) -> &DenseRows {
        &self.0.divisions
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space {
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

    /// Whether the local division lacks an explicit definition of its own.
    /// A division with an explicit definition may still depend on unknown divisions.
    ///
    /// # Panics
    ///
    /// Panics if `position` is outside the local-division list.
    #[must_use]
    #[track_caller]
    pub fn div_is_marked_unknown(&self, position: usize) -> bool {
        assert!(position < self.n_div(), "div position out of bounds");
        self.0.divisions.row(position)[0].is_zero()
    }

    /// Whether this division and all of its transitive dependencies are known.
    ///
    /// # Panics
    ///
    /// Panics if `position` is outside the local-division list.
    #[must_use]
    #[track_caller]
    pub fn div_is_known(&self, position: usize) -> bool {
        assert!(position < self.n_div(), "div position out of bounds");
        let local_start = self.0.divisions.columns() - self.n_div();

        // Division rows only depend on earlier divisions. Traverse the dependency
        // closure in reverse order so each needed row is visited at most once.
        let mut required = vec![false; position + 1];
        required[position] = true;
        for i in (0..=position).rev() {
            if !required[i] {
                continue;
            }
            if self.div_is_marked_unknown(i) {
                return false;
            }
            let row = self.0.divisions.row(i);
            debug_assert!(row[local_start + i..].iter().all(Int::is_zero));
            for (needed, coefficient) in required[..i]
                .iter_mut()
                .zip(&row[local_start..local_start + i])
            {
                *needed |= !coefficient.is_zero();
            }
        }
        true
    }

    #[must_use]
    pub fn divs_known(&self) -> bool {
        (0..self.n_div()).all(|position| !self.div_is_marked_unknown(position))
    }

    #[must_use]
    pub fn add_unknown(mut self) -> Self {
        self.ctx().record_op();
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
        denominator: impl IntoVal,
        coefficients: impl std::borrow::Borrow<IntVec>,
    ) -> Self {
        let coefficients = coefficients.borrow().clone();
        self.ctx().assert_same(coefficients.ctx());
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
        self.ctx().record_op();

        let mut values = coefficients.into_values();
        let mut denominator = numerator.clone();
        if denominator < 0 {
            seq::neg(&mut values);
            denominator.neg_assign();
        }
        let divisor = seq::gcd_with(&denominator, &values[1..]);
        if divisor != 1 {
            seq::scale_down(std::slice::from_mut(&mut denominator), &divisor);
            seq::fdiv_q(&mut values[..1], &divisor);
            seq::scale_down(&mut values[1..], &divisor);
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

    /// Return the stored definition when the division is not marked unknown.
    /// This definition may reference other divisions whose definitions are unknown.
    ///
    /// # Panics
    ///
    /// Panics if `position` is outside the local-division list.
    #[must_use]
    #[track_caller]
    pub fn division(&self, position: usize) -> Option<(Val, IntVec)> {
        let row = self.0.divisions.row(position);
        if row[0].is_zero() {
            return None;
        }
        let own_coefficient = self.layout().range(CoeffCategory::Local, 1).start + position;
        let mut coefficients = row[1..].to_vec();
        coefficients.remove(own_coefficient);
        Some((
            Val::from_integer(self.ctx(), row[0].clone()),
            IntVec::from_ints(self.ctx(), coefficients),
        ))
    }

    #[must_use]
    pub(crate) fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.space() == other.space() && self.0.divisions == other.0.divisions)
    }

    /// Whether both local spaces have known, identical division expressions.
    /// Returns false if either has any unknown divisions, even for the same handle.
    #[must_use]
    pub fn is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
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
    ///
    /// # Panics
    ///
    /// Panics if the spaces belong to different contexts or have unnamed parameters.
    #[must_use]
    #[track_caller]
    pub fn align_params(mut self, model: &Space) -> Self {
        self.ctx().assert_same(model.ctx());
        assert!(
            self.space().has_named_params() && model.has_named_params(),
            "align_params requires named parameters on both spaces"
        );
        self.align_params_to_mut(model);
        self
    }

    /// # Panics
    ///
    /// Panics if the dimension category is invalid for this local space.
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
    /// Compare local division tables in the same space using C isl's ordering.
    ///
    /// # Panics
    ///
    /// Panics if the operands have different contexts or spaces.
    #[must_use]
    pub fn cmp_divisions(&self, other: &Self) -> Ordering {
        self.ctx().assert_same(other.ctx());
        assert_eq!(
            self.space(),
            other.space(),
            "local spaces have different spaces"
        );
        local_cmp(self.divisions(), other.divisions())
    }

    /// Whether any explicit local variable depends on the specified dimensions.
    ///
    /// # Panics
    ///
    /// Panics if the dimension category or range is invalid.
    #[must_use]
    pub fn involves_dims(&self, dimension: LocalSpaceDim, first: usize, count: usize) -> bool {
        let dim = self.dim(dimension);
        assert!(
            first <= dim && count <= dim - first,
            "dimension range out of bounds"
        );
        let offset = match dimension.to_space_dim() {
            Some(dimension) => coefficient_column(self.space(), dimension, first, self.n_div()) - 1,
            None => self.space().total_dim() + first,
        };
        local_involves_vars(self.divisions(), offset, count)
    }

    /// Append the values of the explicit local divisions to a homogeneous point.
    ///
    /// # Errors
    ///
    /// Returns an error for unknown divisions, a malformed point, or context cancellation.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_extend_point_vec(&self, v: IntVec) -> IslResult<IntVec> {
        self.ctx().assert_same(v.ctx());
        self.ctx().check_tick()?;
        let values = local_extend_point_vec(self.divisions(), v.into_values())?;
        Ok(IntVec::from_ints(self.ctx(), values))
    }

    fn dimension_is_named_or_nested(&self, dimension: LocalSpaceDim) -> bool {
        dimension
            .to_space_dim()
            .is_some_and(|dimension| self.space().is_named_or_nested(dimension))
    }

    /// # Panics
    ///
    /// Panics if a local division position is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn dim_id(&self, dimension: LocalSpaceDim, position: usize) -> Option<&Id> {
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

    /// # Panics
    ///
    /// Panics for local divisions, an invalid dimension category or position, or an
    /// identifier from another context.
    #[must_use]
    #[track_caller]
    pub fn set_dim_id<'name>(
        self,
        dimension: LocalSpaceDim,
        position: usize,
        id: impl IntoIdArg<'name>,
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
    pub fn set_tuple_id<'name>(self, tuple: SpaceTuple, id: impl IntoIdArg<'name>) -> Self {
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

    /// # Panics
    ///
    /// Panics for an invalid dimension category, an insertion point outside the
    /// dimension being edited, or an overflowing dimension layout.
    #[must_use]
    #[track_caller]
    pub fn insert_dims(self, dimension: LocalSpaceDim, position: usize, count: usize) -> Self {
        let size = self.dim(dimension);
        if count == 0 && !self.dimension_is_named_or_nested(dimension) {
            return self;
        }
        assert!(position <= size, "dimension position out of bounds");
        match dimension {
            LocalSpaceDim::Div => {
                self.ctx().record_op();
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

    /// # Panics
    ///
    /// Panics for an invalid dimension category, an overflowing or reversed range,
    /// or an out-of-bounds range when the operation edits the space.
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
                self.ctx().record_op();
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
        self.ctx().record_op();
        self.drop_local_divs_mut(position, 1);
        self
    }

    /// Extract the affine expression of a known local division (C `isl_local_space_get_div`).
    ///
    /// # Panics
    ///
    /// Panics if the local space is not set-shaped, the position is out of bounds,
    /// or the division has no complete explicit representation.
    #[must_use]
    #[track_caller]
    pub fn div(&self, position: usize) -> Aff {
        assert!(position < self.n_div(), "div position out of bounds");
        assert!(self.div_is_known(position), "expression of div unknown");
        assert!(self.is_set(), "cannot represent divs of map spaces");
        let mut ls = self.clone();
        // C drops only explicitly unknown divisions, in reverse order.
        // The target is independent of all such divisions by the check above.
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
        let den = Val::from_integer(ls.ctx(), row[0].clone());
        let coeffs = IntVec::from_ints(ls.ctx(), row[1..].to_vec());
        Aff::from_coefficients(ls, den, coeffs)
    }

    /// Construct the lifting relation for a set local space (C `isl_local_space_lifting`).
    ///
    /// C pipeline: `reverse(domain_map(unwrap(lift(from_local_space(ls)))))`.
    /// The resulting map is `D -> [D -> local]` with:
    /// - equalities `in_i = out_i` for each original set dimension
    /// - floor inequalities for each explicitly defined division, with original set vars on the
    ///   domain and local vars on the trailing range block (zeros on the range copy of `D`)
    ///
    /// # Panics
    ///
    /// Requires a proper set with a tuple to construct the lifted map.
    #[must_use]
    #[track_caller]
    pub fn lifting(self) -> BasicMap {
        assert!(
            self.space().is_proper_set(),
            "lifting requires a proper set space"
        );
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

        // Floor inequalities from explicit div rows, including definitions that
        // depend on unknown divisions, remapped set→in and local→out_local.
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

    /// # Panics
    ///
    /// Panics unless this is a map local space.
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

    /// # Panics
    ///
    /// Panics unless this is a map local space.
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

    /// # Panics
    ///
    /// Panics unless this is a set local space.
    #[must_use]
    #[track_caller]
    pub fn from_domain(self) -> Self {
        assert!(self.is_set(), "from_domain requires set local space");
        let mut this = self;
        let space = this.space().clone().into_domain_map_raw();
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    /// # Panics
    ///
    /// Panics unless this is a parameter-only local space.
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

    /// # Panics
    ///
    /// Panics unless this is a map local space.
    #[must_use]
    #[track_caller]
    pub fn wrap(self) -> Self {
        assert!(self.space().is_map(), "wrap requires map local space");
        let mut this = self;
        let space = this.space().clone().wrap();
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    #[must_use]
    #[track_caller]
    pub fn flatten_domain(self) -> Self {
        let mut this = self;
        if let Ok(space) = MapSpace::try_from_space(this.space().clone()) {
            crate::cow::make_mut(&mut this.0).space = space.flatten_domain().into_space();
        }
        this
    }

    #[must_use]
    #[track_caller]
    pub fn flatten_range(self) -> Self {
        let mut this = self;
        let space = MapSpace::try_from_space(this.space().clone())
            .map(|map| map.flatten_range().into_space())
            .or_else(|space| SetSpace::try_from_space(space).map(|set| set.flatten().into_space()));
        let Ok(space) = space else {
            return this;
        };
        crate::cow::make_mut(&mut this.0).space = space;
        this
    }

    /// # Panics
    ///
    /// Panics if the local spaces belong to different contexts or have different spaces.
    #[must_use]
    #[track_caller]
    pub fn intersect(self, other: impl std::borrow::Borrow<Self>) -> Self {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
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
        if self.is_equal(&other) {
            return self;
        }
        self.ctx().record_op();
        let (divisions, _, _) = merge_divisions(&self.0.divisions, &other.0.divisions);
        let mut this = self;
        crate::cow::make_mut(&mut this.0).divisions = divisions;
        this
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
    /// # Panics
    ///
    /// Panics for invalid dimension categories or positions, or if the source range
    /// overflows or extends past the source dimensions. Local divisions cannot be
    /// moved, and positions must match when the source and destination categories match.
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
        let source_size = self.dim(source);
        let destination_size = self.dim(destination);
        if count == 0
            && !self.dimension_is_named_or_nested(source)
            && !self.dimension_is_named_or_nested(destination)
        {
            return self;
        }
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
                    .map(|v| v.to_i64().expect("div entry fits i64"))
                    .collect()
            })
            .collect();
        (rows, cols, data)
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &Space) -> Reordering {
        self.ctx().assert_same(model.ctx());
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

pub(crate) fn local_cmp(left: &DenseRows, right: &DenseRows) -> Ordering {
    left.rows().cmp(&right.rows()).then_with(|| {
        for i in 0..left.rows() {
            let left = left.row(i);
            let right = right.row(i);
            match (left[0].is_zero(), right[0].is_zero()) {
                (true, true) => continue,
                (true, false) => return Ordering::Greater,
                (false, true) => return Ordering::Less,
                (false, false) => {}
            }
            let order = seq::last_non_zero(&left[1..])
                .cmp(&seq::last_non_zero(&right[1..]))
                .then_with(|| seq::cmp(left, right));
            if order != Ordering::Equal {
                return order;
            }
        }
        Ordering::Equal
    })
}

pub(crate) fn local_involves_vars(div: &DenseRows, first: usize, n: usize) -> bool {
    let base = div.columns() - 2 - div.rows();
    let first_div = if first >= base { first - base + 1 } else { 0 };
    (first_div..div.rows()).any(|i| {
        let row = div.row(i);
        !row[0].is_zero() && seq::any_non_zero(&row[2 + first..2 + first + n])
    })
}

pub(crate) fn local_extend_point_vec(div: &DenseRows, v: Vec<Int>) -> IslResult<Vec<Int>> {
    local_extend_point_vec_with_tick(div, v, &mut || Ok(()))
}

pub(crate) fn local_extend_point_vec_with_tick(
    div: &DenseRows,
    mut v: Vec<Int>,
    tick: &mut crate::math::Tick<'_>,
) -> IslResult<Vec<Int>> {
    if v.len() != div.columns() - 1 - div.rows() {
        return Err(IslError::Invalid("incorrect size".into()));
    }
    for i in 0..div.rows() {
        tick()?;
        if div.row(i)[0].is_zero() {
            return Err(IslError::Invalid("unknown local variables".into()));
        }
    }
    if div.rows() > 0 && v[0] != 1 {
        return Err(IslError::Invalid("expecting integer point".into()));
    }
    for i in 0..div.rows() {
        tick()?;
        let row = div.row(i);
        let mut numerator = Int::zero();
        for (coefficient, value) in row[1..].iter().zip(&v) {
            tick()?;
            numerator.addmul(coefficient, value);
        }
        v.push(numerator.div_floor(&row[0]));
    }
    Ok(v)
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
                let ordering = left.cmp(right);
                (ordering != Ordering::Equal).then_some(ordering)
            })
            .unwrap_or(Ordering::Equal)
    })
}

/// Merge two division tables, returning both mappings from old to merged division positions.
/// Each mapping is strictly increasing, even when a division is shared between the inputs.
pub(crate) fn merge_divisions(
    left: &DenseRows,
    right: &DenseRows,
) -> (DenseRows, Vec<usize>, Vec<usize>) {
    merge_divisions_with_tick(left, right, &mut || Ok(())).expect("uninterrupted division merge")
}

pub(crate) fn merge_divisions_with_tick(
    left: &DenseRows,
    right: &DenseRows,
    tick: &mut crate::math::Tick<'_>,
) -> IslResult<(DenseRows, Vec<usize>, Vec<usize>)> {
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
    // isl_merge_divs allocates one extra scratch row for the second candidate.
    // Its cmp_row therefore sees n_col - n_row = non_local - 1, while the
    // actual coefficient expansion starts at non_local.
    let comparison_offset = non_local
        .checked_sub(1)
        .expect("local division matrix is missing a denominator");
    let mut left_expansion = vec![usize::MAX; left_count];
    let mut right_expansion = vec![usize::MAX; right_count];
    let mut rows = Vec::with_capacity(capacity);
    let (mut left_position, mut right_position) = (0, 0);

    while left_position < left_count && right_position < right_count {
        tick()?;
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
    for (table, count, start, expansion) in [
        (left, left_count, left_position, &mut left_expansion),
        (right, right_count, right_position, &mut right_expansion),
    ] {
        for position in start..count {
            tick()?;
            let row = expand_division_row(table, position, expansion, non_local, result_columns);
            expansion[position] = rows.len();
            rows.push(row);
        }
    }

    let final_columns = non_local
        .checked_add(rows.len())
        .expect("local division matrix width overflow");
    let mut result = DenseRows::empty(final_columns);
    for mut row in rows {
        tick()?;
        row.truncate(final_columns);
        result.push(row);
    }
    Ok((result, left_expansion, right_expansion))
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

pub(crate) fn layout_for_space(space: &Space, n_local: usize) -> RowLayout {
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
    space: &Space,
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

impl fmt::Debug for LocalSpace {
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
fn floor_div_coeffs_on_set(ls: &LocalSpace, div: usize) -> (Vec<Int>, Vec<Int>) {
    let row = ls.0.divisions.row(div);
    let m = row[0].clone();
    assert!(m != 0, "known division denominator must be nonzero");
    let width = ls.layout().constraint_width();
    let local_pos = ls.layout().range(CoeffCategory::Local, 1).start + div;

    // upper: copy f (row[1..]) and set local coeff to -m
    let mut upper = vec![Int::zero(); width];
    let coefficients = &row[1..];
    let copied = width.min(coefficients.len());
    upper[..copied].clone_from_slice(&coefficients[..copied]);
    if local_pos < upper.len() {
        upper[local_pos] = -&m;
    }

    // lower: negate f, local = +m, const += m - 1
    let mut lower = vec![Int::zero(); width];
    for i in 0..width.min(row.len().saturating_sub(1)) {
        let mut v = row[1 + i].clone();
        v.neg_assign();
        lower[i] = v;
    }
    if local_pos < lower.len() {
        lower[local_pos] = m.clone();
    }
    lower[0] += &m;
    lower[0] -= &Int::one();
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
    out[..head].clone_from_slice(&coeffs[..head]);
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
    use crate::test_support::assert_panics;

    #[test]
    fn extend_point_validates_dimensions_integrality_and_context() {
        let ctx = Context::new();
        let other = Context::new();
        let base = LocalSpace::from(ctx.set_space(0, 1));
        let fractional = ctx.int_vec(vec![2, 1]);
        assert_eq!(
            base.try_extend_point_vec(fractional.clone()).unwrap().len(),
            2
        );
        let with_div = base.clone().add_division(2, ctx.int_vec(vec![0, 1]));
        assert!(matches!(
            with_div.try_extend_point_vec(fractional),
            Err(IslError::Invalid(_))
        ));
        assert!(matches!(
            base.clone()
                .add_unknown()
                .try_extend_point_vec(ctx.int_vec(vec![1, 4])),
            Err(IslError::Invalid(_))
        ));
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                base.try_extend_point_vec(other.int_vec(vec![1, 4]))
            }))
            .is_err()
        );
    }

    fn values(items: &[Int]) -> Vec<i64> {
        items
            .iter()
            .map(|value| value.to_i64().expect("small test integer"))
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
                    .set_dim_id(crate::SetDim::Param, 0, parameter.clone())
                    .set_dim_id(crate::SetDim::Set, 0, coordinate.clone()),
            )
            .set_tuple_id(SpaceTuple::Set, tuple.clone());
            assert!(local.ctx().same_context(&ctx));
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
            assert!(local.is_equal(local.clone()));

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
        assert_panics(|| {
            move_coefficients(&mut coefficients.clone(), 2, 1, 2);
        });

        assert_eq!(Int::from(6).gcd(&Int::from(4)), 2);
        assert_eq!(Int::from(5).div_floor(&Int::from(2)), 2);
        assert_eq!(Int::from(-5).div_floor(&Int::from(2)), -3);
        assert_eq!(Int::from(-6).div_floor(&Int::from(2)), -3);

        Context::with(|ctx| {
            let map = ctx.map_space(1, 2, 3).into_space();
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
                .into_space()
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
            assert_panics(|| {
                let anonymous = LocalSpace::from(ctx.set_space(1, 0));
                let _ = anonymous.clone().align_params(anonymous.space());
            });

            let params = LocalSpace::from(ctx.params_space(2)).set_from_params();
            assert!(params.is_set());
            assert_eq!(params.dim(LocalSpaceDim::Set), 0);
            assert_panics(|| {
                let _ = LocalSpace::from(ctx.set_space(0, 0)).set_from_params();
            });
        });
    }

    #[test]
    fn semantic_equality_requires_all_divisions_known() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let unknown = local.clone().add_unknown();
            let same_unknown = local.clone().add_unknown();
            let unknown_chain = unknown.clone().add_division(3_i64, ctx.int_vec([0, 0, 1]));
            let known = local.clone().add_division(2_i64, ctx.int_vec([0, 1]));
            let same_known = local.clone().add_division(2_i64, ctx.int_vec([0, 1]));
            let different_known = local.add_division(3_i64, ctx.int_vec([1, 1]));

            assert!(unknown.plain_is_equal(&same_unknown));
            assert!(!unknown.is_equal(&unknown));
            assert!(!unknown.is_equal(unknown.clone()));
            assert!(!unknown.is_equal(&same_unknown));
            assert!(!unknown_chain.is_equal(&unknown_chain));
            assert!(!unknown.is_equal(&known));
            assert!(!known.is_equal(&unknown));
            assert!(known.is_equal(&known));
            assert!(known.is_equal(&same_known));
            assert!(!known.is_equal(&different_known));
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

            let named = LocalSpace::from(ctx.set_space(0, 1).set_tuple_name("named"));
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
            assert_panics(|| named.clone().insert_dims(LocalSpaceDim::Set, usize::MAX, 0));
            assert_panics(|| {
                named
                    .clone()
                    .drop_dims(LocalSpaceDim::Set, usize::MAX..usize::MAX)
            });
            assert_panics(|| {
                named.clone().move_dims(
                    LocalSpaceDim::Set,
                    usize::MAX,
                    LocalSpaceDim::Set,
                    usize::MAX,
                    0,
                )
            });
        });
    }

    #[test]
    #[allow(clippy::too_many_lines)]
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
            assert_eq!(
                domain.clone().div(0).denominator().and_then(|v| v.to_i64()),
                Some(2)
            );
            assert_eq!(
                domain.clone().div(2).denominator().and_then(|v| v.to_i64()),
                Some(5)
            );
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
            assert_eq!(
                range.clone().div(0).denominator().and_then(|v| v.to_i64()),
                Some(2)
            );
            assert_eq!(
                range.clone().div(2).denominator().and_then(|v| v.to_i64()),
                Some(5)
            );
            let range_lift = range.lifting();
            assert_eq!(range_lift.n_equality(), 3);
            assert_eq!(range_lift.n_inequality(), 4);

            assert_eq!(retained.div_matrix_i64(), source_matrix);
            assert!(retained.space().is_map());

            let nested = ctx.map_space(0, 1, 1).into_space();
            let flatten_source = LocalSpace::from(
                ctx.map_space(0, 2, 2)
                    .into_space()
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
            assert_panics(|| {
                let _ = set.domain();
            });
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
                .into_space()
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
            assert_eq!(aff.denominator().and_then(|v| v.to_i64()), Some(2));
            // lifting zero-div
            let lift0 = LocalSpace::from(ctx.set_space(0, 2)).lifting();
            assert!(lift0.space().is_map());
        });
    }

    #[test]
    fn div_knownness_follows_transitive_dependencies() {
        Context::with(|ctx| {
            let ls = LocalSpace::from(ctx.set_space(0, 1))
                .add_unknown()
                .add_division(2_i64, ctx.int_vec([1, 3, 5]))
                .add_division(3_i64, ctx.int_vec([2, 4, 0, 7]))
                .add_division(5_i64, ctx.int_vec([3, 2, 0, 0, 0]))
                .add_division(7_i64, ctx.int_vec([4, 6, 0, 0, 0, 11]))
                .add_unknown();

            let known = (0..ls.n_div())
                .map(|i| ls.div_is_known(i))
                .collect::<Vec<_>>();
            assert_eq!(known, [false, false, false, true, true, false]);
            let marked_unknown = (0..ls.n_div())
                .map(|i| ls.div_is_marked_unknown(i))
                .collect::<Vec<_>>();
            assert_eq!(marked_unknown, [true, false, false, false, false, true]);
            assert!(!ls.divs_known());

            let (denominator, coefficients) = ls.division(1).expect("explicit row");
            assert_eq!(denominator.to_i64(), Some(2));
            assert_eq!(
                vector_values(&coefficients),
                [
                    Some(1),
                    Some(3),
                    Some(5),
                    Some(0),
                    Some(0),
                    Some(0),
                    Some(0)
                ]
            );
            for position in [0, 1, 2, 5] {
                assert!(
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ls.div(position)))
                        .is_err()
                );
            }

            // Extracting a complete expression removes only explicitly unknown rows.
            let aff = ls.div(4);
            assert_eq!(aff.local_space().n_div(), 4);
            assert_eq!(aff.denominator().and_then(|v| v.to_i64()), Some(7));
            assert_eq!(
                vector_values(&aff.coefficients().expect("finite affine")),
                [Some(4), Some(6), Some(0), Some(0), Some(11), Some(0)]
            );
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

    fn division_row_i64(ls: &LocalSpace, pos: usize) -> Vec<i64> {
        ls.0.divisions
            .row(pos)
            .iter()
            .map(|v| v.to_i64().expect("small"))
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
            assert_eq!(a.space(), i.space());
        });
    }

    #[test]
    fn intersect_preserves_independent_unknown_divisions() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2, ctx.int_vec([0, 1]))
                .add_unknown()
                .add_division(3, ctx.int_vec([0, 0, 0, 1]));
            let merged = local.clone().intersect(local);
            let (rows, columns, values) = merged.div_matrix_i64();
            assert_eq!((rows, columns), (5, 8));
            assert_eq!(
                values,
                [
                    vec![2, 0, 1, 0, 0, 0, 0, 0],
                    vec![0, 0, 0, 0, 0, 0, 0, 0],
                    vec![3, 0, 0, 0, 1, 0, 0, 0],
                    vec![0, 0, 0, 0, 0, 0, 0, 0],
                    vec![3, 0, 0, 0, 0, 0, 1, 0],
                ]
            );
        });
    }

    #[test]
    fn merge_divisions_returns_expansion_maps() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2, ctx.int_vec([0, 1]))
                .add_unknown()
                .add_division(3, ctx.int_vec([0, 0, 0, 1]));
            let (merged, left, right) = merge_divisions(&local.0.divisions, &local.0.divisions);
            assert_eq!(left, [0, 1, 2]);
            assert_eq!(right, [0, 3, 4]);
            assert_eq!(merged, local.clone().intersect(local).0.divisions);

            // The C comparison uses the scratch-row offset, so the unknown
            // precedes the known division involving the last regular variable.
            let left = LocalSpace::from(ctx.set_space(0, 1))
                .add_unknown()
                .add_division(3, ctx.int_vec([0, 0, 1]));
            let right = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2, ctx.int_vec([0, 1]))
                .add_division(3, ctx.int_vec([0, 0, 1]));
            let (merged, left_expansion, right_expansion) =
                merge_divisions(&left.0.divisions, &right.0.divisions);
            assert_eq!(left_expansion, [0, 2]);
            assert_eq!(right_expansion, [1, 3]);
            let intersection = left.intersect(right);
            assert_eq!(merged, intersection.0.divisions);
            assert_eq!(
                intersection.div_matrix_i64().2,
                [
                    vec![0, 0, 0, 0, 0, 0, 0],
                    vec![2, 0, 1, 0, 0, 0, 0],
                    vec![3, 0, 0, 1, 0, 0, 0],
                    vec![3, 0, 0, 0, 1, 0, 0],
                ]
            );

            let empty = DenseRows::empty(3);
            let (copy, left, right) = merge_divisions(&empty, &merged);
            assert_eq!(copy, merged);
            assert_eq!(left, Vec::<usize>::new());
            assert_eq!(right, [0, 1, 2, 3]);
            let (copy, left, right) = merge_divisions(&merged, &empty);
            assert_eq!(copy, merged);
            assert_eq!(left, [0, 1, 2, 3]);
            assert_eq!(right, Vec::<usize>::new());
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
                        .map(|v| v.to_i64().unwrap())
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
