use crate::aff::{Aff, Constraint};
use crate::relation::{BasicMap, BasicSet};
use crate::space::{MapSpace, Reordering, SetSpace};
use crate::storage::{CoeffCategory, DenseRows, Int, IntVec, RowLayout};
use crate::{Context, Id, IntoIdArg, IntoName, IntoVal, Space, SpaceDim, SpaceTuple, Val};
use core::fmt;
use std::ops::RangeBounds;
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
    pub fn from_space(space: Space<'id>) -> Self {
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
    pub fn is_equal(&self, other: &Self) -> bool {
        self.plain_is_equal(other)
    }

    #[must_use]
    pub fn is_params(&self) -> bool {
        self.space().is_params()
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
                let space = this.space().clone().set_dim_id(other.to_space_dim().unwrap(), position, id);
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
    pub fn set_tuple_id<'name>(
        self,
        tuple: SpaceTuple,
        id: impl IntoIdArg<'id, 'name>,
    ) -> Self {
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
                self.insert_dims(other.to_space_dim().unwrap(), pos, n)
            }
        }
    }

    #[must_use]
    #[track_caller]
    pub fn insert_dims_local(self, dimension: LocalSpaceDim, pos: usize, n: usize) -> Self {
        match dimension {
            LocalSpaceDim::Div => {
                assert!(pos <= self.n_div(), "div position out of bounds");
                if n == 0 {
                    return self;
                }
                // C: insert zero rows at `pos`, then zero columns at
                // `pos + 1 + isl_local_space_offset(div)`.
                // Division rows are `[den, cst, space…, locals…]`.
                // `range(Local, 1).start` indexes the coeff vector (after den);
                // matrix column is therefore `1 + local0 + pos`.
                self.ctx().checkpoint();
                let mut this = self;
                let local0 = this.layout().range(CoeffCategory::Local, 1).start;
                let col = 1 + local0 + pos;
                let inner = crate::cow::make_mut(&mut this.0);
                inner.divisions.insert_rows(pos, n);
                inner.divisions.insert_columns(col, n);
                this
            }
            other => self.insert_dims(other.to_space_dim().unwrap(), pos, n),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn drop_dims_local(self, dimension: LocalSpaceDim, range: impl RangeBounds<usize>) -> Self {
        match dimension {
            LocalSpaceDim::Div => {
                let n = self.n_div();
                let (start, end) = {
                    use std::ops::Bound;
                    let start = match range.start_bound() {
                        Bound::Included(&s) => s,
                        Bound::Excluded(&s) => s + 1,
                        Bound::Unbounded => 0,
                    };
                    let end = match range.end_bound() {
                        Bound::Included(&e) => e + 1,
                        Bound::Excluded(&e) => e,
                        Bound::Unbounded => n,
                    };
                    assert!(start <= end && end <= n);
                    (start, end)
                };
                let mut this = self;
                for pos in (start..end).rev() {
                    this = this.drop_div(pos);
                }
                this
            }
            other => {
                let n = self.dim(other);
                use std::ops::Bound;
                let start = match range.start_bound() {
                    Bound::Included(&s) => s,
                    Bound::Excluded(&s) => s + 1,
                    Bound::Unbounded => 0,
                };
                let end = match range.end_bound() {
                    Bound::Included(&e) => e + 1,
                    Bound::Excluded(&e) => e,
                    Bound::Unbounded => n,
                };
                self.drop_dims(other.to_space_dim().unwrap(), start, end - start)
            }
        }
    }

    fn drop_div(mut self, position: usize) -> Self {
        assert!(position < self.n_div(), "div position out of bounds");
        // Drop div row and its coefficient column via DenseRows helpers on SpaceDim path:
        // Use existing drop for locals by manipulating divisions directly.
        self.ctx().checkpoint();
        let layout = self.layout();
        let col = layout.range(CoeffCategory::Local, 1).start + position;
        let inner = crate::cow::make_mut(&mut self.0);
        // remove coefficient column at col+1 in division matrix (row layout: [den, coeffs...])
        inner.divisions.drop_columns(col + 1, 1);
        // remove the division row
        // DenseRows may not have drop_row - implement via rebuild
        let rows = inner.divisions.rows();
        let cols = inner.divisions.columns();
        let mut next = DenseRows::empty(cols);
        for r in 0..rows {
            if r == position {
                continue;
            }
            next.push(inner.divisions.row(r).to_vec());
        }
        inner.divisions = next;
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
        // Drop unknown divs in reverse order, adjusting position.
        let mut pos = position;
        for i in (0..ls.n_div()).rev() {
            if !ls.div_is_known(i) {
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
        let final_ls = LocalSpace::from_space(final_map.into_space());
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
            if !self.div_is_known(div) {
                continue;
            }
            let (upper, lower) = floor_div_coeffs_on_set(&self, div);
            constraints.push(Constraint::inequality(
                final_ls.clone(),
                IntVec::from_ints(self.ctx(), remap_set_div_to_lifting(&upper, n_param, n_set, n_div)),
            ));
            constraints.push(Constraint::inequality(
                final_ls.clone(),
                IntVec::from_ints(self.ctx(), remap_set_div_to_lifting(&lower, n_param, n_set, n_div)),
            ));
        }

        BasicMap::from_constraints(final_ls, constraints)
    }

    #[must_use]
    #[track_caller]
    pub fn domain(self) -> Self {
        assert!(self.space().is_map(), "domain requires map local space");
        let mut this = self;
        let space = this.space().clone().domain_raw();
        crate::cow::make_mut(&mut this.0).space = space;
        // Drop input? domain extracts domain set — coefficient columns for out removed.
        // Use space-only transform + drop out columns via rebuild for substrate completeness.
        this
    }

    #[must_use]
    #[track_caller]
    pub fn range(self) -> Self {
        assert!(self.space().is_map(), "range requires map local space");
        let mut this = self;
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
        assert!(self.space().is_params() || self.is_set(), "set_from_params");
        let mut this = self;
        if this.space().is_params() {
            let space = SetSpace::set_from_params(this.space().clone()).into_space();
            crate::cow::make_mut(&mut this.0).space = space;
        }
        this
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
        if this.space().is_map() {
            let space = MapSpace::try_from_space(this.space().clone())
                .expect("map")
                .flatten_range()
                .into_space();
            crate::cow::make_mut(&mut this.0).space = space;
        }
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
        // C merges via isl_merge_divs (sorted structural merge). For equal spaces we build
        // the union of division rows: start from empty, add each unique known/unknown row
        // from both sides in order (self then other), expanding coefficient columns.
        self.ctx().checkpoint();
        let space = self.space().clone();
        let mut out = LocalSpace::from_space(space);
        for src in [&self, &other] {
            for j in 0..src.n_div() {
                let row = src.0.divisions.row(j);
                // Compare against existing ignoring trailing local-coeff padding differences by
                // checking den + non-local coeffs + corresponding local deps among shared.
                let duplicate = (0..out.n_div()).any(|i| {
                    let er = out.0.divisions.row(i);
                    er.len() == row.len() && er == row
                });
                if duplicate {
                    continue;
                }
                if row[0].is_zero() {
                    out = out.add_unknown();
                } else {
                    // known: coefficients are row[1..] but width must match out before adding
                    // Align: take non-local part and local coeffs for deps in src; unknowns for new.
                    let den = Val::from_integer(out.ctx(), row[0].0.clone());
                    // Build coeff vector for current out width before push: 1+total+n_div
                    let need = 1 + out.space().total_dim() + out.n_div();
                    let mut coeffs = vec![Int::zero(); need];
                    // copy overlapping prefix from row[1..]
                    let src_coeffs = &row[1..];
                    let n = coeffs.len().min(src_coeffs.len());
                    coeffs[..n].clone_from_slice(&src_coeffs[..n]);
                    let ctx = out.ctx().clone();
                    out = out.add_division(den, IntVec::from_ints(self.ctx(), coeffs));
                }
            }
        }
        out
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

    /// Test/oracle helper: full division matrix as small integers.
    pub fn div_matrix_i64(&self) -> (usize, usize, Vec<Vec<i64>>) {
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

    #[test]
    fn div_extracts_known_after_dropping_unknowns() {
        Context::with(|ctx| {
            let ls = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_unknown()
                .add_division(2_i64, ctx.int_vec([1, 3, 0]))
                .add_unknown();
            // known div at position 1 originally
            assert!(ls.div_is_known(1));
            let aff = ls.div(1);
            assert!(!aff.is_nan());
            assert_eq!(aff.denominator().and_then(|v| v.to_i64()), Some(2));
            // lifting zero-div
            let lift0 = LocalSpace::from_space(ctx.set_space(0, 2)).lifting();
            assert!(lift0.space().is_map());
        });
    }

    #[test]
    fn insert_divs_before_middle_end_preserve_row_dependencies() {
        Context::with(|ctx| {
            // Two known divs with cross-local dependency:
            // d0 = floor((1 + 3*x)/2)
            // d1 = floor((5 + 7*x + 11*d0)/3)
            let ls = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_division(3_i64, ctx.int_vec([5, 7, 11]));
            assert_eq!(ls.n_div(), 2);
            let row0 = division_row_i64(&ls, 0);
            let row1 = division_row_i64(&ls, 1);
            // before
            let before = ls.clone().insert_dims_local(LocalSpaceDim::Div, 0, 1);
            assert_eq!(before.n_div(), 3);
            assert!(!before.div_is_known(0));
            assert_eq!(division_row_i64(&before, 1), pad_local_zero_at(&row0, 0));
            // d1's local coeff for d0 shifts by +1 slot after leading insert
            assert_eq!(division_row_i64(&before, 2), pad_local_zero_at(&row1, 0));
            // middle
            let mid = ls.clone().insert_dims_local(LocalSpaceDim::Div, 1, 1);
            assert_eq!(mid.n_div(), 3);
            assert!(mid.div_is_known(0));
            assert!(!mid.div_is_known(1));
            assert!(mid.div_is_known(2));
            assert_eq!(division_row_i64(&mid, 0), pad_local_zero_at(&row0, 1));
            // original d1 moves to index 2; its dependency on d0 stays at local0, new local1 is 0
            assert_eq!(division_row_i64(&mid, 2), pad_local_zero_at(&row1, 1));
            // end
            let end = ls.clone().insert_dims_local(LocalSpaceDim::Div, 2, 1);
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
            let a = LocalSpace::from_space(ctx.set_space(0, 1)).add_division(2_i64, ctx.int_vec([1, 3]));
            let b = LocalSpace::from_space(ctx.set_space(0, 1)).add_unknown();
            let i = a.clone().intersect(b.clone());
            assert!(i.n_div() >= 2);
            assert!(a.space() == i.space());
        });
    }

    #[test]
    fn lifting_adds_floor_constraints_for_known_divs() {
        Context::with(|ctx| {
            let ls = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]));
            let lift = ls.lifting();
            assert!(lift.space().is_map());
            assert_eq!(lift.n_equality(), 1);
            assert_eq!(lift.n_inequality(), 2);
            // multi-div with dependency
            let multi = LocalSpace::from_space(ctx.set_space(0, 1))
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
            let zero = LocalSpace::from_space(ctx.set_space(0, 2)).lifting();
            assert_eq!(zero.n_inequality(), 0);
            assert_eq!(zero.n_equality(), 2);
        });
    }
}
