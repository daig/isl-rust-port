use super::{
    BasicMap, BasicMapFlags as F, BasicSet, Int, IntVec, IslError, IslResult, LocalSpace, Map,
    OnceCell, Point, PointCore, PointRepr, Rc, RelationCore, Set, UnionCore, normalize_point,
};
use crate::math::{
    Tick, affine_hull, gbr, ilp,
    lp::RawLpResult,
    raw_mat::RawMat,
    sample, simplify,
    tab::{self, Tab},
};
use crate::{Aff, IntMat, Space, SpaceDim, Val};

impl BasicSet {
    /// Compute a reduced affine basis for a bounded set without parameters or locals.
    ///
    /// # Panics
    ///
    /// Panics if reduction fails or the context interrupts it.
    #[must_use]
    #[track_caller]
    pub fn reduced_basis(&self) -> IntMat {
        self.try_reduced_basis().expect("basis reduction failed")
    }

    /// Compute a reduced affine basis for a bounded set without parameters or locals.
    ///
    /// # Errors
    ///
    /// Returns an error for parameters, locals, an unbounded objective, or interruption.
    pub fn try_reduced_basis(&self) -> IslResult<IntMat> {
        let ctx = self.ctx();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let data = &self.core.data;
        let layout = data.layout();
        if layout.parameters + layout.locals != 0 {
            return Err(IslError::Invalid(
                "basis reduction requires no parameters or local divisions".into(),
            ));
        }
        let mut tab = Tab::from_basic_map(data, false, tick)?;
        let dim = tab.var.len();
        tab.basis = Some(if data.eq.rows() == 0 {
            RawMat::identity(1 + dim)
        } else {
            let mut matrix = RawMat::zero(data.eq.rows(), dim);
            for i in 0..data.eq.rows() {
                matrix.row_mut(i).clone_from_slice(&data.eq.row(i)[1..]);
            }
            let (_, _, q) = matrix.try_hermite_left(false, false, true, &mut *tick)?;
            tab.n_zero = data.eq.rows();
            q.linear_to_affine(&mut *tick)?
        });
        gbr::compute_reduced_basis(&mut tab, ctx.gbr_only_first(), tick)?;
        let basis = tab
            .basis
            .ok_or_else(|| IslError::Internal("missing reduced basis".into()))?;
        Ok(IntMat::from_raw(ctx, basis))
    }
}

impl RelationCore {
    pub(crate) fn semantic_is_empty(core: &Rc<Self>, tick: &mut Tick<'_>) -> IslResult<bool> {
        if core.is_explicit_empty() {
            return Ok(true);
        }
        if simplify::plain_is_universe(&core.data) {
            return Ok(false);
        }
        if core.is_rational() {
            let mut copy = core.data.clone();
            tab::remove_redundancies(&mut copy, tick)?;
            return Ok(simplify::plain_is_empty(&copy));
        }
        if simplify::plain_is_non_empty(&core.data) {
            return Ok(false);
        }
        *core.data.sample.borrow_mut() = None;
        let mut underlying = core.clone();
        Self::underlying_set(&mut underlying);
        let witness =
            sample::basic_set_sample_vec(&mut underlying, false, core.space.ctx().gbr(), tick)?;
        let empty = witness.is_empty();
        *core.data.sample.borrow_mut() = Some(witness);
        if empty {
            core.data.set_flags(F::EMPTY);
        }
        Ok(empty)
    }

    fn sample(core: Rc<Self>, tick: &mut Tick<'_>) -> IslResult<Rc<Self>> {
        let mut underlying = core.clone();
        Self::underlying_set(&mut underlying);
        let witness =
            sample::basic_set_sample_vec(&mut underlying, false, core.space.ctx().gbr(), tick)?;
        if witness.is_empty() {
            let mut core = core;
            simplify::set_to_empty(Self::make_mut(&mut core).data_mut());
            return Ok(core);
        }
        *core.data.sample.borrow_mut() = Some(witness.clone());
        let singleton = crate::cow::new(Self {
            space: underlying.space.clone(),
            data: sample::basic_set_from_vec(witness),
            local_space: OnceCell::new(),
        });
        super::algebra::overlying(singleton, core, tick)
    }
}

macro_rules! basic_integer {
    ($ty:ty) => {
        impl $ty {
            /// Test whether the basic relation is empty.
            ///
            /// # Panics
            ///
            /// Panics if feasibility testing fails or is interrupted.
            #[must_use]
            #[track_caller]
            pub fn is_empty(&self) -> bool {
                self.try_is_empty().expect("emptiness test failed")
            }

            /// Test whether the basic relation is empty.
            ///
            /// # Errors
            ///
            /// Returns an error if feasibility testing fails or is interrupted.
            pub fn try_is_empty(&self) -> IslResult<bool> {
                let tick = &mut || self.ctx().check_tick();
                tick()?;
                RelationCore::semantic_is_empty(&self.core, tick)
            }

            /// Return a basic relation describing a single sample.
            ///
            /// # Panics
            ///
            /// Panics if sampling fails or is interrupted.
            #[must_use]
            #[track_caller]
            pub fn sample(self) -> Self {
                self.try_sample().expect("sampling failed")
            }

            /// Return a basic relation describing a single sample.
            ///
            /// # Errors
            ///
            /// Returns an error if sampling fails or is interrupted.
            pub fn try_sample(self) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                RelationCore::sample(self.core, tick).map(Self::from_core)
            }
        }
    };
}
basic_integer!(BasicSet);
basic_integer!(BasicMap);

macro_rules! union_integer {
    ($union:ty, $basic:ty) => {
        impl $union {
            /// Return whether every basic relation is empty.
            ///
            /// # Errors
            ///
            /// Returns an error if feasibility testing fails or is interrupted.
            pub fn try_is_empty(&self) -> IslResult<bool> {
                let tick = &mut || self.ctx().check_tick();
                tick()?;
                for part in &self.core.disjuncts {
                    tick()?;
                    if !RelationCore::semantic_is_empty(part, tick)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }

            /// Remove basic relations with an explicit emptiness proof.
            ///
            /// # Panics
            ///
            /// Panics if the context interrupts the operation.
            #[must_use]
            #[track_caller]
            pub fn remove_empty_parts(self) -> Self {
                self.try_remove_empty_parts()
                    .expect("removing empty parts failed")
            }

            /// Remove basic relations with an explicit emptiness proof.
            ///
            /// # Errors
            ///
            /// Returns an error if the context interrupts the operation.
            pub fn try_remove_empty_parts(mut self) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                for i in (0..self.core.disjuncts.len()).rev() {
                    tick()?;
                    if self.core.disjuncts[i].is_explicit_empty() {
                        remove_empty_at(UnionCore::make_mut(&mut self.core), i);
                    }
                }
                Ok(self)
            }

            /// Return a basic relation describing the first available sample.
            ///
            /// # Panics
            ///
            /// Panics if sampling fails or is interrupted.
            #[must_use]
            #[track_caller]
            pub fn sample(self) -> $basic {
                self.try_sample().expect("sampling failed")
            }

            /// Return a basic relation describing the first available sample.
            ///
            /// # Errors
            ///
            /// Returns an error if sampling fails or is interrupted.
            pub fn try_sample(self) -> IslResult<$basic> {
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                for part in &self.core.disjuncts {
                    let sample = RelationCore::sample(part.clone(), tick)?;
                    if !sample.is_explicit_empty() {
                        return Ok(<$basic>::from_core(sample));
                    }
                }
                Ok(<$basic>::from_core(crate::cow::new(RelationCore::empty(
                    LocalSpace::from(self.space().clone()),
                ))))
            }
        }
    };
}
union_integer!(Set, BasicSet);
union_integer!(Map, BasicMap);

pub(super) fn make_point(space: Space, mut sample: Vec<Int>) -> Point {
    let repr = if sample.is_empty() {
        PointRepr::Void
    } else {
        sample.truncate(1 + space.total_dim());
        let denominator = sample.remove(0);
        let (denominator, numerators) = normalize_point(denominator, sample);
        PointRepr::Coordinates {
            denominator,
            numerators,
        }
    };
    Point {
        core: crate::cow::new(PointCore { space, repr }),
    }
}

macro_rules! sampling_point {
    () => {
        /// Return a sample point, or a void point for an empty set.
        ///
        /// # Panics
        ///
        /// Panics if sampling fails or the context interrupts it.
        #[must_use]
        #[track_caller]
        pub fn sample_point(self) -> Point {
            self.try_sample_point().expect("point sampling failed")
        }
    };
}

impl BasicSet {
    sampling_point!();

    /// Return a sample point, or a void point for an empty set.
    ///
    /// # Errors
    ///
    /// Returns an error if sampling fails or the context interrupts it.
    pub fn try_sample_point(mut self) -> IslResult<Point> {
        let space = self.space().clone();
        let ctx = space.ctx();
        let tick = &mut || ctx.check_tick();
        tick()?;
        RelationCore::underlying_set(&mut self.core);
        let sample = sample::basic_set_sample_vec(&mut self.core, false, ctx.gbr(), tick)?;
        Ok(make_point(space, sample))
    }
}

impl Set {
    sampling_point!();

    /// Return a sample point, or a void point for an empty set.
    ///
    /// # Errors
    ///
    /// Returns an error if sampling fails or the context interrupts it.
    pub fn try_sample_point(self) -> IslResult<Point> {
        self.ctx().check_tick()?;
        for part in self.basic_sets() {
            let point = part.try_sample_point()?;
            if !point.is_void() {
                return Ok(point);
            }
        }
        Ok(make_point(self.space().clone(), Vec::new()))
    }
}

macro_rules! hull_methods {
    ($basic:ty) => {
        /// Make all implied equalities explicit.
        ///
        /// # Panics
        ///
        /// Panics if equality detection fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn detect_equalities(self) -> Self {
            self.try_detect_equalities()
                .expect("equality detection failed")
        }

        /// Return the affine hull.
        ///
        /// # Panics
        ///
        /// Panics if the hull computation fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn affine_hull(self) -> $basic {
            self.try_affine_hull().expect("affine hull failed")
        }
    };
}

macro_rules! basic_hull {
    ($ty:ty) => {
        impl $ty {
            hull_methods!(Self);

            /// Make all implied equalities explicit.
            ///
            /// # Errors
            ///
            /// Returns an error if equality detection fails or is interrupted.
            pub fn try_detect_equalities(mut self) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                RelationCore::run_pass(&mut self.core, &ctx, |data, tick| {
                    affine_hull::detect_equalities(data, ctx.gbr(), tick)
                })?;
                Ok(self)
            }

            /// Return the affine hull.
            ///
            /// # Errors
            ///
            /// Returns an error if the hull computation fails or is interrupted.
            pub fn try_affine_hull(mut self) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                RelationCore::run_pass(&mut self.core, &ctx, |data, tick| {
                    affine_hull::basic_affine_hull(data, ctx.gbr(), tick)
                })?;
                Ok(self)
            }
        }
    };
}
basic_hull!(BasicSet);
basic_hull!(BasicMap);

fn remove_empty_at(core: &mut UnionCore, position: usize) {
    core.disjuncts.swap_remove(position);
    if position != core.disjuncts.len() {
        core.clear_normalized();
    }
}

fn detect_union_equalities(core: &mut UnionCore, tick: &mut Tick<'_>) -> IslResult<()> {
    let gbr = core.space.ctx().gbr();
    for i in (0..core.disjuncts.len()).rev() {
        tick()?;
        let part = &mut core.disjuncts[i];
        affine_hull::detect_equalities(RelationCore::make_mut(part).data_mut(), gbr, tick)?;
        if part.is_explicit_empty() {
            remove_empty_at(core, i);
        }
    }
    Ok(())
}

fn local_affine_hull(part: &mut Rc<RelationCore>, tick: &mut Tick<'_>) -> IslResult<()> {
    let gbr = part.space.ctx().gbr();
    let data = RelationCore::make_mut(part).data_mut();
    affine_hull::basic_affine_hull(data, gbr, tick)?;
    simplify::gauss(data, &mut *tick)?;
    affine_hull::make_strides_explicit(data, tick)
}

pub(super) fn align_known_divs(
    parts: &mut [Rc<RelationCore>],
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    for part in &mut *parts {
        simplify::order_divs(RelationCore::make_mut(part).data_mut(), &mut *tick)?;
    }
    if let Some((model, rest)) = parts.split_first_mut() {
        for part in &*rest {
            simplify::align_divs(
                RelationCore::make_mut(model).data_mut(),
                &part.data,
                &mut *tick,
            )?;
        }
        for part in rest {
            simplify::align_divs(
                RelationCore::make_mut(part).data_mut(),
                &model.data,
                &mut *tick,
            )?;
        }
    }
    Ok(())
}

fn union_affine_hull(mut core: Rc<UnionCore>, tick: &mut Tick<'_>) -> IslResult<Rc<RelationCore>> {
    let core = UnionCore::make_mut(&mut core);
    detect_union_equalities(core, tick)?;
    for part in &mut core.disjuncts {
        local_affine_hull(part, tick)?;
    }
    for i in (0..core.disjuncts.len()).rev() {
        if core.disjuncts[i].is_explicit_empty() {
            remove_empty_at(core, i);
        }
    }
    for part in &mut core.disjuncts {
        simplify::remove_unknown_divs(RelationCore::make_mut(part).data_mut(), &mut *tick)?;
    }
    align_known_divs(&mut core.disjuncts, tick)?;
    let Some((first, rest)) = core.disjuncts.split_first_mut() else {
        return Ok(crate::cow::new(RelationCore::empty(LocalSpace::from(
            core.space.clone(),
        ))));
    };
    let model = first.clone();
    RelationCore::underlying_set(first);
    local_affine_hull(first, tick)?;
    for part in rest.iter_mut() {
        RelationCore::underlying_set(part);
        local_affine_hull(part, tick)?;
    }
    let mut hull = first.clone();
    for part in rest.iter().rev() {
        affine_hull::affine_hull_pair(
            RelationCore::make_mut(&mut hull).data_mut(),
            part.data.clone(),
            tick,
        )?;
    }
    let mut hull = super::algebra::overlying(hull, model, tick)?;
    let data = RelationCore::make_mut(&mut hull).data_mut();
    simplify::simplify(data, tick)?;
    simplify::finalize(data, tick)?;
    Ok(hull)
}

macro_rules! union_hull {
    ($union:ty, $basic:ty) => {
        impl $union {
            hull_methods!($basic);

            /// Make all implied equalities explicit in each disjunct.
            ///
            /// # Errors
            ///
            /// Returns an error if equality detection fails or is interrupted.
            pub fn try_detect_equalities(mut self) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                detect_union_equalities(UnionCore::make_mut(&mut self.core), tick)?;
                Ok(self)
            }

            /// Return the affine hull of all disjuncts.
            ///
            /// # Errors
            ///
            /// Returns an error if the hull computation fails or is interrupted.
            pub fn try_affine_hull(self) -> IslResult<$basic> {
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                union_affine_hull(self.core, tick).map(<$basic>::from_core)
            }
        }
    };
}
union_hull!(Set, BasicSet);
union_hull!(Map, BasicMap);

fn basic_set_opt(
    set: &BasicSet,
    objective: &Aff,
    maximize: bool,
    tick: &mut Tick<'_>,
) -> IslResult<RawLpResult> {
    if set.space() != objective.local_space().space() {
        return Err(IslError::Invalid("objective and set spaces differ".into()));
    }
    if objective
        .finite_parts()
        .is_none_or(|(denominator, _)| denominator != &1)
    {
        return Err(IslError::Unsupported(
            "expecting integer affine expression".into(),
        ));
    }
    let mut data = set.core.data.clone();
    let mut objective = objective.clone();
    let div = objective.local_space().divisions();
    if data.div.rows() + div.rows() != 0 {
        let (merged, left, right) = crate::local_space::merge_divisions(&data.div, div);
        simplify::expand_divs(&mut data, &merged, &left, &mut *tick)?;
        objective.expand_divs(merged, &right);
    }
    let dim = data.layout().variable_width();
    data.update_layout(crate::storage::RowLayout::for_set(0, dim, 0));
    data.div = super::DenseRows::empty(2 + dim);
    let coefficients = objective
        .finite_parts()
        .expect("integer objective")
        .1
        .to_vec();
    ilp::basic_set_solve_ilp(&data, coefficients, maximize, set.ctx().gbr(), tick)
}

fn convert_ilp_result(ctx: &super::Context, result: RawLpResult, maximize: bool) -> Val {
    match result {
        RawLpResult::Empty => ctx.val_nan(),
        RawLpResult::Unbounded if maximize => ctx.val_infty(),
        RawLpResult::Unbounded => ctx.val_neg_infty(),
        RawLpResult::Optimal { numerator, .. } => Val::from_integer(ctx, numerator),
    }
}

pub(crate) fn val_opt(current: Val, candidate: Val, maximize: bool) -> Val {
    let improves = if maximize {
        candidate > current
    } else {
        candidate < current
    };
    if current.is_nan() || improves {
        candidate
    } else {
        current
    }
}

macro_rules! set_opt_methods {
    ($name:ident, $try_name:ident, $dim_name:ident, $try_dim_name:ident, $max:literal, $docs:literal, $dim_docs:literal) => {
        #[doc = $docs]
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ or optimization fails.
        #[must_use]
        #[track_caller]
        pub fn $name(&self, objective: &Aff) -> Val {
            self.ctx().assert_same(objective.ctx());
            self.$try_name(objective)
                .expect("integer optimization failed")
        }

        #[doc = $docs]
        ///
        /// # Errors
        ///
        /// Returns an error for an incompatible or unsupported objective or when interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ.
        pub fn $try_name(&self, objective: &Aff) -> IslResult<Val> {
            self.ctx().assert_same(objective.ctx());
            self.ctx().check_tick()?;
            self.integer_opt(objective, $max)
        }

        #[doc = $dim_docs]
        ///
        /// # Panics
        ///
        /// Panics if optimization fails or the position is out of range.
        #[must_use]
        #[track_caller]
        pub fn $dim_name(self, pos: usize) -> Val {
            self.$try_dim_name(pos)
                .expect("integer dimension optimization failed")
        }

        #[doc = $dim_docs]
        ///
        /// # Errors
        ///
        /// Returns an error for an out-of-range position or an interrupted optimization.
        pub fn $try_dim_name(self, pos: usize) -> IslResult<Val> {
            let ctx = self.ctx();
            ctx.check_tick()?;
            let space = self.space();
            if pos >= space.dim(SpaceDim::Set).unwrap_or(0) {
                return Err(IslError::Invalid("set dimension out of range".into()));
            }
            let mut row = vec![Int::zero(); 1 + space.total_dim()];
            row[1 + space.n_param() + pos] = Int::one();
            let objective = Aff::from_coefficients(
                LocalSpace::from(space.clone()),
                1,
                IntVec::from_ints(ctx, row),
            );
            self.integer_opt(&objective, $max)
        }
    };
}

macro_rules! set_opt_api {
    () => {
        set_opt_methods!(
            min_val,
            try_min_val,
            dim_min_val,
            try_dim_min_val,
            false,
            "Minimize an integer affine objective.",
            "Minimize a set coordinate."
        );
        set_opt_methods!(
            max_val,
            try_max_val,
            dim_max_val,
            try_dim_max_val,
            true,
            "Maximize an integer affine objective.",
            "Maximize a set coordinate."
        );
    };
}

impl BasicSet {
    set_opt_api!();

    fn integer_opt(&self, objective: &Aff, maximize: bool) -> IslResult<Val> {
        let result = basic_set_opt(self, objective, maximize, &mut || self.ctx().check_tick())?;
        Ok(convert_ilp_result(self.ctx(), result, maximize))
    }
}

impl Set {
    set_opt_api!();

    pub(crate) fn integer_opt(&self, objective: &Aff, maximize: bool) -> IslResult<Val> {
        let mut set = self.clone();
        let mut objective = objective.clone();
        if !set
            .space()
            .has_equal_params(objective.local_space().space())
        {
            super::algebra::align_union(&mut set.core, objective.local_space().space())?;
            objective.align_params_to_mut(set.space());
        }
        let ctx = self.ctx();
        let tick = &mut || ctx.check_tick();
        let mut best = ctx.val_nan();
        for part in set.basic_sets() {
            tick()?;
            let result = basic_set_opt(&part, &objective, maximize, tick)?;
            if matches!(result, RawLpResult::Unbounded) {
                return Ok(convert_ilp_result(ctx, result, maximize));
            }
            best = val_opt(best, convert_ilp_result(ctx, result, maximize), maximize);
        }
        Ok(best)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Constraint, Context, GbrMode, SetDim, SetSpace};
    use std::fmt::Debug;

    fn polytope(ctx: &Context, rows: &[[i64; 3]]) -> BasicSet {
        let local = LocalSpace::from(ctx.set_space(0, 2));
        BasicSet::from_constraints(
            local.clone(),
            rows.iter()
                .map(|&row| Constraint::inequality(local.clone(), ctx.int_vec(row)))
                .collect(),
        )
    }

    fn expect_interruption<T: Debug>(
        ctx: &Context,
        limit: u64,
        mut pass: impl FnMut(&mut Tick<'_>) -> IslResult<T>,
    ) {
        assert_eq!(
            ctx.with_max_operations(limit, |ctx| pass(&mut || ctx.check_tick()))
                .unwrap_err(),
            IslError::QuotaExceeded {
                max_operations: limit
            }
        );
        let token = ctx.cancel_token();
        let mut remaining = limit;
        let mut tick = || {
            if remaining == 0 {
                token.cancel();
            }
            remaining = remaining.saturating_sub(1);
            ctx.check_tick()
        };
        assert_eq!(pass(&mut tick).unwrap_err(), IslError::Aborted);
        assert!(token.is_cancelled());
        ctx.resume();
    }

    #[test]
    fn basis_reduction_and_sampling_observe_interruptions() {
        Context::with(|ctx| {
            let triangle = polytope(
                &ctx,
                &[[0, 1, 0], [0, 0, 1], [-1, 10, -1], [4, -10, 1], [9, 0, -1]],
            );
            let table = Tab::from_basic_map(&triangle.core.data, true, &mut || Ok(())).unwrap();
            expect_interruption(&ctx, 4, |tick| {
                let mut tab = table.clone();
                tab.basis = Some(RawMat::identity(3));
                gbr::compute_reduced_basis(&mut tab, false, tick)
            });
            expect_interruption(&ctx, 3, |tick| {
                sample::tab_sample(&mut table.clone(), GbrMode::Always, tick)
            });
        });
    }

    #[test]
    fn integer_optimization_search_observes_interruptions() {
        Context::with(|ctx| {
            let set = polytope(&ctx, &[[0, 0, 1], [0, 5, -1], [5, -5, -1]]);
            let affine = Aff::from_coefficients(
                LocalSpace::from(set.space().clone()),
                1,
                ctx.int_vec([0, 0, 1]),
            );
            let mut ticks = 0;
            let result = basic_set_opt(&set, &affine, true, &mut || {
                ticks += 1;
                Ok(())
            })
            .unwrap();
            assert_eq!(convert_ilp_result(&ctx, result, true), ctx.val(0));
            expect_interruption(&ctx, ticks - 1, |tick| {
                basic_set_opt(&set, &affine, true, tick)
                    .map(|result| convert_ilp_result(&ctx, result, true))
            });
        });
    }

    #[test]
    fn union_integer_optimization_ignores_leading_integer_empty_disjuncts() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 2));
            let infeasible = BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::inequality(local.clone(), ctx.int_vec([-1, 2, -2])),
                    Constraint::inequality(local.clone(), ctx.int_vec([1, -2, 2])),
                ],
            );
            let objective = Aff::from_coefficients(local.clone(), 1, ctx.int_vec([0, 1, 0]));
            let positive = BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::equality(local.clone(), ctx.int_vec([-5, 1, 0])),
                    Constraint::equality(local.clone(), ctx.int_vec([0, 0, 1])),
                ],
            );
            let negative = BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::equality(local.clone(), ctx.int_vec([5, 1, 0])),
                    Constraint::equality(local, ctx.int_vec([0, 0, 1])),
                ],
            );
            let pos_union =
                Set::from_basic_set(infeasible.clone()).union(Set::from_basic_set(positive));
            assert_eq!(pos_union.min_val(&objective), ctx.val(5));
            assert_eq!(pos_union.max_val(&objective), ctx.val(5));
            let neg_union = Set::from_basic_set(infeasible).union(Set::from_basic_set(negative));
            assert_eq!(neg_union.min_val(&objective), ctx.val(-5));
            assert_eq!(neg_union.max_val(&objective), ctx.val(-5));
        });
    }

    #[test]
    fn sample_points_keep_parameter_only_spaces() {
        Context::with(|ctx| {
            let space = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
            let local = LocalSpace::from(space.clone());
            let basic = BasicSet::from_constraints(
                local.clone(),
                vec![Constraint::equality(local, ctx.int_vec([-3, 1]))],
            );
            let point = Set::from_basic_set(basic).sample_point();
            assert_eq!(point.space(), &space);
            assert_eq!(point.coordinate(SetDim::Param, 0), ctx.val(3));
            let empty = Set::empty(SetSpace::try_from_space(space.clone()).unwrap()).sample_point();
            assert!(empty.is_void());
            assert_eq!(empty.space(), &space);
        });
    }
}
