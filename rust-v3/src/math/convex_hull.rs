/*
 * Copyright 2008-2009 Katholieke Universiteit Leuven
 * Copyright 2014 INRIA Rocquencourt
 *
 * Use of this software is governed by the MIT license.
 * Based on isl_convex_hull.c by Sven Verdoolaege.
 */

//! Convex hulls by facet wrapping and Fourier–Motzkin elimination.

use super::{
    BasicMap, BasicMapFlags as F, BasicRelationData as Data, BasicSet, Map, RelationCore, Set,
    UnionCore, algebra, coalesce, map_dimension, relation_column, set_dimension, union_algebra,
};
use crate::int::Int;
use crate::math::raw_mat::RawMat;
use crate::math::subtract::operation;
use crate::math::tab::Tab;
use crate::math::{Tick, equalities, lp, seq, simplify};
use crate::storage::{DenseRows, RowLayout};
use crate::{
    ConvexHullAlgorithm, IslError, IslResult, LocalSpace, MapDim, SetDim, SetSpace, Space,
    SpaceDim, UnionMap, UnionSet,
};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

fn bounded(data: &Data, tick: &mut Tick<'_>) -> IslResult<bool> {
    tick()?;
    if simplify::plain_is_empty(data) {
        return Ok(true);
    }
    Tab::from_recession_cone(data, true, tick)?.cone_is_bounded(tick)
}

fn check_position(space: &Space, dim: SpaceDim, pos: usize) -> IslResult<()> {
    if space.dim(dim).is_some_and(|width| pos < width) {
        Ok(())
    } else {
        Err(IslError::Invalid("dimension position out of bounds".into()))
    }
}

fn dimension_bounds(
    data: &Data,
    dim: SpaceDim,
    pos: usize,
    mut lower: bool,
    mut upper: bool,
    tick: &mut Tick<'_>,
) -> IslResult<bool> {
    let column = relation_column(data.layout(), dim, pos);
    for (rows, offset) in [(&data.div, 1), (&data.eq, 0)] {
        for i in 0..rows.rows() {
            tick()?;
            if !rows.row(i)[column + offset].is_zero() {
                return Ok(true);
            }
        }
    }
    for i in 0..data.ineq.rows() {
        tick()?;
        let value = &data.ineq.row(i)[column];
        lower |= *value > 0;
        upper |= *value < 0;
        if lower && upper {
            break;
        }
    }
    Ok(lower && upper)
}

fn lineality(core: &RelationCore, tick: &mut Tick<'_>) -> IslResult<Rc<RelationCore>> {
    tick()?;
    let source = core.data();
    let mut divs = DenseRows::empty(source.div.columns());
    for _ in 0..source.div.rows() {
        tick()?;
        divs.push_zero_row();
    }
    let mut data = Data::new(source.layout(), divs);
    data.clear_flags(F::FINAL);
    for i in (0..source.eq.rows()).rev() {
        tick()?;
        let mut row = source.eq.row(i).to_vec();
        row[0] = Int::zero();
        data.eq.prepend_row(row);
    }
    simplify::gauss(&mut data, &mut *tick)?;
    for i in 0..source.ineq.rows() {
        if data.eq.rows() == source.layout().variable_width() {
            break;
        }
        tick()?;
        let mut row = source.ineq.row(i).to_vec();
        row[0] = Int::zero();
        data.eq.prepend_row(row);
        simplify::gauss(&mut data, &mut *tick)?;
    }
    Ok(RelationCore::from_data(core.space().clone(), data))
}

macro_rules! predicate {
    ($name:ident, $try_name:ident, $doc:literal $(, $arg:ident : $ty:ty)*) => {
        #[doc = $doc]
        ///
        /// # Panics
        ///
        /// Panics if the computation fails or the context interrupts it.
        #[must_use]
        #[track_caller]
        pub fn $name(&self $(, $arg: $ty)*) -> bool {
            self.$try_name($($arg),*).expect(concat!(stringify!($name), " failed"))
        }
    };
}

macro_rules! basic_bound {
    ($name:ident, $try_name:ident, $doc:literal, $dim:ty, $convert:ident, $lower:expr, $upper:expr) => {
        predicate!($name, $try_name, $doc, dim: $dim, pos: usize);

        #[doc = $doc]
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid position or an interrupted computation.
        pub fn $try_name(&self, dim: $dim, pos: usize) -> IslResult<bool> {
            let dim = $convert(dim);
            check_position(self.space(), dim, pos)?;
            let tick = &mut || self.ctx().check_tick();
            tick()?;
            dimension_bounds(self.core.data(), dim, pos, $lower, $upper, tick)
        }
    };
}

macro_rules! basic_operations {
    ($basic:ident, $dim:ty, $convert:ident) => {
        impl $basic {
            basic_bound!(
                dim_is_bounded,
                try_dim_is_bounded,
                "Test whether the dimension has both a lower and an upper bound.",
                $dim,
                $convert,
                false,
                false
            );
            basic_bound!(
                dim_has_lower_bound,
                try_dim_has_lower_bound,
                "Test whether the dimension has a lower bound.",
                $dim,
                $convert,
                false,
                true
            );
            basic_bound!(
                dim_has_upper_bound,
                try_dim_has_upper_bound,
                "Test whether the dimension has an upper bound.",
                $dim,
                $convert,
                true,
                false
            );

            operation!(lineality_space, try_lineality_space, Self);

            /// Return the space of directions along which the relation is invariant.
            ///
            /// # Errors
            ///
            /// Returns an error if the computation is interrupted.
            pub fn try_lineality_space(self) -> IslResult<Self> {
                lineality(&self.core, &mut || self.ctx().check_tick()).map(Self::from_core)
            }
        }
    };
}

basic_operations!(BasicMap, MapDim, map_dimension);
basic_operations!(BasicSet, SetDim, set_dimension);

macro_rules! relation_operations {
    ($relation:ident, $basic:ident, $dim:ty, $convert:ident) => {
        impl $relation {
            predicate!(dim_is_bounded, try_dim_is_bounded, "Test whether the dimension is bounded in every disjunct.", dim: $dim, pos: usize);

            /// Test whether the dimension is bounded in every disjunct.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid position or an interrupted computation.
            pub fn try_dim_is_bounded(&self, dim: $dim, pos: usize) -> IslResult<bool> {
                let dim = $convert(dim);
                check_position(self.space(), dim, pos)?;
                let tick = &mut || self.ctx().check_tick();
                tick()?;
                for part in &self.core.disjuncts {
                    tick()?;
                    if !dimension_bounds(part.data(), dim, pos, false, false, tick)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }

            operation!(combined_lineality_space, try_combined_lineality_space, $basic);

            /// Return the linear hull of the disjuncts' lineality spaces.
            ///
            /// # Errors
            ///
            /// Returns an error if the computation fails or is interrupted.
            pub fn try_combined_lineality_space(self) -> IslResult<$basic> {
                let mut result = UnionCore::empty(self.space().clone());
                let tick = &mut || self.ctx().check_tick();
                tick()?;
                for part in &self.core.disjuncts {
                    result.disjuncts.push(lineality(part, tick)?);
                }
                result.invalidate_after_disjunct_change();
                Self::from_core(crate::cow::new(result)).try_affine_hull()
            }

            operation!(polyhedral_hull, try_polyhedral_hull, $basic);

            /// Compute the convex hull and eliminate its local divisions.
            ///
            /// # Errors
            ///
            /// Returns an error if the computation fails or is interrupted.
            pub fn try_polyhedral_hull(self) -> IslResult<$basic> {
                let mut hull = self.try_convex_hull()?;
                let ctx = hull.ctx().clone();
                RelationCore::run_pass(&mut hull.core, &ctx, simplify::remove_divs)?;
                Ok(hull)
            }
        }
    };
}

relation_operations!(Map, BasicMap, MapDim, map_dimension);
relation_operations!(Set, BasicSet, SetDim, set_dimension);

impl BasicSet {
    predicate!(
        is_bounded,
        try_is_bounded,
        "Test whether the set is bounded for fixed parameter values."
    );

    /// Test whether the set is bounded for fixed parameter values.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation is interrupted.
    pub fn try_is_bounded(&self) -> IslResult<bool> {
        bounded(self.core.data(), &mut || self.ctx().check_tick())
    }
}

impl BasicMap {
    predicate!(
        image_is_bounded,
        try_image_is_bounded,
        "Test whether each image is bounded for fixed parameters and inputs."
    );

    /// Test whether each image is bounded for fixed parameters and inputs.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation is interrupted.
    pub fn try_image_is_bounded(&self) -> IslResult<bool> {
        let tick = &mut || self.ctx().check_tick();
        tick()?;
        let inputs = self.core.data().layout().inputs;
        if inputs == 0 {
            return bounded(self.core.data(), tick);
        }
        let moved = self.clone().move_dims(
            (MapDim::Param, self.space().n_param()),
            (MapDim::In, 0),
            inputs,
        );
        bounded(moved.core.data(), tick)
    }
}

impl Map {
    predicate!(
        image_is_bounded,
        try_image_is_bounded,
        "Test whether every disjunct has bounded images."
    );

    /// Test whether every disjunct has bounded images.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation is interrupted.
    pub fn try_image_is_bounded(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        for part in self.basic_maps() {
            if !part.try_image_is_bounded()? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    operation!(convex_hull, try_convex_hull, BasicMap);

    /// Compute the convex hull in the common space of the disjuncts.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_convex_hull(self) -> IslResult<BasicMap> {
        let map = self.try_detect_equalities()?.try_align_divs()?;
        let Some(model) = map.core.disjuncts.first().cloned() else {
            return Ok(BasicMap::from_core(crate::cow::new(RelationCore::empty(
                LocalSpace::from(map.space().clone()),
            ))));
        };
        let ctx = map.ctx().clone();
        let tick = &mut || ctx.check_tick();
        let set = map.underlying_set();
        let affine = set.clone().try_affine_hull()?;
        let hull = if affine.n_equality() == 0 {
            uset_convex_hull(set, tick)?
        } else {
            modulo_affine_hull(&set, affine, tick)?
        };
        let mut core = algebra::overlying(hull.into_core(), model, tick)?;
        let data = RelationCore::make_mut(&mut core).data_mut();
        data.set_flags(F::NO_IMPLICIT | F::ALL_EQUALITIES);
        data.clear_flags(F::RATIONAL);
        *data.sample.get_mut() = None;
        simplify::mark_final(data);
        Ok(BasicMap::from_core(core))
    }
}

impl Set {
    predicate!(
        is_bounded,
        try_is_bounded,
        "Test whether the set is bounded for fixed parameter values."
    );

    /// Test whether the set is bounded for fixed parameter values.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation is interrupted.
    pub fn try_is_bounded(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        for part in self.basic_sets() {
            if !part.try_is_bounded()? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    operation!(convex_hull, try_convex_hull, BasicSet);

    /// Compute the convex hull in the common space of the disjuncts.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_convex_hull(self) -> IslResult<BasicSet> {
        self.into_map()
            .try_convex_hull()
            .map(BasicMap::into_basic_set)
    }

    operation!(bounded_simple_hull, try_bounded_simple_hull, BasicSet);

    /// Compute a simple hull augmented with bounds on individual set dimensions.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_bounded_simple_hull(self) -> IslResult<BasicSet> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let mut hull = self.clone().try_simple_hull()?;
        let layout = hull.core.data().layout();
        let mut without_divs = None;
        for i in 0..layout.outputs {
            tick()?;
            if has_parametric_bounds(hull.core.data(), i, tick)? {
                continue;
            }
            let division_free = match &without_divs {
                Some(set) => set,
                None => without_divs.insert(Set::from_core(union_algebra::remove_divisions(
                    self.core.clone(),
                )?)),
            };
            let bounds = division_free
                .clone()
                .try_eliminate(SetDim::Set, i + 1, layout.outputs - i - 1)?
                .try_eliminate(SetDim::Set, 0, i)?
                .try_convex_hull()?;
            hull = BasicSet::from_core(algebra::intersect(
                hull.into_core(),
                bounds.into_core(),
                None,
                tick,
            )?);
        }
        Ok(hull)
    }
}

fn has_parametric_bounds(data: &Data, pos: usize, tick: &mut Tick<'_>) -> IslResult<bool> {
    let first = 1 + data.layout().parameters;
    let col = first + pos;
    for i in 0..data.eq.rows() {
        tick()?;
        let row = data.eq.row(i);
        if !row[col].is_zero() && !seq::any_non_zero(&row[col + 1..]) {
            return Ok(true);
        }
    }
    let (mut lower, mut upper) = (false, false);
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(i);
        if !seq::any_non_zero(&row[first..col]) && !seq::any_non_zero(&row[col + 1..]) {
            lower |= row[col] > 0;
            upper |= row[col] < 0;
            if lower && upper {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

impl UnionMap {
    operation!(polyhedral_hull, try_polyhedral_hull, Self);

    /// Compute a polyhedral hull for each tuple space.
    ///
    /// # Errors
    ///
    /// Returns an error if a hull computation fails or is interrupted.
    pub fn try_polyhedral_hull(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let mut result = Self::empty(self.parameter_space().clone());
        for member in self.entries() {
            result = result.add_map(Map::from_basic_map(member.try_polyhedral_hull()?));
        }
        Ok(result)
    }
}

impl UnionSet {
    operation!(polyhedral_hull, try_polyhedral_hull, Self);
    operation!(combined_lineality_space, try_combined_lineality_space, Self);

    /// Compute a polyhedral hull for each tuple space.
    ///
    /// # Errors
    ///
    /// Returns an error if a hull computation fails or is interrupted.
    pub fn try_polyhedral_hull(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let mut result = Self::empty(self.parameter_space().clone());
        for member in self.entries() {
            result = result.add_set(Set::from_basic_set(member.try_polyhedral_hull()?));
        }
        Ok(result)
    }

    /// Compute the combined lineality space for each tuple space.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_combined_lineality_space(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let mut result = Self::empty(self.parameter_space().clone());
        for member in self.entries() {
            result = result.add_set(Set::from_basic_set(member.try_combined_lineality_space()?));
        }
        Ok(result)
    }
}

fn set_space(space: &Space) -> SetSpace {
    SetSpace::try_from_space(space.clone()).expect("set space")
}

fn pure_data(dim: usize) -> Data {
    let data = Data::new(RowLayout::for_set(0, dim, 0), DenseRows::empty(dim + 2));
    data.set_flags(F::RATIONAL);
    data
}

fn rationalize(mut set: Set, tick: &mut Tick<'_>) -> IslResult<Set> {
    UnionCore::for_each_basic(&mut set.core, |part| {
        tick()?;
        if !part.is_rational() {
            let data = RelationCore::make_mut(part).data_mut();
            data.set_flags(F::RATIONAL);
            simplify::finalize(data, &mut *tick)?;
        }
        Ok(())
    })?;
    Ok(set)
}

fn basic_preimage(
    mut set: BasicSet,
    transform: &RawMat,
    tick: &mut Tick<'_>,
) -> IslResult<BasicSet> {
    equalities::basic_set_preimage_mat(
        RelationCore::make_mut(&mut set.core).data_mut(),
        transform,
        tick,
    )?;
    let space = set.ctx().set_space(0, transform.columns() - 1);
    RelationCore::replace_space(&mut set.core, space);
    Ok(set)
}

fn set_preimage(set: &Set, transform: &RawMat, tick: &mut Tick<'_>) -> IslResult<Set> {
    let mut result = Set::empty(set_space(&set.ctx().set_space(0, transform.columns() - 1)));
    for part in set.basic_sets() {
        tick()?;
        result = result.add_basic_set(basic_preimage(part, transform, tick)?);
    }
    Ok(result)
}

fn convex_hull_0d(set: &Set) -> IslResult<BasicSet> {
    let space = set_space(set.space());
    Ok(if set.try_is_empty()? {
        BasicSet::empty(space)
    } else {
        BasicSet::universe(space)
    })
}

fn convex_hull_1d(set: &Set, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    let mut bounds: Option<[Option<Vec<Int>>; 2]> = None;
    for part in set.basic_sets() {
        tick()?;
        let part = part.try_simplify()?;
        if part.try_is_empty()? {
            continue;
        }
        let mut local: [Option<Vec<Int>>; 2] = [None, None];
        let data = part.core.data();
        for (rows, equality) in [(&data.eq, true), (&data.ineq, false)] {
            for i in 0..rows.rows() {
                tick()?;
                let row = rows.row(i);
                if row[1].is_zero() {
                    continue;
                }
                let dir = usize::from(row[1] < 0);
                if local[dir]
                    .as_ref()
                    .is_none_or(|old| &row[0] * &old[1].abs() < &old[0] * &row[1].abs())
                {
                    local[dir] = Some(row.to_vec());
                }
                if equality {
                    local[1 - dir] = Some(row.iter().map(std::ops::Neg::neg).collect());
                }
            }
        }
        if let Some(bounds) = &mut bounds {
            for (bound, local) in bounds.iter_mut().zip(local) {
                match (bound.as_ref(), local) {
                    (Some(old), Some(new)) if &old[0] * &new[1].abs() < &new[0] * &old[1].abs() => {
                        *bound = Some(new);
                    }
                    (_, None) => *bound = None,
                    _ => {}
                }
            }
        } else {
            bounds = Some(local);
        }
    }
    let Some(bounds) = bounds else {
        return Ok(BasicSet::empty(set_space(set.space())));
    };
    let mut hull = pure_data(1);
    for row in bounds.into_iter().flatten() {
        hull.ineq.push(row);
    }
    simplify::finalize(&mut hull, tick)?;
    Ok(BasicSet::from_core(RelationCore::from_data(
        set.space().clone(),
        hull,
    )))
}

fn uset_is_bound(set: &mut Set, row: &mut [Int], tick: &mut Tick<'_>) -> IslResult<bool> {
    let mut first = true;
    let mut index = 0;
    let options = lp::SolveOptions {
        maximize: false,
        exact: true,
        witness: false,
    };
    while index < set.core.disjuncts.len() {
        tick()?;
        let data = set.core.disjuncts[index].data();
        match lp::basic_solve(data, row, &Int::one(), options, tick)? {
            lp::RawLpResult::Empty => {
                let core = UnionCore::make_mut(&mut set.core);
                core.disjuncts.remove(index);
                core.invalidate_after_disjunct_change();
                continue;
            }
            lp::RawLpResult::Unbounded => return Ok(false),
            lp::RawLpResult::Optimal {
                numerator,
                denominator,
                ..
            } => {
                if first || numerator < 0 {
                    seq::scale(row, &denominator);
                    row[0] -= &numerator;
                }
                first = false;
            }
        }
        index += 1;
    }
    Ok(true)
}

fn initial_facet_constraint(set: &mut Set, tick: &mut Tick<'_>) -> IslResult<Vec<Int>> {
    let dim = set.space().total_dim();
    let mut bounds = vec![Int::zero(); 1 + dim];
    bounds[dim] = Int::one();
    if !uset_is_bound(set, &mut bounds, tick)? {
        return Err(IslError::Internal(
            "expected a bounded set for facet wrapping".into(),
        ));
    }
    seq::normalize(&mut bounds);
    loop {
        tick()?;
        let mut slice = set.clone();
        UnionCore::for_each_basic(&mut slice.core, |part| {
            tick()?;
            let data = RelationCore::make_mut(part).data_mut();
            data.eq.prepend_row(bounds.clone());
            data.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS);
            *data.sample.get_mut() = None;
            simplify::gauss(data, &mut *tick)
        })?;
        UnionCore::make_mut(&mut slice.core).invalidate_after_disjunct_change();
        let face = slice.try_affine_hull()?;
        let eq = &face.core.data().eq;
        if eq.rows() == 1 {
            return Ok(bounds);
        }
        let opposite: Vec<_> = bounds.iter().map(std::ops::Neg::neg).collect();
        let ridge = (0..eq.rows())
            .map(|i| eq.row(i))
            .find(|&row| row != bounds && row != opposite)
            .ok_or_else(|| IslError::Internal("missing equality for initial facet".into()))?;
        coalesce::wrap_facet(set, &mut bounds, ridge, tick)?;
        seq::normalize(&mut bounds);
    }
}

struct CommonConstraint {
    row: Vec<Int>,
    is_facet: bool,
}

fn common_constraints(set: &Set, hull: &mut Data, tick: &mut Tick<'_>) -> IslResult<bool> {
    let parts = &set.core.disjuncts;
    let mut best: Option<usize> = None;
    for (i, part) in parts.iter().enumerate() {
        tick()?;
        let data = part.data();
        if data.eq.rows() == 0
            && data.flags.get().contains(F::NO_REDUNDANT)
            && best.is_none_or(|best| data.ineq.rows() < parts[best].data().ineq.rows())
        {
            best = Some(i);
        }
    }
    let Some(best) = best else {
        return Ok(false);
    };
    let source = &parts[best].data().ineq;
    let mut constraints = Vec::with_capacity(source.rows());
    let mut directions = HashMap::new();
    for i in 0..source.rows() {
        tick()?;
        let row = source.row(i);
        directions.insert(row[1..].to_vec(), i);
        constraints.push(CommonConstraint {
            row: row.to_vec(),
            is_facet: true,
        });
    }
    let mut occurrences = vec![0; constraints.len()];
    let mut seen = 0;
    for (s, part) in parts.iter().enumerate() {
        tick()?;
        if s == best {
            continue;
        }
        let data = part.data();
        for (rows, equality) in [(&data.eq, true), (&data.ineq, false)] {
            let facet = !equality && data.eq.rows() == 0;
            for i in 0..rows.rows() {
                tick()?;
                let row = rows.row(i);
                let mut update = |row: &[Int], facet| {
                    if let Some(&j) = directions.get(&row[1..])
                        && occurrences[j] >= seen
                    {
                        occurrences[j] = seen + 1;
                        let candidate = &mut constraints[j];
                        match row[0].cmp(&candidate.row[0]) {
                            std::cmp::Ordering::Greater => {
                                candidate.row[0] = row[0].clone();
                                candidate.is_facet = facet;
                            }
                            std::cmp::Ordering::Equal => candidate.is_facet |= facet,
                            std::cmp::Ordering::Less => {}
                        }
                    }
                };
                if equality {
                    update(
                        &row.iter().map(std::ops::Neg::neg).collect::<Vec<_>>(),
                        false,
                    );
                }
                update(row, facet);
            }
        }
        seen += 1;
    }

    let mut accepted = HashSet::new();
    for (candidate, count) in constraints.into_iter().zip(occurrences) {
        tick()?;
        if count == seen && candidate.is_facet {
            accepted.insert(candidate.row.clone());
            hull.ineq.push(candidate.row);
        }
    }
    for part in parts {
        tick()?;
        let data = part.data();
        if data.eq.rows() != 0 || data.ineq.rows() != hull.ineq.rows() {
            continue;
        }
        let mut matches = true;
        for i in 0..data.ineq.rows() {
            tick()?;
            matches &= accepted.contains(data.ineq.row(i));
        }
        if matches {
            return Ok(true);
        }
    }
    Ok(false)
}

fn compute_facet(set: &Set, constraint: &[Int], tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    let width = constraint.len();
    let mut matrix = RawMat::zero(2, width);
    matrix.row_mut(0)[0] = Int::one();
    matrix.row_mut(1).clone_from_slice(constraint);
    let mut forward = matrix.hermite_right_inverse::<IslError>(&mut *tick)?;
    let mut inverse = forward
        .clone()
        .hermite_right_inverse::<IslError>(&mut *tick)?;
    // Fix the facet coordinate to zero by removing column 1 and its inverse row.
    for i in 1..width - 1 {
        tick()?;
        forward.swap_cols(i, i + 1);
        inverse.swap_rows(i, i + 1);
    }
    forward.resize(width, width - 1);
    inverse.resize(width - 1, width);
    let slice = set_preimage(set, &forward, tick)?;
    let facet = uset_convex_hull_wrap_bounded(slice, tick)?;
    let facet = basic_preimage(facet, &inverse, tick)?;
    if facet.n_equality() != 0 {
        return Err(IslError::Internal(
            "unexpected equality in convex hull facet".into(),
        ));
    }
    Ok(facet)
}

fn normalize_facet(data: &mut Data, row: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
    data.eq.prepend_row(row.to_vec());
    simplify::gauss(data, &mut *tick)?;
    simplify::normalize_constraints(data, tick)
}

fn extend(hull: &mut Data, set: &Set, tick: &mut Tick<'_>) -> IslResult<()> {
    let mut i = 0;
    while i < hull.ineq.rows() {
        tick()?;
        let row = hull.ineq.row(i).to_vec();
        let facet = compute_facet(set, &row, tick)?;
        let mut facet = facet.core.data().clone();
        let mut hull_facet = hull.clone();
        normalize_facet(&mut facet, &row, tick)?;
        normalize_facet(&mut hull_facet, &row, tick)?;
        let mut known = HashSet::new();
        for j in 0..hull_facet.ineq.rows() {
            tick()?;
            known.insert(hull_facet.ineq.row(j));
        }
        for j in 0..facet.ineq.rows() {
            tick()?;
            let ridge = facet.ineq.row(j);
            if !known.contains(ridge) {
                let mut new_facet = row.clone();
                coalesce::wrap_facet(set, &mut new_facet, ridge, tick)?;
                hull.ineq.push(new_facet);
            }
        }
        i += 1;
    }
    simplify::simplify(hull, tick)?;
    simplify::finalize(hull, tick)
}

fn uset_convex_hull_wrap(mut set: Set, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    let mut hull = pure_data(set.space().total_dim());
    if !common_constraints(&set, &mut hull, tick)? {
        if hull.ineq.rows() == 0 {
            hull.ineq.push(initial_facet_constraint(&mut set, tick)?);
        }
        extend(&mut hull, &set, tick)?;
    }
    Ok(BasicSet::from_core(RelationCore::from_data(
        set.space().clone(),
        hull,
    )))
}

fn uset_convex_hull_wrap_bounded(set: Set, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    let dim = set.space().total_dim();
    if dim == 0 {
        return Ok(BasicSet::universe(set_space(set.space())).set_rational(true));
    }
    let set = rationalize(set, tick)?.try_coalesce()?;
    match (set.core.disjuncts.as_slice(), dim) {
        ([], _) => Ok(BasicSet::empty(set_space(set.space()))),
        ([part], _) => BasicSet::from_core(part.clone()).try_remove_redundancies(),
        (_, 1) => convex_hull_1d(&set, tick),
        _ => uset_convex_hull_wrap(set, tick),
    }
}

fn convex_hull_pair_elim(
    first: BasicSet,
    second: BasicSet,
    tick: &mut Tick<'_>,
) -> IslResult<BasicSet> {
    let dim = first.space().total_dim();
    let ctx = first.ctx().clone();
    let width = 1 + dim;
    let mut hull = pure_data(3 * width - 1);
    for (part, start) in [(first.core, width), (second.core, 2 * width)] {
        let source = part.data();
        for (src, dst) in [(&source.eq, &mut hull.eq), (&source.ineq, &mut hull.ineq)] {
            for i in 0..src.rows() {
                tick()?;
                let mut row = vec![Int::zero(); 3 * width];
                row[start..start + width].clone_from_slice(src.row(i));
                dst.push(row);
            }
        }
        hull.ineq.push_zero_row();
        hull.ineq.row_mut(hull.ineq.rows() - 1)[start] = Int::one();
    }
    for i in 0..width {
        tick()?;
        let mut row = vec![Int::zero(); 3 * width];
        row[i] = Int::from(-1);
        row[width + i] = Int::one();
        row[2 * width + i] = Int::one();
        hull.eq.prepend_row(row);
    }
    BasicSet::from_core(RelationCore::from_data(
        ctx.set_space(0, 3 * width - 1),
        hull,
    ))
    .try_remove_dims(SetDim::Set, dim, 2 * width)?
    .try_remove_redundancies()
}

fn induced_lineality_space(
    first: &BasicSet,
    second: &BasicSet,
    tick: &mut Tick<'_>,
) -> IslResult<BasicSet> {
    let mut lin = pure_data(first.space().total_dim());
    for (part, negate) in [(first, false), (second, true)] {
        let data = part.core.data();
        for (src, dst, equality) in [
            (&data.eq, &mut lin.eq, true),
            (&data.ineq, &mut lin.ineq, false),
        ] {
            for i in 0..src.rows() {
                tick()?;
                let mut row = src.row(i).to_vec();
                row[0] = Int::zero();
                if negate {
                    seq::neg(&mut row);
                }
                if equality {
                    dst.prepend_row(row);
                } else {
                    dst.push(row);
                }
            }
        }
    }
    BasicSet::from_core(RelationCore::from_data(first.space().clone(), lin)).try_affine_hull()
}

fn modulo_lineality(set: &Set, lin: &BasicSet, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    let dim = lin.space().total_dim();
    let rank = lin.n_equality();
    let mut matrix = RawMat::zero(rank, dim);
    for i in 0..rank {
        tick()?;
        matrix
            .row_mut(i)
            .clone_from_slice(&lin.core.data().eq.row(i)[1..]);
    }
    // The last columns of the Hermite basis span the lineality space.
    let (_, forward, mut inverse) = matrix.try_hermite_left(false, true, true, &mut *tick)?;
    inverse.resize(rank, dim);
    let forward = forward.linear_to_affine(&mut *tick)?;
    let inverse = inverse.linear_to_affine(&mut *tick)?;
    let reduced =
        set_preimage(set, &forward, tick)?.try_remove_dims(SetDim::Set, rank, dim - rank)?;
    let hull = uset_convex_hull(reduced, tick)?;
    basic_preimage(hull, &inverse, tick)
}

// Each row is a homogeneous inequality. Equalities appear with both signs.
fn homogeneous_constraints(data: &Data, tick: &mut Tick<'_>) -> IslResult<Vec<Vec<Int>>> {
    let mut constraints = Vec::with_capacity(1 + 2 * data.eq.rows() + data.ineq.rows());
    let mut positivity = vec![Int::zero(); data.eq.columns()];
    positivity[0] = Int::one();
    constraints.push(positivity);
    for i in 0..data.eq.rows() {
        tick()?;
        let row = data.eq.row(i);
        constraints.push(row.to_vec());
        constraints.push(row.iter().map(std::ops::Neg::neg).collect());
    }
    for i in 0..data.ineq.rows() {
        tick()?;
        constraints.push(data.ineq.row(i).to_vec());
    }
    Ok(constraints)
}

fn valid_direction_lp(
    first: &[Vec<Int>],
    second: &[Vec<Int>],
    tick: &mut Tick<'_>,
) -> IslResult<Data> {
    let variables = first.len() + second.len();
    let mut lp = pure_data(variables);
    for i in 0..variables {
        tick()?;
        let mut row = vec![Int::zero(); variables + 1];
        row[0] = Int::from(-1);
        row[i + 1] = Int::one();
        lp.ineq.push(row);
    }
    for i in 0..first[0].len() {
        tick()?;
        let row = std::iter::once(Int::zero())
            .chain(first.iter().map(|row| row[i].clone()))
            .chain(second.iter().map(|row| -&row[i]))
            .collect();
        lp.eq.prepend_row(row);
    }
    simplify::gauss(&mut lp, tick)?;
    Ok(lp)
}

fn valid_direction(
    first: &BasicSet,
    second: &BasicSet,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    let first = homogeneous_constraints(first.core.data(), tick)?;
    let second = homogeneous_constraints(second.core.data(), tick)?;
    let lp = valid_direction_lp(&first, &second, tick)?;
    let sample = Tab::from_basic_map(&lp, false, tick)?.get_sample_value();
    if sample.len() != 1 + first.len() + second.len() {
        return Err(IslError::Internal(
            "missing sample for pointed hull direction".into(),
        ));
    }
    let mut dir = vec![Int::zero(); first[0].len()];
    for (row, alpha) in first.iter().zip(&sample[1..]) {
        tick()?;
        seq::addmul(&mut dir, alpha, row);
    }
    seq::normalize(&mut dir);
    Ok(dir)
}

fn homogeneous_map(
    mut set: BasicSet,
    transform: &RawMat,
    tick: &mut Tick<'_>,
) -> IslResult<BasicSet> {
    let data = RelationCore::make_mut(&mut set.core).data_mut();
    data.ineq.push_zero_row();
    data.ineq.row_mut(data.ineq.rows() - 1)[0] = Int::one();
    basic_preimage(set, transform, tick)
}

fn convex_hull_pair_pointed(
    first: BasicSet,
    second: BasicSet,
    tick: &mut Tick<'_>,
) -> IslResult<BasicSet> {
    // The new homogeneous direction turns unbounded rays into vertices.
    let dir = valid_direction(&first, &second, tick)?;
    let mut transform = RawMat::zero(dir.len(), dir.len());
    transform.row_mut(0).clone_from_slice(&dir);
    let transform = transform.try_unimodular_complete::<IslError>(1, &mut *tick)?;
    let inverse = transform
        .clone()
        .hermite_right_inverse::<IslError>(&mut *tick)?;
    let first = homogeneous_map(first, &inverse, tick)?;
    let second = homogeneous_map(second, &inverse, tick)?;
    let hull = uset_convex_hull(Set::from_basic_set(first).add_basic_set(second), tick)?;
    basic_preimage(hull, &transform, tick)
}

fn convex_hull_pair(first: BasicSet, second: BasicSet, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    if first.ctx().convex_hull() == ConvexHullAlgorithm::FourierMotzkin {
        return convex_hull_pair_elim(first, second, tick);
    }
    let set = Set::from_basic_set(first.clone()).add_basic_set(second.clone());
    let affine = set.clone().try_affine_hull()?;
    if affine.n_equality() != 0 {
        return modulo_affine_hull(&set, affine, tick);
    }
    let first_bounded = first.try_is_bounded()?;
    let second_bounded = second.try_is_bounded()?;
    if first_bounded && second_bounded {
        return uset_convex_hull_wrap(set, tick);
    }
    if !first_bounded && !second_bounded {
        let lin = induced_lineality_space(&first, &second, tick)?;
        if lin.plain_is_universe() {
            return Ok(lin);
        }
        if lin.n_equality() < lin.space().total_dim() {
            return modulo_lineality(&set, &lin, tick);
        }
    }
    convex_hull_pair_pointed(first, second, tick)
}

fn uset_convex_hull_unbounded(set: &Set, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    let dim = set.space().total_dim();
    let mut parts = Vec::with_capacity(set.n_basic_set());
    for part in set.basic_sets() {
        tick()?;
        parts.push(part);
    }
    loop {
        tick()?;
        let (Some(first), Some(second)) = (parts.pop(), parts.pop()) else {
            return Err(IslError::Internal(
                "expected at least two hull disjuncts".into(),
            ));
        };
        let hull = convex_hull_pair(first, second, tick)?;
        if parts.is_empty() {
            return Ok(hull);
        }
        let hull = hull.underlying_set();
        let lin = hull.clone().try_lineality_space()?;
        if lin.plain_is_universe() {
            return Ok(lin);
        }
        parts.push(hull);
        if lin.n_equality() < dim {
            let mut set = Set::empty(set_space(set.space()));
            for part in parts {
                tick()?;
                set = set.add_basic_set(part);
            }
            return modulo_lineality(&set, &lin, tick);
        }
    }
}

fn uset_convex_hull(set: Set, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    let dim = set.space().total_dim();
    if dim == 0 {
        return convex_hull_0d(&set);
    }
    let set = rationalize(set.try_coalesce()?, tick)?;
    match (set.core.disjuncts.as_slice(), dim) {
        ([], _) => return Ok(BasicSet::empty(set_space(set.space()))),
        ([part], _) => return Ok(BasicSet::from_core(part.clone())),
        (_, 1) => return convex_hull_1d(&set, tick),
        _ => {}
    }
    if set.try_is_bounded()? && set.ctx().convex_hull() == ConvexHullAlgorithm::Wrap {
        return uset_convex_hull_wrap(set, tick);
    }
    let lin = set.clone().try_combined_lineality_space()?;
    if lin.plain_is_universe() {
        return Ok(lin);
    }
    if lin.n_equality() < dim {
        return modulo_lineality(&set, &lin, tick);
    }
    uset_convex_hull_unbounded(&set, tick)
}

fn modulo_affine_hull(set: &Set, affine: BasicSet, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    let mut data = affine.core.data().clone();
    let (forward, inverse) = equalities::basic_set_remove_equalities(&mut data, tick)?;
    let reduced = set_preimage(set, &forward, tick)?;
    let hull = uset_convex_hull(reduced, tick)?;
    let hull = basic_preimage(hull, &inverse, tick)?;
    Ok(BasicSet::from_core(algebra::intersect(
        hull.into_core(),
        affine.into_core(),
        None,
        tick,
    )?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Constraint, Context, ContextOptions};

    fn set_with_rows(ctx: &Context, parts: &[&[[i64; 3]]]) -> Set {
        let space = set_space(&ctx.set_space(0, 2));
        let local = LocalSpace::from(space.clone().into_space());
        parts.iter().fold(Set::empty(space), |set, rows| {
            let constraints = rows
                .iter()
                .map(|&row| Constraint::inequality(local.clone(), ctx.int_vec(row)))
                .collect();
            set.add_basic_set(BasicSet::from_constraints(local.clone(), constraints))
        })
    }

    #[test]
    fn live_hull_algorithms_agree_across_geometries() {
        let ctx = Context::with_options(
            ContextOptions::default().with_convex_hull(ConvexHullAlgorithm::FourierMotzkin),
        );
        let other = Context::new();
        let cases: &[&[&[[i64; 3]]]] = &[
            // Bounded.
            &[
                &[[0, 1, 0], [0, 0, 1], [1, -1, -1]],
                &[[0, -1, 0], [-1, 0, 1], [2, 1, -1]],
            ],
            // Pointed and unbounded.
            &[&[[0, 1, 0], [0, 0, 1]], &[[-2, 1, 0], [-1, -1, 1]]],
            // Opposed recession directions induce lineality.
            &[
                &[[0, 1, 0], [0, -1, 0], [0, 0, 1]],
                &[[-2, 1, 0], [2, -1, 0], [0, 0, -1]],
            ],
            // Both parts already have lineality.
            &[&[[0, 0, 1], [0, 0, -1]], &[[-2, 0, 1], [2, 0, -1]]],
            // The entire hull is lower dimensional.
            &[
                &[[0, 0, 1], [0, 0, -1], [0, 1, 0], [1, -1, 0]],
                &[[0, 0, 1], [0, 0, -1], [-3, 1, 0], [4, -1, 0]],
            ],
        ];
        for parts in cases {
            let set = set_with_rows(&ctx, parts);
            ctx.set_convex_hull(ConvexHullAlgorithm::FourierMotzkin);
            let fm = set.clone().convex_hull();
            ctx.set_convex_hull(ConvexHullAlgorithm::Wrap);
            let wrap = set.convex_hull();
            assert!(fm.is_equal(&wrap), "{parts:?}");
            assert!(ctx.same_context(wrap.ctx()));
            assert_eq!(other.convex_hull(), ConvexHullAlgorithm::Wrap);
        }
    }

    #[test]
    fn hull_is_interruptible_and_dimension_ranges_are_validated() {
        let ctx = Context::new();
        let other = Context::new();
        let set = set_with_rows(&ctx, &[&[[0, 1, 0], [0, 0, 1]], &[[0, -1, 1]]]);
        assert!(matches!(
            ctx.with_max_operations(6, |_| set.clone().try_convex_hull()),
            Err(IslError::QuotaExceeded { .. })
        ));
        let token = ctx.cancel_token();
        token.cancel();
        assert_eq!(
            set.clone().try_convex_hull().unwrap_err(),
            IslError::Aborted
        );
        assert!(
            set_with_rows(&other, &[&[[0, 1, 0]]])
                .try_convex_hull()
                .is_ok()
        );
        ctx.resume();
        assert!(set.try_convex_hull().is_ok());

        let empty = Set::empty(set_space(&ctx.set_space(0, 1)));
        let basic = BasicSet::universe(set_space(empty.space()));
        let map = Map::empty(crate::MapSpace::anonymous(&ctx, 0, 1, 1));
        assert!(matches!(
            empty.try_dim_is_bounded(SetDim::Set, 1),
            Err(IslError::Invalid(_))
        ));
        assert!(matches!(
            basic.try_dim_is_bounded(SetDim::Param, 0),
            Err(IslError::Invalid(_))
        ));
        assert!(matches!(
            map.try_dim_is_bounded(MapDim::Out, usize::MAX),
            Err(IslError::Invalid(_))
        ));
    }
}
